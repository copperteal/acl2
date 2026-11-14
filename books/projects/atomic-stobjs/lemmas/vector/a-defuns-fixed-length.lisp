;;; Copyright 2026 J. David Taylor
;;;
;;; Redistribution and use in source and binary forms, with or without
;;; modification, are permitted provided that the following conditions are met:
;;;
;;; 1. Redistributions of source code must retain the above copyright notice,
;;;    this list of conditions and the following disclaimer.
;;;
;;; 2. Redistributions in binary form must reproduce the above copyright notice,
;;;    this list of conditions and the following disclaimer in the documentation
;;;    and/or other materials provided with the distribution.
;;;
;;; 3. Neither the name of the copyright holder nor the names of its
;;;    contributors may be used to endorse or promote products derived from this
;;;    software without specific prior written permission.
;;;
;;; THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
;;; AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
;;; IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
;;; ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE
;;; LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
;;; CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
;;; SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
;;; INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
;;; CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
;;; ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
;;; POSSIBILITY OF SUCH DAMAGE.


(in-package "LEM/VECTOR$A/DEFUNS")
(set-verify-guards-eagerness 2)


;;;; Element Constraints
(encapsulate (((name) => *)
              ((default-length) => *)
              ((initial-element) => *)
              ((element-recognizer *) => *)
              ((element-fixer *) => *))
  (local
    (defun name ()
      (declare (xargs :guard t
                      :type-prescription :none
                      :verify-guards nil))
      :||))

  (defthm name-tp
    (and (atom (name))
         (not (equal (name) nil)))
    :rule-classes :type-prescription)

  (local
    (defun default-length ()
      (declare (xargs :guard t
                      :type-prescription :none
                      :verify-guards nil))
      0))

  (defthm default-length-tp
    (natp (default-length))
    :rule-classes :type-prescription)

  (local
    (defun initial-element ()
      (declare (xargs :guard t
                      :type-prescription :none
                      :verify-guards nil))
      nil))

  (local
    (defun element-recognizer (element)
      (declare (xargs :guard t
                      :type-prescription :none
                      :verify-guards nil)
               (ignore element))
      t))

  (defthm element-recognizer-of-initial-element
    (element-recognizer (initial-element))
    :rule-classes
    ((:forward-chaining :trigger-terms ((initial-element)))))

  (local
    (defun element-fixer (element)
      (declare (xargs :guard t
                      :type-prescription :none
                      :verify-guards nil))
      element))

  (defthm element-recognizer-of-element-fixer
    (element-recognizer (element-fixer element))
    :rule-classes
    ((:forward-chaining :trigger-terms ((element-fixer element)))))

  (defthm element-fixer-when-element-recognizer
    (implies (element-recognizer element)
             (equal (element-fixer element)
                    element))))


;;;; Definitions
(defun recognizer-rec (vector)
  (declare (xargs :guard t
                  :type-prescription :none))
  (if (consp vector)
      (and (element-recognizer (car vector))
           (recognizer-rec (cdr vector)))
      (equal vector (name))))

(defun recognizer (vector)
  (declare (xargs :guard t
                  :type-prescription :none))
  (and (equal (len vector)
              (default-length))
       (recognizer-rec vector)))

(defun creator-rec (length)
  (declare (xargs :guard (natp length)
                  :type-prescription :none))
  (if (zp length)
      (name)
      (cons (initial-element)
            (creator-rec (1- length)))))

(defun creator ()
  (declare (xargs :guard t
                  :type-prescription :none))
  (creator-rec (default-length)))

(defun fixer (vector)
  (declare (xargs :guard t
                  :type-prescription :none))
  (if (recognizer vector)
      vector
      (creator)))

(defun length (vector)
  (declare (xargs :guard t
                  :type-prescription :none)
           (ignore vector))
  (default-length))

(defun resizer (length vector)
  (declare (xargs :guard t
                  :type-prescription :none)
           (ignore length))
  (fixer vector))

(defun accessor-rec (index vector)
  (declare (xargs :guard (natp index)
                  :type-prescription :none))
  (if (zp index)
      (if (consp vector)
          (car vector)
          (initial-element))
      (accessor-rec (1- index)
                    (if (consp vector)
                        (cdr vector)
                        vector))))

(defun accessor (index vector)
  (declare (xargs :guard t
                  :type-prescription :none))
  (let ((index (nfix index))
        (vector (fixer vector)))
    (accessor-rec index vector)))

(defun updater-rec (index element vector)
  (declare (xargs :guard (natp index)
                  :type-prescription :none))
  (if (consp vector)
      (if (zp index)
          (cons element
                (cdr vector))
          (cons (car vector)
                (updater-rec (1- index)
                             element
                             (cdr vector))))
      (name)))

(defun updater (index element vector)
  (declare (xargs :guard t
                  :type-prescription :none))
  (let ((index (nfix index))
        (element (element-fixer element))
        (vector (fixer vector)))
    (updater-rec index element vector)))


;;;; Return Types
(local
  (in-theory
    (disable (:e creator-rec))))

(local
  (defthm recognizer-of-creator-rec
    (recognizer-rec (creator-rec length))
    :rule-classes
    ((:forward-chaining :trigger-terms ((creator-rec length))))))

(local
  (defthm len-of-creator-rec
    (implies (natp length)
             (equal (len (creator-rec length))
                    length))))

(defthm recognizer-of-creator
  (recognizer (creator))
  :rule-classes
  ((:forward-chaining :trigger-terms ((creator)))))

(defthm natp-of-length
  (natp (length vector))
  :rule-classes :type-prescription)

(defthm recognizer-of-resizer
  (recognizer (resizer length vector))
  :rule-classes
  ((:forward-chaining :trigger-terms ((resizer length vector)))))

(local
  (defthm element-recognizer-of-accessor-rec
    (implies (recognizer-rec vector)
             (element-recognizer (accessor-rec index vector)))))

(local
  (defthm car-of-creator-rec
    (implies (posp length)
             (equal (car (creator-rec length))
                    (initial-element)))
    :hints
    (("Goal"
      :expand (creator-rec 1)))))

(local
  (defthm cdr-of-creator-rec
    (implies (posp length)
             (equal (cdr (creator-rec length))
                    (creator-rec (1- length))))))

(local
  (defthm consp-of-creator-rec
    (equal (consp (creator-rec length))
           (posp length))))

(defthm element-recognizer-of-accessor
  (element-recognizer (accessor index vector))
  :rule-classes
  ((:forward-chaining :trigger-terms ((accessor index vector)))))

(local
  (defthm recognizer-of-updater-rec
    (implies (and (element-recognizer element)
                  (recognizer-rec vector))
             (recognizer-rec (updater-rec index element vector)))))

(local
  (defthm len-of-updater-rec
    (equal (len (updater-rec index element vector))
           (len vector))))

(defthm recognizer-of-updater
  (recognizer (updater index element vector))
  :rule-classes
  ((:forward-chaining :trigger-terms ((updater index element vector)))))


;;;; Bad Arguments
(defthm accessor-bad-arg-1
  (implies (not (natp index))
           (equal (accessor index vector)
                  (accessor 0 vector))))

(local
  (defun accessor-rec-of-creator-rec-ind (index length)
    (declare (xargs :guard (and (natp index)
                                (natp length))))
    (if (or (zp index)
            (zp length))
        (list index length)
        (accessor-rec-of-creator-rec-ind (1- index)
                                         (1- length)))))

(local
  (defthm accessor-rec-of-creator-rec
    (equal (accessor-rec index (creator-rec length))
           (initial-element))
    :hints
    (("Goal"
      :induct (accessor-rec-of-creator-rec-ind index length)))))

(defthm accessor-bad-arg-2
  (implies (not (recognizer vector))
           (equal (accessor index vector)
                  (initial-element))))

(defthm updater-bad-arg-1
  (implies (not (natp index))
           (equal (updater index element vector)
                  (updater 0 element vector))))

(defthm updater-bad-arg-2
  (implies (not (element-recognizer element))
           (equal (updater index (element-fixer element) vector)
                  (updater index element vector))))

(defthm updater-bad-arg-3
  (implies (not (recognizer vector))
           (equal (updater index element vector)
                  (updater index element (creator)))))


;;;; Fixed Lengths
(defthm length-rw
  (equal (length vector)
         (default-length)))

(defthm resizer-rw
  (equal (resizer length vector)
         (fixer vector)))


;;;; Elements
(local
  (defthm accessor-rec-oob
    (implies (and (integerp index)
                  (<= (len vector) index))
             (equal (accessor-rec index vector)
                    (initial-element)))))

(defthm accessor-oob
  (implies (and (integerp index)
                (<= (default-length) index))
           (equal (accessor index vector)
                  (initial-element))))

(defthm accessor-of-creator
  (equal (accessor index (creator))
         (initial-element)))

(local
  (defun accessor-rec-of-updater-rec-ind (index length vector)
    (declare (xargs :guard (and (natp index)
                                (natp length))))
    (if (or (zp index)
            (zp length))
        (list index length vector)
        (accessor-rec-of-updater-rec-ind (1- index)
                                         (1- length)
                                         (if (consp vector)
                                             (cdr vector)
                                             vector)))))

(local
  (defthm consp-of-updater-rec
    (equal (consp (updater-rec index element vector))
           (consp vector))))

(local
  (defthm accessor-rec-of-updater-rec
    (implies (and (natp index1)
                  (natp index2)
                  (< index2 (len vector))
                  (element-recognizer element)
                  (recognizer-rec vector))
             (equal (accessor-rec index1 (updater-rec index2 element vector))
                    (if (equal index1 index2)
                        element
                        (accessor-rec index1 vector))))
    :hints
    (("Goal"
      :induct (accessor-rec-of-updater-rec-ind index1 index2 vector)))))

(defthm accessor-of-updater
  (implies (and (natp index1)
                (natp index2)
                (< index2 (default-length))
                (element-recognizer element))
           (equal (accessor index1 (updater index2 element vector))
                  (if (equal index1 index2)
                      element
                      (accessor index1 vector)))))

(local
  (defthm updater-rec-oob
    (implies (and (integerp index)
                  (<= (len vector) index)
                  (recognizer-rec vector))
             (equal (updater-rec index (element-fixer element)
                                 vector)
                    vector))))

(defthm updater-oob
  (implies (and (integerp index)
                (<= (default-length) index)
                (recognizer vector))
           (equal (updater index element vector)
                  vector)))


;;;; EQUIV-REC
(defun equiv-rec (bound vector1 vector2)
  (declare (xargs :guard (natp bound)
                  :type-prescription :none))
  (if (zp bound)
      t
      (let ((bound (1- bound)))
        (and (equal (accessor bound vector1)
                    (accessor bound vector2))
             (equiv-rec bound vector1 vector2)))))

(encapsulate ()
  (local
    (defun equiv-rec/shim (bound vector1 vector2)
      (declare (xargs :guard (natp bound)
                      :type-prescription :none))
      (if (zp bound)
          t
          (let ((bound (1- bound)))
            (and (equal (accessor-rec bound vector1)
                        (accessor-rec bound vector2))
                 (equiv-rec/shim bound vector1 vector2))))))

  (local
    (defun subgoal-8-ind (vector1 vector2)
      (declare (xargs :guard t))
      (if (or (atom vector1)
              (atom vector2))
          (list vector1 vector2)
          (subgoal-8-ind (cdr vector1) (cdr vector2)))))

  (local
    (defthm subgoal-8
      (implies (and (recognizer-rec vector1)
                    (not (equal vector1 vector2))
                    (recognizer-rec vector2)
                    (equal (len vector2) (len vector1)))
               (not (equiv-rec/shim (len vector1) vector1 vector2)))
      :hints
      (("Goal"
        :induct (subgoal-8-ind vector1 vector2)))))

  (local
    (defthm equiv-rec/shim-symmetric
      (equal (equiv-rec/shim bound vector1 vector1)
             t)))

  (local
    (defthm vector-equality/shim
      (implies (or (recognizer vector1)
                   (recognizer vector2))
               (equal (equal vector1 vector2)
                      (and (recognizer vector1)
                           (recognizer vector2)
                           (equiv-rec/shim (default-length)
                                           vector1 vector2))))
      :hints
      (("Goal"
        :do-not-induct t))))

  (local
    (defthm equiv-rec/shim-rw
      (implies (and (recognizer vector1)
                    (recognizer vector2))
               (equal (equiv-rec bound vector1 vector2)
                      (equiv-rec/shim bound vector1 vector2)))))

  (defthm vector-equality
    (implies (or (recognizer vector1)
                 (recognizer vector2))
             (equal (equal vector1 vector2)
                    (and (recognizer vector1)
                         (recognizer vector2)
                         (equiv-rec (default-length) vector1 vector2))))
    :hints
    (("Goal"
      :do-not-induct t))))


;;;; Constraints
(in-theory
  (disable recognizer-rec
           recognizer
           creator-rec
           creator
           fixer
           length
           resizer
           accessor-rec
           accessor
           updater-rec
           updater
           equiv-rec))

(defconst *exports* '(name
                      default-length
                      initial-element
                      element-recognizer
                      element-fixer

                      recognizer-rec
                      recognizer
                      creator-rec
                      creator
                      fixer
                      length
                      resizer
                      accessor-rec
                      accessor
                      updater-rec
                      updater
                      equiv-rec))

(encapsulate ()
  (local
    (include-book "../../utilities/top"))

  (make-event
    `(defconst *constraints*
       ',(collect-constraint-info *exports* (w state)))))
