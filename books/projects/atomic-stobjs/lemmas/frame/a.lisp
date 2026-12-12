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


(in-package "LEM/FRAME$A")
(set-verify-guards-eagerness 2)

(include-book "a-support")


;;;; Field Constraints
(encapsulate (((name) => *
               :formals ()
               :guard t)
              ((n) => *
               :formals ()
               :guard t)
              ((initial-value *) => *
               :formals (i)
               :guard (natp i))
              ((field-recognizer * *) => *
               :formals (i x)
               :guard (natp i))
              ((field-fixer * *) => *
               :formals (i field)
               :guard (and (natp i)
                           (field-recognizer i field)))
              ((field-equiv * * *) => *
               :formals (i field1 field2)
               :guard (and (natp i)
                           (field-recognizer i field1)
                           (field-recognizer i field2))))
  (local
    (defun name ()
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      :||))

  (defthm name-tp
    (and (symbolp (name))
         (not (equal (name) nil))
         (not (equal (name) t)))
    :rule-classes :type-prescription)

  (local
    (defun n ()
      ;; `N' is the total number of fields
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      0))

  (defthm n-tp
    (natp (n))
    :rule-classes :type-prescription)

  (local
    (defun initial-value (i)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore i))
      nil))

  (defthm initial-value-when-zp
    (implies (zp i)
             (equal (initial-value i)
                    (initial-value 0)))
    :rule-classes
    ((:rewrite :corollary (implies (and (syntaxp (not (equal i ''0)))
                                        (zp i))
                                   (equal (initial-value i)
                                          (initial-value 0))))))

  (local
    (defun field-recognizer (i x)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore i x))
      t))

  (defthm booleanp-of-field-recognizer
    (booleanp (field-recognizer i x))
    :rule-classes :type-prescription)

  (defthm field-recognizer-of-initial-value
    (field-recognizer i (initial-value i)))

  (defthm field-recognizer-when-zp
    (implies (zp i)
             (equal (field-recognizer i x)
                    (field-recognizer 0 x)))
    :rule-classes
    ((:rewrite :corollary (implies (and (syntaxp (not (equal i ''0)))
                                        (zp i))
                                   (equal (field-recognizer i x)
                                          (field-recognizer 0 x))))))

  (local
    (defun field-fixer (i field)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore i))
      field))

  (defthm field-recognizer-of-field-fixer
    (field-recognizer i (field-fixer i field)))

  (defthm field-fixer-when-field-recognizer
    (implies (field-recognizer i field)
             (equal (field-fixer i field)
                    field)))

  (defthm field-fixer-when-zp
    (implies (zp i)
             (equal (field-fixer i x)
                    (field-fixer 0 x)))
    :rule-classes
    ((:rewrite :corollary (implies (and (syntaxp (not (equal i ''0)))
                                        (zp i))
                                   (equal (field-fixer i x)
                                          (field-fixer 0 x))))))

  (local
    (defun field-equiv (i field1 field2)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (equal (field-fixer i field1)
             (field-fixer i field2))))

  (defthm field-equiv-rw
    (equal (field-equiv i field1 field2)
           (equal (field-fixer i field1)
                  (field-fixer i field2)))))

(defthm booleanp-of-field-equiv
  (booleanp (field-equiv i x y))
  :rule-classes :type-prescription)

(defthm field-equiv-reflexive
  (field-equiv i x x))

(defthmd field-equiv-symmetric
  (implies (field-equiv i x y)
           (field-equiv i y x))
  :rule-classes
  ((:rewrite :loop-stopper ((x y field-equiv)))))

(defthm field-equiv-transitive
  (implies (and (field-equiv i x y)
                (field-equiv i y z))
           (field-equiv i x z))
  :rule-classes ())

(defthm field-equiv-when-equal-field-fixer
  (implies (equal (field-fixer i field1) (field-fixer i field2))
           (field-equiv i field1 field2)))

(defthm field-equiv-when-field-recognizer
  (implies (and (field-recognizer i field1)
                (field-recognizer i field2))
           (equal (field-equiv i field1 field2)
                  (equal field1 field2))))

(defthm field-equiv-implies-equal-field-fixer-1
  (implies (field-equiv i field field-equiv)
           (equal (field-fixer i field)
                  (field-fixer i field-equiv)))
  :rule-classes ())

(defthm field-fixer-mod-field-equiv
  (field-equiv i (field-fixer i field) field))

(defthm field-equiv-when-zp
  (implies (zp i)
           (equal (field-equiv i field1 field2)
                  (field-equiv 0 field1 field2)))
  :rule-classes
  ((:rewrite :corollary (implies (and (syntaxp (not (equal i ''0)))
                                      (zp i))
                                 (equal (field-equiv i field1 field2)
                                        (field-equiv 0 field1 field2))))))

(local
  (in-theory
    (disable field-equiv-rw)))


;;;; Definitions
(defun recognizer-rec (i rem x)
  (declare (xargs :guard (and (natp i)
                              (natp rem))
                  :type-prescription :none
                  :measure (acl2-count rem)))
  (if (zp rem)
      t
      (and (field-recognizer i (nth-without-guard i x))
           (recognizer-rec (1+ i) (1- rem) x))))

(defun recognizer (x)
  (declare (xargs :guard t
                  :type-prescription :none))
  (and (equal (rest-n (n) x) (name))
       (recognizer-rec 0 (n) x)))

(defun creator-rec (i rem)
  (declare (xargs :guard (and (natp i)
                              (natp rem))
                  :type-prescription :none))
  (if (zp rem)
      (name)
      (cons (initial-value i)
            (creator-rec (1+ i) (1- rem)))))

(local
  (in-theory
    (disable (:e creator-rec))))

(defun creator ()
  (declare (xargs :guard t
                  :type-prescription :none))
  (creator-rec 0 (n)))

(local
  (in-theory
    (disable (:e creator))))

(defun fixer (frame)
  (declare (xargs :guard (recognizer frame)
                  :type-prescription :none))
  (if (recognizer frame)
      frame
      (creator)))

(defun accessor (i frame)
  (declare (xargs :guard (and (natp i)
                              (< i (n))
                              (recognizer frame))
                  :verify-guards nil
                  :type-prescription :none))
  (let ((i (nfix i))
        (frame (fixer frame)))
    (field-fixer i (nth-without-guard i frame))))

(defun updater (i field frame)
  (declare (xargs :guard (and (natp i)
                              (< i (n))
                              (field-recognizer i field)
                              (recognizer frame))
                  :verify-guards nil
                  :type-prescription :none))
  (let ((i (nfix i))
        (field (field-fixer i field))
        (frame (fixer frame)))
    (fixer (update-nth-without-guard i field frame))))

(defun view-rec (i rem frame)
  (declare (xargs :guard (and (natp i)
                              (natp rem)
                              (recognizer-rec i rem frame))
                  :type-prescription :none))
  (if (zp rem)
      (name)
      (cons (field-fixer i
                         (nth-without-guard i frame))
            (view-rec (1+ i) (1- rem) frame))))

(defun view (frame)
  (declare (xargs :guard (recognizer frame)
                  :verify-guards nil
                  :type-prescription :none))
  (let ((frame (fixer frame)))
    (fixer (view-rec 0 (n) frame))))

(defun equiv-rec (i rem frame1 frame2)
  (declare (xargs :guard (and (natp i)
                              (natp rem)
                              (<= (+ i rem) (n))
                              (recognizer frame1)
                              (recognizer frame2))
                  :verify-guards nil
                  :type-prescription :none
                  :measure (acl2-count rem)))
  (if (zp rem)
      t
      (let ((i (nfix i)))
        (and (equal (accessor i frame1)
                    (accessor i frame2))
             (equiv-rec (1+ i) (1- rem) frame1 frame2)))))

(defun equiv (frame1 frame2)
  (declare (xargs :guard (and (recognizer frame1)
                              (recognizer frame2))
                  :verify-guards nil
                  :type-prescription :none))
  (equiv-rec 0 (n) frame1 frame2))


;;;; Return Types
(local
  (defthm booleanp-of-recognizer-rec
    (booleanp (recognizer-rec i rem x))
    :rule-classes :type-prescription))

(defthm booleanp-of-recognizer
  (booleanp (recognizer x))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (recognizer x)) t))
   (:type-prescription :typed-term (recognizer x))))

;; TODO: delete
;; (local
;;   (defthm nthcdr-when-recognizer-rec
;;     (implies (and (natp i)
;;                   (natp rem)
;;                   (recognizer-rec i j rem x))
;;              (equal (nthcdr (+ i rem) x) (name)))
;;     :rule-classes ()))

;; (local
;;   (defthm len-when-recognizer-rec
;;     (implies (and (natp i)
;;                   (natp rem)
;;                   (recognizer-rec i j rem x))
;;              (equal (len x) (+ i rem)))
;;     :rule-classes
;;     ((:rewrite :corollary (implies (and (natp i)
;;                                         (natp rem)
;;                                         (not (equal (len x) (+ i rem))))
;;                                    (not (recognizer-rec i j rem x))))
;;      (:forward-chaining :trigger-terms ((recognizer-rec i j rem x))))))

;; (local
;;   (defthm true-listp-when-recognizer-rec
;;     (implies (recognizer-rec i j rem x)
;;              (not (true-listp x)))
;;     :rule-classes :forward-chaining))

(defthm recognizer-cr
  (implies (recognizer x)
           (or (and (consp x)
                    (not (true-listp x)))
               (and (symbolp x)
                    (not (equal x nil))
                    (not (equal x t)))))
  :rule-classes :compound-recognizer)

;; TODO: delete
;; (local
;;   (defthm len-of-creator-rec
;;     (implies (natp rem)
;;              (equal (len (creator-rec i rem))
;;                     rem))))

(local
  (defthm consp-of-creator-rec
    (implies (and (natp i)
                  (natp rem))
             (equal (consp (creator-rec i rem))
                    (< 0 rem)))))

(local
  (defthm car-of-creator-rec
    (implies (and (natp i)
                  (natp rem))
             (equal (car (creator-rec i rem))
                    (and (< 0 rem)
                         (initial-value i))))
    :hints
    (("Goal"
      :expand ((creator-rec i 1))))))

(local
  (defun dec-inc-dec-ind (i j rem)
    (declare (xargs :guard (and (natp i)
                                (natp j)
                                (natp rem))))
    (if (or (zp i)
            (zp rem))
        (list i j rem)
        (dec-inc-dec-ind (1- i) (1+ j) (1- rem)))))

(local
  (defthm nth-of-creator-rec
    (implies (and (natp i)
                  (natp j)
                  (natp rem))
             (equal (nth i (creator-rec j rem))
                    (and (< i rem)
                         (initial-value (+ i j)))))
    :hints
    (("Goal"
      :induct (dec-inc-dec-ind i j rem)))))

(local
  (defthm recognizer-rec-of-creator-rec
    (implies (and (natp i)
                  (natp rem)
                  (<= (+ i rem) (n)))
             (recognizer-rec i rem (creator-rec 0 (n))))))

(local
  (defthm nthcdr-of-creator-rec
    (implies (and (natp i)
                  (natp j)
                  (natp rem))
             (equal (nthcdr i (creator-rec j rem))
                    (cond
                      ((< i rem)
                       (creator-rec (+ i j) (- rem i)))
                      ((equal i rem)
                       (name)))))
    :hints
    (("Goal"
      :induct (dec-inc-dec-ind i j rem)))))

(defthm recognizer-of-creator
  (recognizer (creator))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (creator)) t))
   (:forward-chaining :trigger-terms ((creator)))))

(defthm recognizer-of-fixer
  (recognizer (fixer frame))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (fixer frame)) t))
   (:forward-chaining :trigger-terms ((fixer frame)))))

;; TODO: delete
;; (local
;;   (encapsulate ()
;;     (local
;;       (include-book "arithmetic/top" :dir :system))

;;     (local
;;       (defthm recognizer-rec-when-recognizer-lemma
;;         (implies (and (natp i)
;;                       (natp rem)
;;                       (<= (+ i rem) (n))
;;                       (natp j)
;;                       (natp lem)
;;                       (<= j i)
;;                       (equal (+ i rem) (+ j lem))
;;                       (recognizer-rec j lem frame))
;;                  (recognizer-rec i j rem frame))
;;         :rule-classes ()
;;         :hints
;;         (("Goal"
;;           :induct (and (recognizer-rec j lem frame)
;;                        (recognizer-rec i j rem frame))))))

;;     (defthm recognizer-rec-when-recognizer
;;       (implies (and (natp i)
;;                     (natp rem)
;;                     (equal (+ i rem) (n))
;;                     (recognizer frame))
;;                (recognizer-rec i j rem frame))
;;       :hints
;;       (("Goal"
;;         :use ((:instance recognizer-rec-when-recognizer-lemma
;;                          (j 0)
;;                          (lem (n)))))))))

(local
  (encapsulate ()
    (local
      (in-theory
        (disable nth)))

    (local
      (defthm field-recognizer-of-nth-lemma
        (implies (and (natp i)
                      (natp j)
                      (natp rem)
                      (<= j i)
                      (< i (+ j rem))
                      (recognizer-rec j rem frame))
                 (field-recognizer i (nth i frame)))
        :rule-classes ()
        :hints
        (("Goal"
          :induct (recognizer-rec i rem frame)))))

    (defthm field-recognizer-of-nth
      (implies (and (natp i)
                    (< i (n))
                    (recognizer frame))
               (field-recognizer i (nth i frame)))
      :hints
      (("Goal"
        :use ((:instance field-recognizer-of-nth-lemma
                         (j 0)
                         (rem (n)))))))))

(verify-guards accessor)

(verify-guards equiv-rec)

(verify-guards equiv)

(defthm field-recognizer-of-accessor
  (field-recognizer i (accessor i frame))
  :rule-classes
  ;; TODO: must we restrict to boolean valued field recognizers?
  ((:rewrite :corollary (equal (field-recognizer i (accessor i frame)) t))
   (:forward-chaining :trigger-terms ((accessor i frame)))))

;; TODO: delete
;; (local
;;   (encapsulate ()
;;     (local
;;       (include-book "arithmetic-3/top" :dir :system))

;;     (local
;;       (include-book "std/lists/update-nth" :dir :system))

;;     (defthm recognizer-rec-of-update-nth
;;       (implies (and (natp i)
;;                     (natp rem)
;;                     (natp j)
;;                     (< i (n))
;;                     (equal (+ i rem) (n))
;;                     (< j (n))
;;                     (field-recognizer j field)
;;                     (recognizer frame))
;;                (recognizer-rec i j rem (update-nth j field frame)))
;;       :hints
;;       (("Goal"
;;         :induct (creator-rec i rem))
;;        ("Subgoal *1/2.5"
;;         :use ((:instance nthcdr-when-recognizer-rec
;;                          (x frame)
;;                          (i 1)
;;                          (rem (+ -1 (n))))))))))

(local
  (defthm recognizer-rec-of-update-nth
    (implies (and (natp i)
                  (natp j)
                  (natp rem)
                  (field-recognizer j field)
                  (recognizer-rec i rem frame))
             (recognizer-rec i rem (update-nth j field frame)))
    :hints
    (("Goal"
      :induct (creator-rec i rem)
      :in-theory (disable update-nth
                          nth)))))

(verify-guards updater)

(defthm recognizer-of-updater
  (recognizer (updater i field frame))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (updater i field frame)) t))
   (:forward-chaining :trigger-terms ((updater i field frame)))))

;; TODO: delete
;; (local
;;   (defthm len-of-view-rec
;;     (implies (and (natp i)
;;                   (natp rem)
;;                   (<= (+ i rem) (n))
;;                   (recognizer frame))
;;              (equal (len (view-rec i rem frame))
;;                     (len frame)))))

;; (local
;;   (defthmd field-recognizer-of-nth-force
;;     (implies (force (and (natp i)
;;                          (< i (n))
;;                          (recognizer frame)))
;;              (field-recognizer i (nth i frame)))
;;     :hints
;;     (("Goal"
;;       :use field-recognizer-of-nth))))

;; (local
;;   (defthmd recognizer-rec-of-update-nth-force
;;     (implies (force (and (natp i)
;;                          (natp rem)
;;                          (natp j)
;;                          (< i (n))
;;                          (equal (+ i rem) (n))
;;                          (< j (n))
;;                          (field-recognizer j field)
;;                          (recognizer frame)))
;;              (recognizer-rec i j rem (update-nth j field frame)))
;;     :hints
;;     (("Goal"
;;       :use recognizer-rec-of-update-nth))))

;; TODO: delete
;; (local
;;   (encapsulate ()
;;     (local
;;       (include-book "std/lists/update-nth" :dir :system))

;;     (defthm nthcdr-of-view-rec
;;       (implies (and (natp i)
;;                     (natp j)
;;                     (natp rem)
;;                     (< i (n))
;;                     (recognizer frame))
;;                (equal (nthcdr i (view-rec j rem frame))
;;                       (view-rec (+ i j) (- rem i) (nthcdr i frame))))
;;       :hints
;;       (("Goal"
;;         :induct (dec-inc-dec-ind i j rem))
;;        ("Subgoal *1/2.2"
;;         :expand ((nthcdr i (view-rec (+ 1 j) (+ -1 rem) frame))
;;                  (nthcdr i frame)))))))

;; (local
;;   (encapsulate ()
;;     (local
;;       (include-book "arithmetic/top" :dir :system))

;;     (local
;;       (in-theory
;;         (enable posp)))

;;     (local
;;       (defthm nthcdr-of-view-rec
;;         (implies (and (natp i)
;;                       (natp rem)
;;                       (< i (n))
;;                       (equal (+ i rem) (n))
;;                       (recognizer frame))
;;                  (equal (nthcdr (n) (view-rec i rem frame))
;;                         (name)))
;;         :hints
;;         (("Goal"
;;           :induct (view-rec i rem frame)))))

;;     (defthm recognizer-rec-of-view-rec
;;       (implies (and (natp i)
;;                     (posp rem)
;;                     (< i (n))
;;                     (equal (+ i rem) (n))
;;                     (natp j)
;;                     (natp lem)
;;                     (<= j i)
;;                     (equal (+ j lem) (+ i rem))
;;                     (recognizer frame))
;;                (recognizer-rec i j rem (view-rec j lem frame)))
;;       :hints
;;       (("Goal"
;;         :induct (creator-rec i rem)
;;         :in-theory (e/d (field-recognizer-of-nth-force
;;                          recognizer-rec-of-update-nth-force)
;;                         (recognizer)))))))

(local
  (defthm nthcdr-of-view-rec
    (equal (nthcdr rem (view-rec i rem frame))
           (name))))

(local
  (defthm len-of-view-rec
    (implies (and (natp i)
                  (natp rem))
             (equal (len (view-rec i rem frame))
                    rem))))

(local
  (defthm consp-of-view-rec
    (equal (consp (view-rec i rem frame))
           (posp rem))))

(local
  (defthm car-of-view-rec
    (implies (and (natp i)
                  (natp rem))
             (equal (car (view-rec i rem frame))
                    (and (< 0 rem)
                         (field-fixer i (nth i frame)))))
    :hints
    (("Goal"
      :expand ((view-rec i 1 frame))))))

;; TODO: delete?
;; (local
;;   (defun dec-inc-inc-dec-ind (i j k rem)
;;     (declare (xargs :guard (and (natp i)
;;                                 (natp j)
;;                                 (natp k)
;;                                 (natp rem))))
;;     (if (or (zp i)
;;             (zp rem))
;;         (list i j k rem)
;;         (dec-inc-inc-dec-ind (1- i) (1+ j) (1+ k) (1- rem)))))

(local
  (defthm nth-of-view-rec
    (implies (and (natp i)
                  (natp j)
                  (natp rem)
                  (< i rem))
             (equal (nth i (view-rec j rem frame))
                    (field-fixer (+ i j) (nth (+ i j) frame))))
    :hints
    (("Goal"
      :induct (dec-inc-dec-ind i j rem)
      :in-theory (enable acl2::nth-when-too-large)))))

(local
  (defthm recognizer-rec-of-view-rec
    (implies (and (natp i)
                  (natp rem)
                  (<= (+ i rem) (n))
                  (recognizer-rec i rem frame))
             (recognizer-rec i rem (view-rec 0 (n) frame)))
    :hints
    (("Goal"
      :induct (recognizer-rec i rem frame)
      :in-theory (disable nth
                          view-rec)))))

(verify-guards view)

(defthm recognizer-of-view
  (recognizer (view frame))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (view frame)) t))
   (:forward-chaining :trigger-terms ((view frame)))))

(defthm booleanp-of-equiv-rec
  (booleanp (equiv-rec i rem frame1 frame2))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (equiv-rec i rem frame1 frame2)) t))
   (:type-prescription :typed-term (equiv-rec i rem frame1 frame2)))
  :hints
  (("Goal"
    :in-theory (disable accessor))))

(defthm booleanp-of-equiv
  (booleanp (equiv frame1 frame2))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (equiv frame1 frame2)) t))
   (:type-prescription :typed-term (equiv frame1 frame2))))


;;;; Bad Arguments
(local
  (defthm fixer-bad-arg-1
    (implies (not (recognizer frame))
             (equal (fixer frame)
                    (creator)))))

(local
  (defthm accessor-bad-arg-1
    (implies (not (natp i))
             (equal (accessor i frame)
                    (accessor 0 frame)))))

;; TODO: delete
;; (local
;;   (defthm car-creator-rec
;;     ;; TODO: revisit theorem names
;;     (implies (posp rem)
;;              (equal (car (creator-rec i rem))
;;                     (initial-value i)))
;;     :hints
;;     (("Subgoal *1/3"
;;       :expand ((creator-rec i 1))))))

;; (local
;;   (defthm accessor-rec-of-creator-rec
;;     (implies (and (natp i)
;;                   (natp j)
;;                   (natp rem)
;;                   (< i rem))
;;              (equal (accessor-rec i (creator-rec i rem))
;;                     (initial-value (+ i j))))
;;     :hints
;;     (("Goal"
;;       :induct (dec-inc-dec-ind i j rem)))))

(local
  (defthm accessor-bad-arg-2
    (implies (and (natp i)
                  (< i (n))
                  (not (recognizer frame)))
             (equal (accessor i frame)
                    (initial-value i)))))

(local
  (defthm updater-bad-arg-1
    (implies (not (natp i))
             (equal (updater i field frame)
                    (updater 0 field frame)))))

(local
  (defthm updater-bad-arg-2
    (implies (not (field-recognizer i field))
             (equal (updater i (field-fixer i field) frame)
                    (updater i field frame)))))

(local
  (defthm updater-bad-arg-3
    (implies (and (natp i)
                  (not (recognizer frame)))
             (equal (updater i field frame)
                    (updater i field (creator))))))

(local
  (defthm view-rec-of-creator-rec
    (implies (and (natp i)
                  (natp rem)
                  (<= (+ i rem) (n)))
             (equal (view-rec i rem (creator-rec 0 (n)))
                    (creator-rec i rem)))))

(local
  (defthm view-bad-arg-1
    (implies (not (recognizer frame))
             (equal (view frame)
                    (creator)))))

(local
  (defthm equiv-rec-bad-arg-1
    (implies (not (natp i))
             (equal (equiv-rec i rem frame1 frame2)
                    (equiv-rec 0 rem frame1 frame2)))))

(local
  (defthm equiv-rec-bad-arg-2
    (implies (not (natp rem))
             (equal (equiv-rec i rem frame1 frame2)
                    t))))

(local
  (defthm equiv-rec-bad-arg-3
    (implies (not (recognizer frame1))
             (equal (equiv-rec i rem frame1 frame2)
                    (equiv-rec i rem (creator) frame2)))
    :hints
    (("Goal"
      :in-theory (disable creator
                          recognizer)))))

(local
  (defthm equiv-rec-bad-arg-4
    (implies (not (recognizer frame2))
             (equal (equiv-rec i rem frame1 frame2)
                    (equiv-rec i rem frame1 (creator))))
    :hints
    (("Goal"
      :in-theory (disable creator
                          recognizer)))))

(local
  (defthm equiv-bad-arg-1
    (implies (not (recognizer frame1))
             (equal (equiv frame1 frame2)
                    (equiv (creator) frame2)))))

(local
  (defthm equiv-bad-arg-2
    (implies (not (recognizer frame2))
             (equal (equiv frame1 frame2)
                    (equiv frame1 (creator))))))


;;;; FIELD-EQUIV Congruences
(defthm field-equiv-implies-equal-updater-2
  (implies (field-equiv i field field-equiv)
           (equal (updater i field frame)
                  (updater i field-equiv frame)))
  :rule-classes ()
  :hints
  (("Goal"
    :use field-equiv-implies-equal-field-fixer-1)))


;;;; FIXER
(defthm fixer-when-recognizer
  (implies (recognizer frame)
           (equal (fixer frame) frame)))

(defthm fixer-when-not-recognizer
  (implies (not (recognizer frame))
           (equal (fixer frame) (creator))))


;;;; Accesses
(defthm accessor-of-creator
  (implies (and (natp i)
                (< i (n)))
           (equal (accessor i (creator))
                  (initial-value i))))

;; TODO: delete
;; (local
;;   (defthm car-of-updater-rec
;;     (equal (car (updater-rec i field frame))
;;            (if (zp i)
;;                field
;;                (car frame)))))

;; (local
;;   (defthm accessor-rec-of-updater-rec
;;     (implies (and (natp i)
;;                   (< i (n))
;;                   (natp j)
;;                   (< j (n))
;;                   (field-recognizer j field)
;;                   (recognizer frame))
;;              (equal (accessor-rec i (updater-rec j field frame))
;;                     (if (equal i j)
;;                         field
;;                         (accessor-rec i frame))))
;;     :hints
;;     (("Goal"
;;       :in-theory (enable accessor-rec-downward)))))

(defthm accessor-of-updater
  (implies (and (natp i)
                (< i (n))
                (natp j)
                (< j (n)))
           (equal (accessor i (updater j field frame))
                  (if (equal i j)
                      (field-fixer i field)
                      (accessor i frame)))))

;; TODO: delete
;; (local
;;   (defthm accessor-rec-of-view-rec
;;     (implies (and (natp i)
;;                   (natp j)
;;                   (recognizer-rec j frame))
;;              (equal (accessor-rec i (view-rec j frame))
;;                     (accessor-rec i frame)))
;;     :hints
;;     (("Goal"
;;       :induct (dec-inc-cdr-ind i j frame)))))

(defthm accessor-of-view
  (implies (and (natp i)
                (< i (n)))
           (equal (accessor i (view frame))
                  (accessor i frame)))
  :hints
  (("Goal"
    :do-not-induct t)))


;;;; EQUIV-REC
(local
  (defthm equiv-rec-of-fixer-3
    (equal (equiv-rec i rem (fixer frame1) frame2)
           (equiv-rec i rem frame1 frame2))))

(local
  (defthm equiv-rec-of-fixer-4
    (equal (equiv-rec i rem frame1 (fixer frame2))
           (equiv-rec i rem frame1 frame2))))

(defthm equiv-rec-reflexive
  (equiv-rec i rem x x))

(defthmd equiv-rec-symmetric
  (equal (equiv-rec i rem x y)
         (equiv-rec i rem y x))
  :rule-classes
  ((:rewrite :loop-stopper ((x y equiv-rec))))
  :hints
  (("Goal"
    :in-theory (disable accessor))))

(defthm equiv-rec-transitive
  (implies (and (equiv-rec i rem x y)
                (equiv-rec i rem y z))
           (equiv-rec i rem x z))
  :rule-classes ()
  :hints
  (("Goal"
    :in-theory (disable accessor))))

(local
  (encapsulate ()
    (local
      (defun equiv-rec/shim (i rem frame1 frame2)
        (declare (xargs :guard t
                        :verify-guards nil
                        :measure (acl2-count rem)
                        :type-prescription :none))
        (if (zp rem)
            t
            (let ((i (nfix i)))
              (and (equal (nth-without-guard i frame1)
                          (nth-without-guard i frame2))
                   (equiv-rec/shim (1+ i) (1- rem) frame1 frame2))))))

    (local
      (defthm len-of-true-list-fix
        (equal (len (true-list-fix x))
               (len x))))

    (local
      (defthm len-when-nthcdr-true-atom
        (implies (and (natp n)
                      (nthcdr n x)
                      (atom (nthcdr n x)))
                 (equal (len x) n))
        :rule-classes
        ((:forward-chaining :trigger-terms ((nthcdr n x))))))

    (local
      (defthm frame-when-atom
        (implies (and (equal (nthcdr n frame1) (name))
                      (natp n)
                      (atom frame1))
                 (and (equal frame1 (name))
                      (equal n 0)))
        :rule-classes :forward-chaining))

    (local
      (defthm cdr-last-rw
        (equal (cdr (last x))
               (and (consp x)
                    (nthcdr (len x) x)))))

    (local
      (defthm nth-of-true-list-fix
        (equal (nth i (true-list-fix l))
               (nth i l))))

    (local
      (defthm equiv-rec/shim-of-true-list-fix-3
        (equal (equiv-rec/shim i rem (true-list-fix frame1) frame2)
               (equiv-rec/shim i rem frame1 frame2))))

    (local
      (defthm equiv-rec/shim-of-true-list-fix-4
        (equal (equiv-rec/shim i rem frame1 (true-list-fix frame2))
               (equiv-rec/shim i rem frame1 frame2))))

    (local
      (defthm recognizer-rec-of-true-list-fix
        (equal (recognizer-rec i rem (true-list-fix frame))
               (recognizer-rec i rem frame))))

    (local
      (defthm nth-equal-when-equiv-rec/shim
        (implies (and (natp i)
                      (natp rem)
                      (natp n)
                      (<= i n)
                      (< n (+ i rem))
                      (equiv-rec/shim i rem frame1 frame2))
                 (equal (nth n frame1)
                        (nth n frame2)))
        :rule-classes ()))

    (local
      (defun cdr-cdr-ind (x y)
        (declare (xargs :guard t
                        :verify-guards nil))
        (if (or (atom x)
                (atom y))
            (list x y)
            (cdr-cdr-ind (cdr x) (cdr y)))))

    (local
      (defthm subgoal-8-lemma-3
        (implies (and (consp frame1)
                      (consp frame2)
                      (equal (true-list-fix frame1)
                             (true-list-fix frame2)))
                 (equal (equal frame1 frame2)
                        (equal (cdr (last frame1))
                               (cdr (last frame2)))))
        :rule-classes ()
        :hints
        (("Goal"
          :induct (cdr-cdr-ind frame1 frame2)))))

    (local
      (include-book "std/lists/nth" :dir :system))

    (local
      (defthm subgoal-8-lemma-2
        (implies (and (equal (len frame1) (n))
                      (true-listp frame1)
                      (recognizer-rec 0 (n) frame1)
                      (equal (len frame2) (n))
                      (true-listp frame2)
                      (recognizer-rec 0 (n) frame2)
                      (equiv-rec/shim 0 (n) frame1 frame2))
                 (equal frame1 frame2))
        :rule-classes ()
        :hints
        ((acl2::equal-by-nths-hint)
         ("Subgoal 1"
          :do-not-induct t
          :use ((:instance nth-equal-when-equiv-rec/shim
                           (n acl2::n)
                           (i 0)
                           (rem (n))))))))

    (local
      (defthm subgoal-8-lemma-1
        (implies (and (equal (nthcdr (n) frame1) (name))
                      (recognizer-rec 0 (n) frame1)
                      (not (equal frame1 frame2))
                      (equal (nthcdr (n) frame2) (name))
                      (recognizer-rec 0 (n) frame2))
                 (not (equiv-rec/shim 0 (n) frame1 frame2)))
        :hints
        (("Goal"
          :use ((:instance subgoal-8-lemma-2
                           (frame1 (true-list-fix frame1))
                           (frame2 (true-list-fix frame2)))
                subgoal-8-lemma-3)))))

    (local
      (defthm equiv-rec/shim-rw
        (implies (and (natp i)
                      (natp rem)
                      (<= (+ i rem) (n))
                      (recognizer frame1)
                      (recognizer frame2))
                 (equal (equiv-rec i rem frame1 frame2)
                        (equiv-rec/shim i rem frame1 frame2)))))

    (local
      (defthm subgoal-8
        (implies (and (equal (nthcdr (n) frame1) (name))
                      (recognizer-rec 0 (n) frame1)
                      (not (equal frame1 frame2))
                      (equal (nthcdr (n) frame2) (name))
                      (recognizer-rec 0 (n) frame2))
                 (not (equiv-rec 0 (n) frame1 frame2)))))

    (local
      (in-theory
        (disable equiv-rec/shim-rw)))

    (defthmd frame-equality
      (implies (or (recognizer frame1)
                   (recognizer frame2))
               (equal (equal frame1 frame2)
                      (and (recognizer frame1)
                           (recognizer frame2)
                           (equiv-rec 0 (n) frame1 frame2))))
      :hints
      (("Goal"
        :do-not-induct t)))))

(local
  (in-theory
    (disable recognizer
             creator
             fixer
             accessor
             updater
             view)))


;;;; EQUIV
(defequiv equiv
  :hints
  (("Goal"
    :in-theory (enable equiv-rec-symmetric)
    :use ((:instance equiv-rec-transitive
                     (i 0)
                     (rem (n)))))))

(defthm equiv-def
  (equal (equiv frame1 frame2)
         (equal (fixer frame1) (fixer frame2)))
  :rule-classes :definition
  :hints
  (("Goal"
    :in-theory (enable frame-equality))))

(local
  (in-theory
    (disable equiv)))

(defthm equiv-when-equal-fixer
  (implies (equal (fixer frame1) (fixer frame2))
           (equiv frame1 frame2)))

(defthm equiv-when-recognizer
  (implies (and (recognizer frame1)
                (recognizer frame2))
           (equal (equiv frame1 frame2)
                  (equal frame1 frame2))))

(local
  (in-theory
    (disable equiv-def)))


;;;; EQUIV Congruences
(defcong equiv equal (fixer frame) 1
  :hints
  (("Goal"
    :in-theory (enable equiv-def))))

(defthm fixer-mod-equiv
  (equiv (fixer frame) frame))

(defcong equiv equal (accessor i frame) 2
  :hints
  (("Goal"
    :in-theory (enable accessor))))

(defcong equiv equal (updater i field frame) 3
  :hints
  (("Goal"
    :in-theory (enable updater))))

(defcong equiv equal (view frame) 1
  :hints
  (("Goal"
    :in-theory (enable view))))

(defcong equiv equal (equiv-rec i rem frame1 frame2) 3)

(defcong equiv equal (equiv-rec i rem frame1 frame2) 4)


;;;; View Rewrite Theorems
(local
  (defthm view-elim-lemma
    (implies (and (natp i)
                  (natp rem)
                  (<= (+ i rem) (n))
                  (recognizer frame))
             (equiv-rec i rem (view frame) frame))))

(defthm view-elim
  (implies (recognizer frame)
           (equal (view frame)
                  frame))
  :hints
  (("Goal"
    :in-theory (enable frame-equality))))

(defthm updater-of-view
  (equal (updater i field frame)
         (view (updater i field frame))))

(i-am-here)


;;;; Extensionality
(defthmd frame-extensionality
  (implies (and (recognizer frame1)
                (recognizer frame2))
           (equal (equal frame1 frame2)
                  (equiv-rec 0 (n) frame1 frame2)))
  :rule-classes
  ((:rewrite :corollary (implies (or (recognizer frame1)
                                     (recognizer frame2))
                                 (equal (equal frame1 frame2)
                                        (and (recognizer frame1)
                                             (recognizer frame2)
                                             (equiv-rec 0 (n)
                                                        (double-rewrite frame1)
                                                        (double-rewrite frame2)))))))
  :hints
  (("Goal"
    :in-theory (enable frame-equality))))

(defun-sk frame-same-fields (frame1 frame2)
  (declare (xargs :guard (and (recognizer frame1)
                              (recognizer frame2))
                  :type-prescription :none))
  (forall index
    (non-exec
      (equal (accessor i frame1)
             (accessor i frame2))))
  :rewrite :direct
  :skolem-name frame-index)

(defthm booleanp-of-frame-same-fields
  (booleanp (frame-same-fields frame1 frame2))
  :rule-classes :type-prescription)

(local
  (in-theory
    (disable frame-same-fields
             frame-same-fields-necc)))

(encapsulate ()
  (local
    (defthm frame-same-fields-reflexive
      (frame-same-fields x x)
      :hints
      (("Goal"
        :expand ((frame-same-fields x x))))))

  (local
    (defthm frame-same-fields-symmetric
      (implies (frame-same-fields x y)
               (frame-same-fields y x))
      :hints
      (("Goal"
        :in-theory (enable frame-same-fields-necc)
        :expand ((frame-same-fields y x))))))

  (local
    (defthm frame-same-fields-transitive
      (implies (and (frame-same-fields x y)
                    (frame-same-fields y z))
               (frame-same-fields x z))
      :rule-classes ()
      :hints
      (("Goal"
        :in-theory (enable frame-same-fields-necc)
        :expand ((frame-same-fields x z))))))

  (defequiv frame-same-fields
    :hints
    (("Goal"
      :use frame-same-fields-transitive))))

(defrefinement equiv frame-same-fields
  :hints
  (("Goal"
    :expand ((frame-same-fields x y)))))

(encapsulate ()
  (local
    (defthm %frame-extensionality-lemma-2
      (implies (and (recognizer frame1)
                    (recognizer frame2)
                    (equal (length frame1)
                           (length frame2))
                    (frame-same-fields frame1 frame2))
               (equiv-rec i rem frame1 frame2))
      :rule-classes ()
      :hints
      (("Subgoal *1/2"
        :use ((:instance frame-same-fields-necc
                         (index (+ -1 bound))))))))

  (local
    (defthm %frame-extensionality-lemma-1
      (implies (and (recognizer frame1)
                    (recognizer frame2)
                    (equal (length frame1)
                           (length frame2))
                    (equiv-rec (length frame1)
                               frame1 frame2))
               (frame-same-fields frame1 frame2))
      :rule-classes ()
      :hints
      (("Goal"
        :in-theory (disable equiv-def)
        :use equiv
        :expand ((frame-same-fields frame1 frame2))))))

  (local
    (defthm %frame-extensionality-lemma-0
      (implies (and (recognizer frame1)
                    (recognizer frame2)
                    (equal (length frame1)
                           (length frame2)))
               (iff (equiv-rec (length frame1) frame1 frame2)
                    (frame-same-fields frame1 frame2)))
      :rule-classes ()
      :hints
      (("Subgoal 2"
        :use ((:instance %frame-extensionality-lemma-2
                         (bound (length frame1)))))
       ("Subgoal 1"
        :use %frame-extensionality-lemma-1))))

  (defthmd frame-extensionality
    (implies (and (recognizer frame1)
                  (recognizer frame2))
             (equal (equal frame1 frame2)
                    (and (nat-equiv (length frame1) (length frame2))
                         (let ((index (frame-index frame1 frame2)))
                           (field-equiv (accessor i frame1)
                                        (accessor i frame2))))))
    :rule-classes
    ((:rewrite :corollary
               (implies (or (recognizer frame1)
                            (recognizer frame2))
                        (equal (equal frame1 frame2)
                               (and (recognizer frame1)
                                    (recognizer frame2)
                                    (equal (length (double-rewrite frame1))
                                           (length (double-rewrite frame2)))
                                    (let ((index (frame-index frame1 frame2)))
                                      (equal (accessor i frame1)
                                             (accessor i frame2))))))))
    :hints
    (("Goal"
      :do-not-induct t
      :in-theory (enable frame-same-fields
                         frame-equality)
      :use %frame-extensionality-lemma-0))))


;;;; FIELD-COPY
(encapsulate (((field-copy * *) => *
               :formals (field1 field2)
               :guard (and (field-recognizer field1)
                           (field-recognizer field2))))
  (local
    (defun field-copy (field1 field2)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore field1))
      (field-fixer field2)))

  (local
    (defcong field-equiv equal (field-copy field1 field2) 1))

  (local
    (defcong field-equiv equal (field-copy field1 field2) 2))

  (defthm field-copy-rw
    (equal (field-copy field1 field2)
           (field-fixer field2))))

(defcong field-equiv equal (field-copy field1 field2) 1)

(defcong field-equiv equal (field-copy field1 field2) 2)


;;;; `COPY-REC'
(defun copy-rec (bound frame1 frame2)
  (declare (xargs :guard (and (natp bound)
                              (recognizer frame1)
                              (<= bound (length frame1))
                              (recognizer frame2)
                              (<= bound (length frame2)))
                  :type-prescription :none))
  (if (zp bound)
      (fixer frame1)
      (let* ((index (1- bound))
             (field1 (accessor i frame1))
             (field2 (accessor i frame2))
             (field1 (field-copy field1 field2))
             (frame1 (updater index field1 frame1))
             (frame2 (updater index field2 frame2)))
        (copy-rec index frame1 frame2))))

(local
  (defthm recognizer-of-copy-rec
    (recognizer (copy-rec bound frame1 frame2))
    :rule-classes
    ((:forward-chaining :trigger-terms ((copy-rec bound frame1 frame2))))))

(local
  (encapsulate ()
    (local
      (defthm length-of-copy-rec-lemma
        (equal (length (copy-rec bound frame1 frame2))
               (length (double-rewrite frame1)))))

    (local
      (defthm accessor-of-copy-rec-lemma
        (equal (accessor i (copy-rec bound frame1 frame2))
               (cond
                 ((<= (length (double-rewrite frame1)) (nfix index))
                  (initial-value))
                 ((< (nfix index) (nfix (double-rewrite bound)))
                  (accessor i (double-rewrite frame2)))
                 (t
                  (accessor i (double-rewrite frame1)))))))

    (local
      (in-theory
        (e/d (frame-extensionality)
             ((:i copy-rec)))))

    (local
      (defthm nat-equiv-implies-equal-copy-rec-1-lemma
        (implies (nat-equiv (double-rewrite bound)
                            (double-rewrite bound-equiv))
                 (equiv-rec b
                            (copy-rec bound frame1 frame2)
                            (copy-rec bound-equiv frame1 frame2)))))

    (defcong nat-equiv equal (copy-rec bound frame1 frame2) 1)

    (local
      (defthm equiv-implies-equal-copy-rec-2-lemma
        (implies (equiv (double-rewrite frame1)
                        (double-rewrite frame1-equiv))
                 (equiv-rec b
                            (copy-rec bound frame1 frame2)
                            (copy-rec bound frame1-equiv frame2)))))

    (defcong equiv equal (copy-rec bound frame1 frame2) 2)

    (local
      (defthm equiv-implies-equal-copy-rec-3-lemma
        (implies (equiv (double-rewrite frame2)
                        (double-rewrite frame2-equiv))
                 (equiv-rec b
                            (copy-rec bound frame1 frame2)
                            (copy-rec bound frame1 frame2-equiv)))))

    (defcong equiv equal (copy-rec bound frame1 frame2) 3)

    (defthm length-of-copy-rec
      (equal (length (copy-rec bound frame1 frame2))
             (length frame1)))

    (defthm accessor-of-copy-rec
      (equal (accessor i (copy-rec bound frame1 frame2))
             (cond
               ((<= (length frame1) (nfix index))
                (initial-value))
               ((< (nfix index) (nfix bound))
                (accessor i frame2))
               (t
                (accessor i frame1)))))))

(local
  (in-theory
    (disable copy-rec)))


;;;; `COPY'
(defun copy (frame1 frame2)
  (declare (xargs :guard (and (recognizer frame1)
                              (recognizer frame2))
                  :type-prescription :none))
  (let* ((length2 (length frame2))
         (frame1 (resizer length2 frame1)))
    (copy-rec length2 frame1 frame2)))

(defthm recognizer-of-copy
  (recognizer (copy frame1 frame2))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (copy frame1 frame2)) t))
   (:forward-chaining :trigger-terms ((copy frame1 frame2)))))

(defcong equiv equal (copy frame1 frame2) 1)

(defcong equiv equal (copy frame1 frame2) 2)

(encapsulate ()
  (local
    (defthm %copy-rw-lemma
      (equiv-rec b
                 (copy-rec (length frame2)
                           (resizer (length frame2) frame1)
                           frame2)
                 frame2)))

  (local
    (in-theory
      (enable frame-extensionality)))

  (defthm copy-rw
    (equal (copy frame1 frame2)
           (fixer frame2))))

(local
  (in-theory
    (disable copy)))


;;;; Field Export
(encapsulate (((field-export-p *) => *
               :formals (x)
               :guard t)
              ((field-export *) => *
               :formals (field)
               :guard (field-recognizer field))
              ((field-import * *) => *
               :formals (export field)
               :guard (and (field-export-p export)
                           (field-recognizer field))))
  (local
    (defun field-export-p (x)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (field-recognizer i x)))

  (defthm booleanp-of-field-export-p
    (booleanp (field-export-p x))
    :rule-classes :type-prescription)

  (local
    (defun field-export (field)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (field-fixer field)))

  (defthm field-export-p-of-field-export
    (field-export-p (field-export field))
    :rule-classes
    ((:forward-chaining :trigger-terms ((field-export field)))))

  (defcong field-equiv equal (field-export field) 1)

  (local
    (defun field-import (export field)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore field))
      (field-fixer export)))

  (defthm field-recognizer-of-field-import
    (field-recognizer (field-import export field))
    :rule-classes
    ((:forward-chaining :trigger-terms ((field-import export field)))))

  (defcong field-equiv equal (field-import export field) 2)

  (defthm field-import-ignores-2
    (equal (field-import export field)
           (field-import export :ignore))
    :rule-classes
    ((:rewrite :corollary (implies (syntaxp (not (equal field '':ignore)))
                                   (equal (field-import export field)
                                          (field-import export :ignore))))))

  (defthm field-export-of-field-import
    (implies (field-export-p export)
             (equal (field-export (field-import export field))
                    export)))

  (defthm field-import-of-field-export
    (equal (field-import (field-export field1) field2)
           (field-fixer field1))))


;;;; `EXPORTP-REC'
(defun exportp-rec (x)
  (declare (xargs :guard t
                  :type-prescription :none))
  (if (atom x)
      (null x)
      (and (field-export-p (car x))
           (exportp-rec (cdr x)))))

(defthm exportp-rec-tp
  (booleanp (exportp-rec x))
  :rule-classes :type-prescription)

(defthm exportp-rec-cr
  (implies (exportp-rec x)
           (true-listp x))
  :rule-classes :compound-recognizer)

(defthm field-export-p-of-nth
  (implies (and (natp n)
                (< n (len x))
                (exportp-rec x))
           (field-export-p (nth n x))))


;;;; `EXPORTP'
(defun exportp (x)
  (declare (xargs :guard t
                  :type-prescription :none))
  (and (consp x)
       (equal (car x) (name))
       (exportp-rec (cdr x))))

(defthm exportp-tp
  (booleanp (exportp x))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (exportp x)) t))
   (:type-prescription :typed-term (exportp x))))

(defthm exportp-cr
  (implies (exportp x)
           (and (consp x)
                (true-listp x)))
  :rule-classes :compound-recognizer)


;;;; `EXPORT-ACC'
(defun export-acc (bound acc frame)
  (declare (xargs :guard (and (natp bound)
                              (true-listp acc)
                              (exportp-rec acc)
                              (recognizer frame)
                              (<= bound (length frame)))
                  :type-prescription :none))
  (if (zp bound)
      (true-list-fix acc)
      (let* ((index (1- bound))
             (field (accessor i frame))
             (field-export (field-export field)))
        (export-acc index
                    (cons field-export acc)
                    frame))))

(defthm export-acc-tp
  (true-listp (export-acc bound acc frame))
  :rule-classes
  ((:rewrite :corollary (equal (true-listp (export-acc bound acc frame)) t))
   (:type-prescription :typed-term (export-acc bound acc frame)
                       :corollary (implies (true-listp acc)
                                           (true-listp (export-acc bound acc frame))))))

(defthm exportp-rec-of-export-acc
  (implies (true-listp acc)
           (equal (exportp-rec (export-acc bound acc frame))
                  (exportp-rec acc))))

(defcong nat-equiv equal (export-acc bound acc frame) 1
  :hints
  (("Goal"
    :induct (double-dec-ind bound bound-equiv)
    :in-theory (disable acl2::nat-equiv-implies-equal-zp-1))))

(defcong list-equiv equal (export-acc bound acc frame) 2)

(defcong equiv equal (export-acc bound acc frame) 3)

(defthm len-of-export-acc
  (equal (len (export-acc bound acc frame))
         (+ (nfix bound) (len acc))))

(encapsulate ()
  (local
    (defthm nth-of-true-list-fix
      (equal (nth n (true-list-fix x))
             (nth n x))))

  (local
    (defthm nth-of-export-acc-lemma
      (implies (and (natp n)
                    (natp bound))
               (equal (nth n (export-acc bound acc frame))
                      (cond
                        ((< n bound)
                         (field-export (accessor (double-rewrite n) frame)))
                        ((< n (+ bound (len acc)))
                         (nth (- n bound) acc))
                        (t
                         nil))))))

  (defthm nth-of-export-acc
    (equal (nth n (export-acc bound acc frame))
           (let ((n (nfix n))
                 (bound (nfix bound)))
             (cond
               ((< n bound)
                (field-export (accessor n frame)))
               ((< n (+ bound (len acc)))
                (nth (- n bound) acc))
               (t
                nil))))
    :hints
    (("Goal"
      :use ((:instance nth-of-export-acc-lemma
                       (n (nfix n))
                       (bound (nfix bound))))))))


;;;; `EXPORT'
(defun export (frame)
  (declare (xargs :guard (recognizer frame)
                  :type-prescription :none))
  (cons (name)
        (export-acc (length frame) () frame)))

(defthm export-tp
  (and (consp (export frame))
       (true-listp (export frame)))
  :rule-classes :type-prescription)

(defthm exportp-of-export
  (exportp (export frame))
  :rule-classes
  ((:rewrite :corollary (equal (exportp (export frame)) t))
   (:forward-chaining :trigger-terms ((export frame)))))

(defcong equiv equal (export frame) 1)


;;;; `IMPORT-REC'
(defun import-rec (list index frame)
  (declare (xargs :guard (and (exportp-rec list)
                              (natp index)
                              (recognizer frame)
                              (<= (+ (len list) index) (length frame)))
                  :type-prescription :none))
  (if (atom list)
      (fixer frame)
      (let* ((index (nfix index))
             (field (accessor i frame))
             (field (field-import (car list) field))
             (frame (updater i field frame)))
        (import-rec (cdr list) (1+ index) frame))))

(defthm recognizer-of-import-rec
  (recognizer (import-rec list index frame))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (import-rec list index frame)) t))
   (:forward-chaining :trigger-terms ((import-rec list index frame)))))

(defcong nat-equiv equal (import-rec list index frame) 2)

(defcong equiv equal (import-rec list index frame) 3)

(defthm length-of-import-rec
  (equal (length (import-rec list index frame))
         (length frame)))

(encapsulate ()
  (local
    (defthm import-rec-of-updater
      (implies (and (natp index1)
                    (natp index2))
               (equal (import-rec list index1 (updater index2 field frame))
                      (if (or (atom list)
                              (< index2 index1)
                              (<= (+ (len (double-rewrite list)) index1) index2))
                          (updater index2 field (import-rec list index1 frame))
                          (import-rec list index1 frame))))))

  (local
    (defthm accessor-of-import-rec-lemma
      (implies (and (natp index1)
                    (natp index2))
               (equal (accessor i1 (import-rec list index2 frame))
                      (cond
                        ((or (< index1 index2)
                             (<= (length frame) index1))
                         (accessor i1 frame))
                        ((< index1 (+ (len (double-rewrite list)) index2))
                         (field-import (nth (- index1 index2) (double-rewrite list))
                                       :ignore))
                        (t
                         (accessor i1 frame)))))))

  (defthm accessor-of-import-rec
    (equal (accessor i1 (import-rec list index2 frame))
           (let ((index1 (nfix index1))
                 (index2 (nfix index2)))
             (cond
               ((or (< index1 index2)
                    (<= (length frame) index1))
                (accessor i1 frame))
               ((< index1 (+ (len list) index2))
                (field-import (nth (- index1 index2) list)
                              :ignore))
               (t
                (accessor i1 frame)))))
    :hints
    (("Goal"
      :use ((:instance accessor-of-import-rec-lemma
                       (index1 (nfix index1))
                       (index2 (nfix index2))))))))


;;;; `IMPORT'
(defun import (export frame)
  (declare (xargs :guard (and (exportp export)
                              (recognizer frame))
                  :type-prescription :none))
  (if (exportp export)
      (let* ((list (cdr export))
             (frame (resizer (len list) frame)))
        (import-rec list 0 frame))
      (creator)))

(defthm recognizer-of-import
  (recognizer (import export frame))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (import export frame)) t))
   (:forward-chaining :trigger-terms ((import export frame)))))

(defcong equiv equal (import export frame) 2)

(encapsulate ()
  (local
    (defthm import-ignores-2-lemma
      (implies (exportp-rec list)
               (equiv-rec b
                          (import-rec list
                                      0 (resizer (len list) frame))
                          (import-rec list
                                      0
                                      (resizer (len list) :ignore))))
      :hints
      (("Goal"
        :induct (equiv-rec-induction b frame :ignore)))))

  (local
    (in-theory
      (enable frame-extensionality)))

  (defthm import-ignores-2
    (equal (import export frame)
           (import export :ignore))
    :rule-classes
    ((:rewrite :corollary (implies (syntaxp (not (equal frame '':ignore)))
                                   (equal (import export frame)
                                          (import export :ignore)))))))


;;;; `EXPORT' and `IMPORT' Compositions
(encapsulate ()
  (local
    (include-book "std/lists/nth" :dir :system))

  (local
    (defthm nth-of-cons
      (equal (nth n (cons a d))
             (if (zp n)
                 a
                 (nth (1- n) d)))))

  (defthm export-of-import
    (implies (exportp export)
             (equal (export (import export frame))
                    export))
    :hints
    ((acl2::equal-by-nths-hint))))

(encapsulate ()
  (local
    (defthm import-of-export-lemma
      (equiv-rec b
                 (import-rec (export-acc (length frame1)
                                         () frame1)
                             0 (resizer (length frame1) :ignore))
                 frame1)))

  (local
    (in-theory
      (enable frame-extensionality)))

  (defthm import-of-export
    (equal (import (export frame1) frame2)
           (fixer frame1))))


;;;; Constraints
(defconst *exports* '(name
                      n
                      initial-value
                      field-recognizer
                      field-fixer
                      field-equiv
                      ;; field-copy
                      ;; field-export-p
                      ;; field-export
                      ;; field-import

                      recognizer-rec
                      recognizer
                      creator-rec
                      creator
                      fixer
                      accessor-rec
                      accessor
                      updater-rec
                      updater
                      view-rec
                      view
                      equiv-rec
                      equiv
                      ;; equiv-rec-induction
                      ;; frame-same-fields
                      ;; frame-index
                      ;; copy-rec
                      ;; copy
                      ;; exportp-rec
                      ;; exportp
                      ;; export-acc
                      ;; export
                      ;; import-rec
                      ;; import
                      ))

(encapsulate ()
  (local
    (include-book "../../utilities/top"))

  (make-event
    `(defconst *constraints*
       ',(collect-constraint-info *exports* (w state)))))

(in-theory
  (disable recognizer-rec
           (recognizer-rec)
           recognizer
           (recognizer)
           creator-rec
           (creator-rec)
           creator
           (creator)
           fixer
           (fixer)
           length
           (length)
           resizer-rec
           (resizer-rec)
           resizer
           (resizer)
           accessor-rec
           (accessor-rec)
           accessor
           (accessor)
           updater-rec
           (updater-rec)
           updater
           (updater)
           equiv-rec
           (equiv-rec)
           equiv
           (equiv)
           equiv-rec-induction
           (equiv-rec-induction)
           frame-same-fields
           copy-rec
           (copy-rec)
           copy
           (copy)
           exportp-rec
           (exportp-rec)
           exportp
           (exportp)
           export-acc
           (export-acc)
           export
           (export)
           import-rec
           (import-rec)
           import
           (import)))
