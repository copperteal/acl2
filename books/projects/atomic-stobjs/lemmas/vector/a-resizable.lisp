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


(in-package "LEM/VECTOR$A")
(set-verify-guards-eagerness 2)

(include-book "nat-defuns")
(local
  (include-book "nat-types"))
(include-book "std/lists/equiv" :dir :system)


;;;; Element Constraints
(encapsulate (((name) => *
               :formals ()
               :guard t)
              ((default-length) => *
               :formals ()
               :guard t)
              ((initial-element) => *
               :formals ()
               :guard t)
              ((element-recognizer *) => *
               :formals (x)
               :guard t)
              ((element-fixer *) => *
               :formals (element)
               :guard (element-recognizer element))
              ((element-equiv * *) => *
               :formals (element1 element2)
               :guard (and (element-recognizer element1)
                           (element-recognizer element2))))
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
    (defun default-length ()
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      0))

  (defthm default-length-tp
    (natp (default-length))
    :rule-classes :type-prescription)

  (local
    (defun initial-element ()
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      nil))

  (local
    (defun element-recognizer (x)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore x))
      t))

  (defthm booleanp-of-element-recognizer
    (booleanp (element-recognizer x))
    :rule-classes :type-prescription)

  (defthm element-recognizer-of-initial-element
    (element-recognizer (initial-element))
    :rule-classes
    ((:forward-chaining :trigger-terms ((initial-element)))))

  (local
    (defun element-fixer (element)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      element))

  (defthm element-recognizer-of-element-fixer
    (element-recognizer (element-fixer element))
    :rule-classes
    ((:forward-chaining :trigger-terms ((element-fixer element)))))

  (defthm element-fixer-when-element-recognizer
    (implies (element-recognizer element)
             (equal (element-fixer element)
                    element)))

  (local
    (defun element-equiv (element1 element2)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (equal (element-fixer element1)
             (element-fixer element2))))

  (defthm element-equiv-rw
    (equal (element-equiv element1 element2)
           (equal (element-fixer element1)
                  (element-fixer element2)))))

(defequiv element-equiv)

(defthm element-equiv-when-equal-element-fixer
  (implies (equal (element-fixer element1) (element-fixer element2))
           (element-equiv element1 element2)))

(defthm element-equiv-when-element-recognizer
  (implies (and (element-recognizer element1)
                (element-recognizer element2))
           (equal (element-equiv element1 element2)
                  (equal element1 element2))))

(defcong element-equiv equal (element-fixer element) 1)

(defthm element-fixer-mod-element-equiv
  (element-equiv (element-fixer element) element))

(local
  (in-theory
    (disable element-equiv-rw)))


;;;; Definitions
(defun recognizer-rec (x)
  (declare (xargs :guard t
                  :type-prescription :none))
  (if (consp x)
      (and (element-recognizer (car x))
           (recognizer-rec (cdr x)))
      (equal x (name))))

(defun recognizer (x)
  (declare (xargs :guard t
                  :type-prescription :none))
  (recognizer-rec x))

(defun creator-rec (length)
  (declare (xargs :guard (natp length)
                  :type-prescription :none))
  (if (zp length)
      (name)
      (cons (initial-element)
            (creator-rec (1- length)))))

(local
  (in-theory
    (disable (:e creator-rec))))

(defun creator ()
  (declare (xargs :guard t
                  :type-prescription :none))
  (creator-rec (default-length)))

(local
  (in-theory
    (disable (:e creator))))

(defun fixer (vector)
  (declare (xargs :guard (recognizer vector)
                  :type-prescription :none))
  (if (recognizer vector)
      vector
      (creator)))

(defun length (vector)
  (declare (xargs :guard (recognizer vector)
                  :type-prescription :none))
  (let ((vector (fixer vector)))
    (len vector)))

(defun resizer-rec (length vector)
  (declare (xargs :guard (natp length)
                  :type-prescription :none))
  (if (zp length)
      (name)
      (if (consp vector)
          (cons (car vector)
                (resizer-rec (1- length)
                             (cdr vector)))
          (cons (initial-element)
                (resizer-rec (1- length)
                             vector)))))

(defun resizer (length vector)
  (declare (xargs :guard (and (natp length)
                              (recognizer vector))
                  :type-prescription :none))
  (let ((length (nfix length))
        (vector (fixer vector)))
    (fixer (resizer-rec length vector))))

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
  (declare (xargs :guard (and (natp index)
                              (recognizer vector)
                              (< index (length vector)))
                  :type-prescription :none))
  (let ((index (nfix index))
        (vector (fixer vector)))
    (element-fixer (accessor-rec index vector))))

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
  (declare (xargs :guard (and (natp index)
                              (element-recognizer element)
                              (recognizer vector)
                              (< index (length vector)))
                  :type-prescription :none))
  (let ((index (nfix index))
        (element (element-fixer element))
        (vector (fixer vector)))
    (fixer (updater-rec index element vector))))

(defun equiv-rec (bound vector1 vector2)
  (declare (xargs :guard (and (natp bound)
                              (recognizer vector1)
                              (<= bound (length vector1))
                              (recognizer vector2)
                              (<= bound (length vector2)))
                  :type-prescription :none))
  (if (zp bound)
      t
      (let ((index (1- bound)))
        (and (equal (accessor index vector1)
                    (accessor index vector2))
             (equiv-rec index vector1 vector2)))))

(defun equiv (vector1 vector2)
  (declare (xargs :guard (and (recognizer vector1)
                              (recognizer vector2))
                  :type-prescription :none))
  (and (equal (length vector1) (length vector2))
       (equiv-rec (length vector1) vector1 vector2)))


;;;; Return Types
(local
  (defthm booleanp-of-recognizer-rec
    (booleanp (recognizer-rec x))
    :rule-classes :type-prescription))

(defthm booleanp-of-recognizer
  (booleanp (recognizer x))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (recognizer x)) t))
   (:type-prescription :typed-term (recognizer x))))

(defthm recognizer-cr
  (implies (recognizer x)
           (or (and (consp x)
                    (not (true-listp x)))
               (and (symbolp x)
                    (not (equal x nil))
                    (not (equal x t)))))
  :rule-classes :compound-recognizer)

(local
  (defthm recognizer-rec-of-creator-rec
    (recognizer-rec (creator-rec length))
    :rule-classes
    ((:forward-chaining :trigger-terms ((creator-rec length))))))

(defthm recognizer-of-creator
  (recognizer (creator))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (creator)) t))
   (:forward-chaining :trigger-terms ((creator)))))

(defthm recognizer-of-fixer
  (recognizer (fixer vector))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (fixer vector)) t))
   (:forward-chaining :trigger-terms ((fixer vector)))))

(defthm natp-of-length
  (natp (length vector))
  :rule-classes
  ((:rewrite :corollary (equal (natp (length vector)) t))
   (:type-prescription :typed-term (length vector))))

(local
  (defthm recognizer-rec-of-resizer-rec
    (implies (recognizer-rec vector)
             (recognizer-rec (resizer-rec length vector)))))

(defthm recognizer-of-resizer
  (recognizer (resizer length vector))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (resizer length vector)) t))
   (:forward-chaining :trigger-terms ((resizer length vector)))))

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
      :expand ((creator-rec 1))))))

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
  ((:rewrite :corollary (equal (element-recognizer (accessor index vector)) t))
   (:forward-chaining :trigger-terms ((accessor index vector)))))

(local
  (defthm recognizer-rec-of-updater-rec
    (implies (and (element-recognizer element)
                  (recognizer-rec vector))
             (recognizer-rec (updater-rec index element vector)))))

(defthm recognizer-of-updater
  (recognizer (updater index element vector))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (updater index element vector)) t))
   (:forward-chaining :trigger-terms ((updater index element vector)))))

(defthm booleanp-of-equiv-rec
  (booleanp (equiv-rec bound vector1 vector2))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (equiv-rec bound vector1 vector2)) t))
   (:type-prescription :typed-term (equiv-rec bound vector1 vector2))))

(defthm booleanp-of-equiv
  (booleanp (equiv vector1 vector2))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (equiv vector1 vector2)) t))
   (:type-prescription :typed-term (equiv vector1 vector2))))


;;;; Bad Arguments
(local
  (defthm fixer-bad-arg-1
    (implies (not (recognizer vector))
             (equal (fixer vector)
                    (creator)))))

(local
  (defthm len-of-creator-rec
    (implies (natp length)
             (equal (len (creator-rec length))
                    length))))

(local
  (defthm length-bad-arg-1
    (implies (not (recognizer vector))
             (equal (length vector)
                    (default-length)))))

(local
  (defthm resizer-bad-arg-1
    (implies (not (natp length))
             (equal (resizer length vector)
                    (resizer 0 vector)))))

(local
  (defthm resizer-bad-arg-2
    (implies (not (recognizer vector))
             (equal (resizer length vector)
                    (resizer length (creator))))))

(local
  (defthm accessor-bad-arg-1
    (implies (not (natp index))
             (equal (accessor index vector)
                    (accessor 0 vector)))))

(local
  (defun double-dec-ind (index1 index2)
    (declare (xargs :guard (and (natp index1)
                                (natp index2))))
    (if (or (zp index1)
            (zp index2))
        (list index1 index2)
        (double-dec-ind (1- index1)
                        (1- index2)))))

(local
  (defthm accessor-rec-of-creator-rec
    (equal (accessor-rec index (creator-rec length))
           (initial-element))
    :hints
    (("Goal"
      :induct (double-dec-ind index length)))))

(local
  (defthm accessor-bad-arg-2
    (implies (not (recognizer vector))
             (equal (accessor index vector)
                    (initial-element)))))

(local
  (defthm updater-bad-arg-1
    (implies (not (natp index))
             (equal (updater index element vector)
                    (updater 0 element vector)))))

(local
  (defthm updater-bad-arg-2
    (implies (not (element-recognizer element))
             (equal (updater index (element-fixer element) vector)
                    (updater index element vector)))))

(local
  (defthm updater-bad-arg-3
    (implies (not (recognizer vector))
             (equal (updater index element vector)
                    (updater index element (creator))))))

(local
  (defthm equiv-rec-bad-arg-1
    (implies (not (natp bound))
             (equal (equiv-rec bound vector1 vector2)
                    t))))

(local
  (defthm equiv-rec-bad-arg-2
    (implies (not (recognizer vector1))
             (equal (equiv-rec bound vector1 vector2)
                    (equiv-rec bound (creator) vector2)))))

(local
  (defthm equiv-rec-bad-arg-3
    (implies (not (recognizer vector2))
             (equal (equiv-rec bound vector1 vector2)
                    (equiv-rec bound vector1 (creator))))))

(local
  (defthm equiv-bad-arg-1
    (implies (not (recognizer vector1))
             (equal (equiv vector1 vector2)
                    (equiv (creator) vector2)))))

(local
  (defthm equiv-bad-arg-2
    (implies (not (recognizer vector2))
             (equal (equiv vector1 vector2)
                    (equiv vector1 (creator))))))


;;;; NAT-EQUIV and ELEMENT-EQUIV Congruences
(defcong nat-equiv equal (resizer length vector) 1)

(defcong nat-equiv equal (accessor index vector) 1)

(defcong nat-equiv equal (updater index element vector) 1)

(defcong element-equiv equal (updater index element vector) 2)

(defcong nat-equiv equal (equiv-rec bound vector1 vector2) 1
  :hints
  (("Goal"
    :induct (double-dec-ind bound bound-equiv)
    :in-theory (disable accessor
                        acl2::nat-equiv-implies-equal-zp-1))))


;;;; FIXER
(defthm fixer-when-recognizer
  (implies (recognizer vector)
           (equal (fixer vector) vector)))

(defthm fixer-when-not-recognizer
  (implies (not (recognizer vector))
           (equal (fixer vector) (creator))))


;;;; Lengths
(defthm length-of-creator
  (equal (length (creator))
         (default-length)))

(local
  (defthm length-of-fixer
    (equal (length (fixer vector))
           (length vector))))

(local
  (defthm len-of-resizer-rec
    (implies (natp length)
             (equal (len (resizer-rec length vector))
                    length))))

(local
  (defthm length-of-resizer-weak
    (implies (natp length)
             (equal (length (resizer length vector))
                    length))))

(defthm length-of-resizer
  (equal (length (resizer length vector))
         (nfix length)))

(local
  (defthm len-of-updater-rec
    (implies (recognizer-rec vector)
             (equal (len (updater-rec index element vector))
                    (len (double-rewrite vector))))
    :hints
    (("Goal"
      :in-theory (enable recognizer)))))

(defthm length-of-updater
  (equal (length (updater index element vector))
         (length vector))
  :hints
  (("Goal"
    :in-theory (enable recognizer))))


;;;; Accesses
(local
  (defthm accessor-oob-weak
    (implies (and (integerp index)
                  (<= (length vector) index))
             (equal (accessor index vector)
                    (initial-element)))))

(defthm accessor-of-creator
  (equal (accessor index (creator))
         (initial-element)))

(local
  (defthm consp-of-resizer-rec
    (equal (consp (resizer-rec length vector))
           (posp length))))

(local
  (defthm car-of-resizer-rec
    (implies (and (posp length)
                  (recognizer-rec vector))
             (equal (car (resizer-rec length vector))
                    (if (consp (double-rewrite vector))
                        (car (double-rewrite vector))
                        (initial-element))))))

(local
  (defun double-dec-maybe-cdr-ind (index length vector)
    (declare (xargs :guard (and (natp index)
                                (natp length))))
    (if (or (zp index)
            (zp length))
        (list index length vector)
        (double-dec-maybe-cdr-ind (1- index)
                                  (1- length)
                                  (if (consp vector)
                                      (cdr vector)
                                      vector)))))

(local
  (defthm accessor-rec-of-resizer-rec
    (implies (and (natp index)
                  (natp length)
                  (recognizer-rec vector))
             (equal (accessor-rec index (resizer-rec length vector))
                    (if (< index length)
                        (accessor-rec index vector)
                        (initial-element))))
    :hints
    (("Goal"
      :induct (double-dec-maybe-cdr-ind index length vector)))))

(local
  (defthm accessor-of-resizer-weak
    (implies (and (natp index)
                  (natp length))
             (equal (accessor index (resizer length vector))
                    (if (< index length)
                        (accessor index vector)
                        (initial-element))))))

(local
  (defthm consp-of-updater-rec
    (equal (consp (updater-rec index element vector))
           (consp (double-rewrite vector)))))

(local
  (defthm accessor-rec-of-updater-rec
    (implies (and (natp index1)
                  (natp index2)
                  (< index2 (length vector))
                  (element-recognizer element)
                  (recognizer-rec vector))
             (equal (accessor-rec index1 (updater-rec index2 element vector))
                    (if (equal index1 index2)
                        element
                        (accessor-rec index1 vector))))
    :hints
    (("Goal"
      :induct (double-dec-maybe-cdr-ind index1 index2 vector)))))

(local
  (defthm accessor-of-updater-weak
    (implies (and (natp index1)
                  (natp index2)
                  (< index2 (length vector))
                  (element-recognizer element))
             (equal (accessor index1 (updater index2 element vector))
                    (if (equal index1 index2)
                        element
                        (accessor index1 vector))))))

(local
  (defthm updater-oob-weak
    (implies (and (integerp index)
                  (<= (length vector) index)
                  (recognizer vector))
             (equal (updater index element vector)
                    vector))))


;;;; EQUIV-REC
(local
  (defun equiv-rec-induction (bound vector1 vector2)
    (declare (xargs :guard (natp bound)))
    (if (zp bound)
        (list bound vector1 vector2)
        (equiv-rec-induction (1- bound) vector1 vector2))))

(local
  (defthm equiv-rec-ind
    t
    :rule-classes
    ((:induction :pattern (equiv-rec bound vector1 vector2)
                 :scheme (equiv-rec-induction bound vector1 vector2)))))

(local
  (in-theory
    (disable (:i equiv-rec))))

(local
  (defthm equiv-rec-of-nfix-1
    (equal (equiv-rec (nfix bound) vector1 vector2)
           (equiv-rec bound vector1 vector2))))

(local
  (defthm equiv-rec-of-fixer-2
    (equal (equiv-rec bound (fixer vector1) vector2)
           (equiv-rec bound vector1 vector2))))

(local
  (defthm equiv-rec-of-fixer-3
    (equal (equiv-rec bound vector1 (fixer vector2))
           (equiv-rec bound vector1 vector2))))

(defthm equiv-rec-reflexive
  (equiv-rec bound x x))

(defthmd equiv-rec-symmetric
  (equal (equiv-rec bound x y)
         (equiv-rec bound y x))
  :rule-classes
  ((:rewrite :loop-stopper ((x y equiv-rec)))))

(defthm equiv-rec-transitive
  (implies (and (equiv-rec bound x y)
                (equiv-rec bound y z))
           (equiv-rec bound x z))
  :rule-classes ())

(local
  (encapsulate ()
    (local
      (defthm zero-len-rw
        (implies (recognizer vector)
                 (equal (equal 0 (len vector))
                        (equal (name) vector)))))

    (local
      (defun subgoal-8-ind (vector1 vector2)
        (declare (xargs :guard t))
        (if (or (atom vector1)
                (atom vector2))
            (list vector1 vector2)
            (subgoal-8-ind (cdr vector1) (cdr vector2)))))

    (local
      (defthm subgoal-8
        (implies (and (recognizer vector1)
                      (not (equal vector1 vector2))
                      (recognizer vector2)
                      (equal (len vector1)
                             (len (double-rewrite vector2))))
                 (not (equiv-rec (len vector1) vector1 vector2)))
        :hints
        (("Goal"
          :induct (subgoal-8-ind vector1 vector2)))))

    (defthmd vector-equality
      (implies (or (recognizer vector1)
                   (recognizer vector2))
               (equal (equal vector1 vector2)
                      (and (recognizer vector1)
                           (recognizer vector2)
                           (equal (length vector1)
                                  (length vector2))
                           (equiv-rec (length vector1) vector1 vector2))))
      :hints
      (("Goal"
        :do-not-induct t)))))

(local
  (in-theory
    (disable recognizer
             creator
             fixer
             length
             resizer
             accessor
             updater)))


;;;; EQUIV
(defequiv equiv
  :hints
  (("Goal"
    :in-theory (enable equiv-rec-symmetric)
    :use ((:instance equiv-rec-transitive
                     (bound (length x)))))))

(defthm equiv-def
  (equal (equiv vector1 vector2)
         (equal (fixer vector1) (fixer vector2)))
  :rule-classes :definition
  :hints
  (("Goal"
    :in-theory (enable vector-equality))))

(local
  (in-theory
    (disable equiv)))

(defthm equiv-when-equal-fixer
  (implies (equal (fixer vector1) (fixer vector2))
           (equiv vector1 vector2)))

(defthm equiv-when-recognizer
  (implies (and (recognizer vector1)
                (recognizer vector2))
           (equal (equiv vector1 vector2)
                  (equal vector1 vector2))))

(local
  (in-theory
    (disable equiv-def)))


;;;; EQUIV Congruences
(defcong equiv equal (fixer vector) 1
  :hints
  (("Goal"
    :in-theory (enable equiv-def))))

(defthm fixer-mod-equiv
  (equiv (fixer vector) vector))

(defcong equiv equal (length vector) 1
  :hints
  (("Goal"
    :in-theory (enable length))))

(defcong equiv equal (resizer length vector) 2
  :hints
  (("Goal"
    :in-theory (enable resizer))))

(defcong equiv equal (accessor index vector) 2
  :hints
  (("Goal"
    :in-theory (enable accessor))))

(defcong equiv equal (updater index element vector) 3
  :hints
  (("Goal"
    :in-theory (enable updater))))

(defcong equiv equal (equiv-rec bound vector1 vector2) 2)

(defcong equiv equal (equiv-rec bound vector1 vector2) 3)


;;;; Out of Bounds
(defthm accessor-oob
  (implies (<= (length vector) (nfix index))
           (equal (accessor index vector)
                  (initial-element)))
  :hints
  (("Goal"
    :in-theory (disable accessor-oob-weak)
    :use ((:instance accessor-oob-weak
                     (index (nfix index)))))))

(encapsulate ()
  (local
    (defthm updater-oob-lemma
      (implies (and (integerp index)
                    (<= (default-length) index))
               (equiv-rec bound
                          (updater index element (creator))
                          (creator)))
      :rule-classes ()))

  (local
    (in-theory
      (enable vector-equality)))

  (defthm updater-oob
    (implies (<= (length vector) (nfix index))
             (equal (updater index element vector)
                    (fixer vector)))
    :hints
    (("Goal"
      :in-theory (disable updater-oob-weak)
      :use ((:instance updater-oob-weak
                       (index (nfix index)))
            (:instance updater-oob-lemma
                       (bound (default-length))
                       (index (nfix index))))))))


;;;; Composition Theorems
(defthm accessor-of-resizer
  (equal (accessor index (resizer length vector))
         (if (< (nfix index) (nfix length))
             (accessor index vector)
             (initial-element)))
  :hints
  (("Goal"
    :in-theory (disable accessor-of-resizer-weak)
    :use ((:instance accessor-of-resizer-weak
                     (index (nfix index))
                     (length (nfix length)))))))

(defthm accessor-of-updater
  (equal (accessor index1 (updater index2 element vector))
         (cond
           ((<= (length vector) (nfix index1))
            (initial-element))
           ((nat-equiv index1 index2)
            (element-fixer element))
           (t
            (accessor index1 vector))))
  :hints
  (("Goal"
    :in-theory (disable accessor-of-updater-weak)
    :use ((:instance accessor-of-updater-weak
                     (index1 (nfix index1))
                     (index2 (nfix index2))
                     (element (element-fixer element)))))))

(local
  (defthm resizer-of-resizer-lemma-1
    (implies (<= (nfix length1) (nfix length2))
             (equiv-rec bound
                        (resizer length1 (resizer length2 vector))
                        (resizer length1 vector)))))

(local
  (defthm resizer-of-resizer-lemma-2
    (implies (<= (length vector) (nfix length2))
             (equiv-rec bound
                        (resizer length1 (resizer length2 vector))
                        (resizer length1 vector)))))

(defthm resizer-of-resizer
  (implies (or (<= (nfix length1) (nfix length2))
               (<= (length vector) (nfix length2)))
           (equal (resizer length1 (resizer length2 vector))
                  (resizer length1 vector)))
  :hints
  (("Goal"
    :in-theory (enable vector-equality))))

(local
  (defthm updater-of-updater-same-lemma
    (equiv-rec bound
               (updater index1 element1
                        (updater index1 element2 vector))
               (updater index1 element1 vector))))

(defthm updater-of-updater-same
  (implies (nat-equiv index1 index2)
           (equal (updater index1 element1 (updater index2 element2 vector))
                  (updater index1 element1 vector)))
  :hints
  (("Goal"
    :in-theory (enable vector-equality))))

(local
  (defthm updater-of-updater-diff-lemma
    (implies (not (nat-equiv index1 index2))
             (equiv-rec bound
                        (updater index1 element1
                                 (updater index2 element2 vector))
                        (updater index2 element2
                                 (updater index1 element1 vector))))))

(defthm updater-of-updater-diff
  (implies (not (nat-equiv index1 index2))
           (equal (updater index1 element1 (updater index2 element2 vector))
                  (updater index2 element2 (updater index1 element1 vector))))
  :rule-classes
  ((:rewrite :loop-stopper ((index1 index2 updater))))
  :hints
  (("Goal"
    :in-theory (enable vector-equality))))

(encapsulate ()
  (local
    (defthm updater-of-accessor-lemma
      (equiv-rec bound
                 (updater index (accessor index vector)
                          vector)
                 vector)))

  (defthm updater-of-accessor
    (equal (updater index (accessor index vector) vector)
           (fixer vector))
    :hints
    (("Goal"
      :in-theory (enable vector-equality)))))


;;;; Extensionality
(defun-sk same-elements (vector1 vector2)
  (declare (xargs :guard (and (recognizer vector1)
                              (recognizer vector2))
                  :type-prescription :none))
  (forall index
    (non-exec
      (equal (accessor index vector1)
             (accessor index vector2))))
  :rewrite :direct
  :skolem-name vector-index)

(defthm booleanp-of-same-elements
  (booleanp (same-elements vector1 vector2))
  :rule-classes :type-prescription)

(local
  (in-theory
    (disable same-elements
             same-elements-necc)))

(encapsulate ()
  (local
    (defthm same-elements-reflexive
      (same-elements x x)
      :hints
      (("Goal"
        :expand ((same-elements x x))))))

  (local
    (defthm same-elements-symmetric
      (implies (same-elements x y)
               (same-elements y x))
      :hints
      (("Goal"
        :in-theory (enable same-elements-necc)
        :expand ((same-elements y x))))))

  (local
    (defthm same-elements-transitive
      (implies (and (same-elements x y)
                    (same-elements y z))
               (same-elements x z))
      :rule-classes ()
      :hints
      (("Goal"
        :in-theory (enable same-elements-necc)
        :expand ((same-elements x z))))))

  (defequiv same-elements
    :hints
    (("Goal"
      :use same-elements-transitive))))

(defrefinement equiv same-elements
  :hints
  (("Goal"
    :expand ((same-elements x y)))))

(encapsulate ()
  (local
    (defthm %vector-extensionality-lemma-2
      (implies (and (recognizer vector1)
                    (recognizer vector2)
                    (equal (length vector1)
                           (length vector2))
                    (same-elements vector1 vector2))
               (equiv-rec bound vector1 vector2))
      :rule-classes ()
      :hints
      (("Subgoal *1/2"
        :use ((:instance same-elements-necc
                         (index (+ -1 bound))))))))

  (local
    (defthm %vector-extensionality-lemma-1
      (implies (and (recognizer vector1)
                    (recognizer vector2)
                    (equal (length vector1)
                           (length vector2))
                    (equiv-rec (length vector1)
                               vector1 vector2))
               (same-elements vector1 vector2))
      :rule-classes ()
      :hints
      (("Goal"
        :in-theory (disable equiv-def)
        :use equiv
        :expand ((same-elements vector1 vector2))))))

  (local
    (defthm %vector-extensionality-lemma-0
      (implies (and (recognizer vector1)
                    (recognizer vector2)
                    (equal (length vector1)
                           (length vector2)))
               (iff (equiv-rec (length vector1) vector1 vector2)
                    (same-elements vector1 vector2)))
      :rule-classes ()
      :hints
      (("Subgoal 2"
        :use ((:instance %vector-extensionality-lemma-2
                         (bound (length vector1)))))
       ("Subgoal 1"
        :use %vector-extensionality-lemma-1))))

  (defthmd vector-extensionality
    (implies (and (recognizer vector1)
                  (recognizer vector2))
             (equal (equal vector1 vector2)
                    (and (nat-equiv (length vector1) (length vector2))
                         (let ((index (vector-index vector1 vector2)))
                           (element-equiv (accessor index vector1)
                                          (accessor index vector2))))))
    :rule-classes
    ((:rewrite :corollary
               (implies (or (recognizer vector1)
                            (recognizer vector2))
                        (equal (equal vector1 vector2)
                               (and (recognizer vector1)
                                    (recognizer vector2)
                                    (equal (length (double-rewrite vector1))
                                           (length (double-rewrite vector2)))
                                    (let ((index (vector-index vector1 vector2)))
                                      (equal (accessor index vector1)
                                             (accessor index vector2))))))))
    :hints
    (("Goal"
      :do-not-induct t
      :in-theory (enable same-elements
                         vector-equality)
      :use %vector-extensionality-lemma-0))))


;;;; ELEMENT-COPY
(encapsulate (((element-copy * *) => *
               :formals (element1 element2)
               :guard (and (element-recognizer element1)
                           (element-recognizer element2))))
  (local
    (defun element-copy (element1 element2)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore element1))
      (element-fixer element2)))

  (local
    (defcong element-equiv equal (element-copy element1 element2) 1))

  (local
    (defcong element-equiv equal (element-copy element1 element2) 2))

  (defthm element-copy-rw
    (equal (element-copy element1 element2)
           (element-fixer element2))))

(defcong element-equiv equal (element-copy element1 element2) 1)

(defcong element-equiv equal (element-copy element1 element2) 2)


;;;; `COPY-REC'
(defun copy-rec (bound vector1 vector2)
  (declare (xargs :guard (and (natp bound)
                              (recognizer vector1)
                              (<= bound (length vector1))
                              (recognizer vector2)
                              (<= bound (length vector2)))
                  :type-prescription :none))
  (if (zp bound)
      (fixer vector1)
      (let* ((index (1- bound))
             (element1 (accessor index vector1))
             (element2 (accessor index vector2))
             (element1 (element-copy element1 element2))
             (vector1 (updater index element1 vector1))
             (vector2 (updater index element2 vector2)))
        (copy-rec index vector1 vector2))))

(local
  (defthm recognizer-of-copy-rec
    (recognizer (copy-rec bound vector1 vector2))
    :rule-classes
    ((:forward-chaining :trigger-terms ((copy-rec bound vector1 vector2))))))

(local
  (encapsulate ()
    (local
      (defthm length-of-copy-rec-lemma
        (equal (length (copy-rec bound vector1 vector2))
               (length (double-rewrite vector1)))))

    (local
      (defthm accessor-of-copy-rec-lemma
        (equal (accessor index (copy-rec bound vector1 vector2))
               (cond
                 ((<= (length (double-rewrite vector1)) (nfix index))
                  (initial-element))
                 ((< (nfix index) (nfix (double-rewrite bound)))
                  (accessor index (double-rewrite vector2)))
                 (t
                  (accessor index (double-rewrite vector1)))))))

    (local
      (in-theory
        (e/d (vector-extensionality)
             ((:i copy-rec)))))

    (local
      (defthm nat-equiv-implies-equal-copy-rec-1-lemma
        (implies (nat-equiv (double-rewrite bound)
                            (double-rewrite bound-equiv))
                 (equiv-rec b
                            (copy-rec bound vector1 vector2)
                            (copy-rec bound-equiv vector1 vector2)))))

    (defcong nat-equiv equal (copy-rec bound vector1 vector2) 1)

    (local
      (defthm equiv-implies-equal-copy-rec-2-lemma
        (implies (equiv (double-rewrite vector1)
                        (double-rewrite vector1-equiv))
                 (equiv-rec b
                            (copy-rec bound vector1 vector2)
                            (copy-rec bound vector1-equiv vector2)))))

    (defcong equiv equal (copy-rec bound vector1 vector2) 2)

    (local
      (defthm equiv-implies-equal-copy-rec-3-lemma
        (implies (equiv (double-rewrite vector2)
                        (double-rewrite vector2-equiv))
                 (equiv-rec b
                            (copy-rec bound vector1 vector2)
                            (copy-rec bound vector1 vector2-equiv)))))

    (defcong equiv equal (copy-rec bound vector1 vector2) 3)

    (defthm length-of-copy-rec
      (equal (length (copy-rec bound vector1 vector2))
             (length vector1)))

    (defthm accessor-of-copy-rec
      (equal (accessor index (copy-rec bound vector1 vector2))
             (cond
               ((<= (length vector1) (nfix index))
                (initial-element))
               ((< (nfix index) (nfix bound))
                (accessor index vector2))
               (t
                (accessor index vector1)))))))

(defcong nat-equiv equal (copy-rec bound vector1 vector2) 1)

(defcong equiv equal (copy-rec bound vector1 vector2) 2)

(defcong equiv equal (copy-rec bound vector1 vector2) 3)

(local
  (in-theory
    (disable copy-rec)))


;;;; `COPY'
(defun copy (vector1 vector2)
  (declare (xargs :guard (and (recognizer vector1)
                              (recognizer vector2))
                  :type-prescription :none))
  (let* ((length2 (length vector2))
         (vector1 (resizer length2 vector1)))
    (copy-rec length2 vector1 vector2)))

(defthm recognizer-of-copy
  (recognizer (copy vector1 vector2))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (copy vector1 vector2)) t))
   (:forward-chaining :trigger-terms ((copy vector1 vector2)))))

(defcong equiv equal (copy vector1 vector2) 1)

(defcong equiv equal (copy vector1 vector2) 2)

(encapsulate ()
  (local
    (defthm %copy-rw-lemma
      (equiv-rec b
                 (copy-rec (length vector2)
                           (resizer (length vector2) vector1)
                           vector2)
                 vector2)))

  (local
    (in-theory
      (enable vector-extensionality)))

  (defthm copy-rw
    (equal (copy vector1 vector2)
           (fixer vector2))))

(local
  (in-theory
    (disable copy)))


;;;; Element Export
(encapsulate (((element-export-p *) => *
               :formals (x)
               :guard t)
              ((element-export *) => *
               :formals (element)
               :guard (element-recognizer element))
              ((element-import * *) => *
               :formals (export element)
               :guard (and (element-export-p export)
                           (element-recognizer element))))
  (local
    (defun element-export-p (x)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (element-recognizer x)))

  (defthm booleanp-of-element-export-p
    (booleanp (element-export-p x))
    :rule-classes :type-prescription)

  (local
    (defun element-export (element)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (element-fixer element)))

  (defthm element-export-p-of-element-export
    (element-export-p (element-export element))
    :rule-classes
    ((:forward-chaining :trigger-terms ((element-export element)))))

  (defcong element-equiv equal (element-export element) 1)

  (local
    (defun element-import (export element)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore element))
      (element-fixer export)))

  (defthm element-recognizer-of-element-import
    (element-recognizer (element-import export element))
    :rule-classes
    ((:forward-chaining :trigger-terms ((element-import export element)))))

  (defcong element-equiv equal (element-import export element) 2)

  (defthm element-import-ignores-2
    (equal (element-import export element)
           (element-import export :ignore))
    :rule-classes
    ((:rewrite :corollary (implies (syntaxp (not (equal element '':ignore)))
                                   (equal (element-import export element)
                                          (element-import export :ignore))))))

  (defthm element-export-of-element-import
    (implies (element-export-p export)
             (equal (element-export (element-import export element))
                    export)))

  (defthm element-import-of-element-export
    (equal (element-import (element-export element1) element2)
           (element-fixer element1))))


;;;; `EXPORTP-REC'
(defun exportp-rec (x)
  (declare (xargs :guard t
                  :type-prescription :none))
  (if (atom x)
      (null x)
      (and (element-export-p (car x))
           (exportp-rec (cdr x)))))

(defthm exportp-rec-tp
  (booleanp (exportp-rec x))
  :rule-classes :type-prescription)

(defthm exportp-rec-cr
  (implies (exportp-rec x)
           (true-listp x))
  :rule-classes :compound-recognizer)

(defthm element-export-p-of-nth
  (implies (and (natp n)
                (< n (len x))
                (exportp-rec x))
           (element-export-p (nth n x))))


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
(defun export-acc (bound acc vector)
  (declare (xargs :guard (and (natp bound)
                              (true-listp acc)
                              (exportp-rec acc)
                              (recognizer vector)
                              (<= bound (length vector)))
                  :type-prescription :none))
  (if (zp bound)
      (true-list-fix acc)
      (let* ((index (1- bound))
             (element (accessor index vector))
             (element-export (element-export element)))
        (export-acc index
                    (cons element-export acc)
                    vector))))

(defthm export-acc-tp
  (true-listp (export-acc bound acc vector))
  :rule-classes
  ((:rewrite :corollary (equal (true-listp (export-acc bound acc vector)) t))
   (:type-prescription :typed-term (export-acc bound acc vector)
                       :corollary (implies (true-listp acc)
                                           (true-listp (export-acc bound acc vector))))))

(defthm exportp-rec-of-export-acc
  (implies (true-listp acc)
           (equal (exportp-rec (export-acc bound acc vector))
                  (exportp-rec acc))))

(defcong nat-equiv equal (export-acc bound acc vector) 1
  :hints
  (("Goal"
    :induct (double-dec-ind bound bound-equiv)
    :in-theory (disable acl2::nat-equiv-implies-equal-zp-1))))

(defcong list-equiv equal (export-acc bound acc vector) 2)

(defcong equiv equal (export-acc bound acc vector) 3)

(defthm len-of-export-acc
  (equal (len (export-acc bound acc vector))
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
               (equal (nth n (export-acc bound acc vector))
                      (cond
                        ((< n bound)
                         (element-export (accessor (double-rewrite n) vector)))
                        ((< n (+ bound (len acc)))
                         (nth (- n bound) acc))
                        (t
                         nil))))))

  (defthm nth-of-export-acc
    (equal (nth n (export-acc bound acc vector))
           (let ((n (nfix n))
                 (bound (nfix bound)))
             (cond
               ((< n bound)
                (element-export (accessor n vector)))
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
(defun export (vector)
  (declare (xargs :guard (recognizer vector)
                  :type-prescription :none))
  (cons (name)
        (export-acc (length vector) () vector)))

(defthm export-tp
  (and (consp (export vector))
       (true-listp (export vector)))
  :rule-classes :type-prescription)

(defthm exportp-of-export
  (exportp (export vector))
  :rule-classes
  ((:rewrite :corollary (equal (exportp (export vector)) t))
   (:forward-chaining :trigger-terms ((export vector)))))

(defcong equiv equal (export vector) 1)


;;;; `IMPORT-REC'
(defun import-rec (list index vector)
  (declare (xargs :guard (and (exportp-rec list)
                              (natp index)
                              (recognizer vector)
                              (<= (+ (len list) index) (length vector)))
                  :type-prescription :none))
  (if (atom list)
      (fixer vector)
      (let* ((index (nfix index))
             (element (accessor index vector))
             (element (element-import (car list) element))
             (vector (updater index element vector)))
        (import-rec (cdr list) (1+ index) vector))))

(defthm recognizer-of-import-rec
  (recognizer (import-rec list index vector))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (import-rec list index vector)) t))
   (:forward-chaining :trigger-terms ((import-rec list index vector)))))

(defcong nat-equiv equal (import-rec list index vector) 2)

(defcong equiv equal (import-rec list index vector) 3)

(defthm length-of-import-rec
  (equal (length (import-rec list index vector))
         (length vector)))

(encapsulate ()
  (local
    (defthm import-rec-of-updater
      (implies (and (natp index1)
                    (natp index2))
               (equal (import-rec list index1 (updater index2 element vector))
                      (if (or (atom list)
                              (< index2 index1)
                              (<= (+ (len (double-rewrite list)) index1) index2))
                          (updater index2 element (import-rec list index1 vector))
                          (import-rec list index1 vector))))))

  (local
    (defthm accessor-of-import-rec-lemma
      (implies (and (natp index1)
                    (natp index2))
               (equal (accessor index1 (import-rec list index2 vector))
                      (cond
                        ((or (< index1 index2)
                             (<= (length vector) index1))
                         (accessor index1 vector))
                        ((< index1 (+ (len (double-rewrite list)) index2))
                         (element-import (nth (- index1 index2) (double-rewrite list))
                                         :ignore))
                        (t
                         (accessor index1 vector)))))))

  (defthm accessor-of-import-rec
    (equal (accessor index1 (import-rec list index2 vector))
           (let ((index1 (nfix index1))
                 (index2 (nfix index2)))
             (cond
               ((or (< index1 index2)
                    (<= (length vector) index1))
                (accessor index1 vector))
               ((< index1 (+ (len list) index2))
                (element-import (nth (- index1 index2) list)
                                :ignore))
               (t
                (accessor index1 vector)))))
    :hints
    (("Goal"
      :use ((:instance accessor-of-import-rec-lemma
                       (index1 (nfix index1))
                       (index2 (nfix index2))))))))


;;;; `IMPORT'
(defun import (export vector)
  (declare (xargs :guard (and (exportp export)
                              (recognizer vector))
                  :type-prescription :none))
  (if (exportp export)
      (let* ((list (cdr export))
             (vector (resizer (len list) vector)))
        (import-rec list 0 vector))
      (creator)))

(defthm recognizer-of-import
  (recognizer (import export vector))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (import export vector)) t))
   (:forward-chaining :trigger-terms ((import export vector)))))

(defcong equiv equal (import export vector) 2)

(encapsulate ()
  (local
    (defthm import-ignores-2-lemma
      (implies (exportp-rec list)
               (equiv-rec b
                          (import-rec list
                                      0 (resizer (len list) vector))
                          (import-rec list
                                      0
                                      (resizer (len list) :ignore))))
      :hints
      (("Goal"
        :induct (equiv-rec-induction b vector :ignore)))))

  (local
    (in-theory
      (enable vector-extensionality)))

  (defthm import-ignores-2
    (equal (import export vector)
           (import export :ignore))
    :rule-classes
    ((:rewrite :corollary (implies (syntaxp (not (equal vector '':ignore)))
                                   (equal (import export vector)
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
             (equal (export (import export vector))
                    export))
    :hints
    ((acl2::equal-by-nths-hint))))

(encapsulate ()
  (local
    (defthm import-of-export-lemma
      (equiv-rec b
                 (import-rec (export-acc (length vector1)
                                         () vector1)
                             0 (resizer (length vector1) :ignore))
                 vector1)))

  (local
    (in-theory
      (enable vector-extensionality)))

  (defthm import-of-export
    (equal (import (export vector1) vector2)
           (fixer vector1))))


;;;; Constraints
(defconst *exports* '(name
                      default-length
                      initial-element
                      element-recognizer
                      element-fixer
                      element-equiv
                      element-copy
                      element-export-p
                      element-export
                      element-import

                      recognizer-rec
                      recognizer
                      creator-rec
                      creator
                      fixer
                      length
                      resizer-rec
                      resizer
                      accessor-rec
                      accessor
                      updater-rec
                      updater
                      equiv-rec
                      equiv
                      same-elements
                      vector-index
                      copy-rec
                      copy
                      exportp-rec
                      exportp
                      export-acc
                      export
                      import-rec
                      import))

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
           same-elements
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
