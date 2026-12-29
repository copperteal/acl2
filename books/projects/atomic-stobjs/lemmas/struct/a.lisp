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


(in-package "LEM/STRUCT$A")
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
               :guard (and (natp i)
                           (< i (n))))
              ((field-recognizer * *) => *
               :formals (i x)
               :guard (and (natp i)
                           (< i (n))))
              ((field-fixer * *) => *
               :formals (i field)
               :guard (and (natp i)
                           (< i (n))
                           (field-recognizer i field)))
              ((field-equiv * * *) => *
               :formals (i field1 field2)
               :guard (and (natp i)
                           (< i (n))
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

  (local
    (defun field-recognizer (i x)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore i x))
      t))

  (defthm field-recognizer-of-initial-value
    (implies (and (natp i)
                  (< i (n)))
             (field-recognizer i (initial-value i))))

  (local
    (defun field-fixer (i field)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore i))
      field))

  (defthm field-recognizer-of-field-fixer
    (implies (and (natp i)
                  (< i (n)))
             (field-recognizer i (field-fixer i field))))

  (defthm field-fixer-when-field-recognizer
    (implies (and (natp i)
                  (< i (n))
                  (field-recognizer i field))
             (equal (field-fixer i field)
                    field)))

  (local
    (defun field-equiv (i field1 field2)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (equal (field-fixer i field1)
             (field-fixer i field2))))

  (defthm field-equiv-rw
    (implies (and (natp i)
                  (< i (n)))
             (equal (field-equiv i field1 field2)
                    (equal (field-fixer i field1)
                           (field-fixer i field2))))))

(defthm booleanp-of-field-equiv
  (implies (and (natp i)
                (< i (n)))
           (booleanp (field-equiv i x y)))
  :rule-classes :type-prescription)

(defthm field-equiv-reflexive
  (implies (and (natp i)
                (< i (n)))
           (field-equiv i x x)))

(defthmd field-equiv-symmetric
  (implies (and (natp i)
                (< i (n))
                (field-equiv i x y))
           (field-equiv i y x))
  :rule-classes
  ((:rewrite :loop-stopper ((x y field-equiv)))))

(defthm field-equiv-transitive
  (implies (and (natp i)
                (< i (n))
                (field-equiv i x y)
                (field-equiv i y z))
           (field-equiv i x z))
  :rule-classes ())

(defthm field-equiv-when-equal-field-fixer
  (implies (and (natp i)
                (< i (n))
                (equal (field-fixer i field1)
                       (field-fixer i field2)))
           (field-equiv i field1 field2)))

(defthm field-equiv-when-field-recognizer
  (implies (and (natp i)
                (< i (n))
                (field-recognizer i field1)
                (field-recognizer i field2))
           (equal (field-equiv i field1 field2)
                  (equal field1 field2))))

(defthm field-equiv-implies-equal-field-fixer-2
  (implies (and (natp i)
                (< i (n))
                (field-equiv i field field-equiv))
           (equal (field-fixer i field)
                  (field-fixer i field-equiv)))
  :rule-classes ())

(defthm field-fixer-mod-field-equiv
  (implies (and (natp i)
                (< i (n)))
           (field-equiv i (field-fixer i field) field)))

(local
  (in-theory
    (disable field-equiv-rw)))


;;;; Definitions
(defun recognizer-rec (i n x)
  (declare (xargs :guard (and (natp i)
                              (natp n)
                              (equal (+ i n) (n)))
                  :type-prescription :none
                  :measure (acl2-count n)))
  (if (or (zp n)
          (not (natp i))
          (not (equal (+ i n) (n))))
      t
      (and (field-recognizer i (nth-wog i x))
           (recognizer-rec (1+ i) (1- n) x))))

(defun recognizer (x)
  (declare (xargs :guard t
                  :type-prescription :none))
  (and (equal (rest-n (n) x) (name))
       (recognizer-rec 0 (n) x)))

(defun creator-rec (i n)
  (declare (xargs :guard (and (natp i)
                              (natp n)
                              (equal (+ i n) (n)))
                  :type-prescription :none
                  :measure (acl2-count n)))
  (if (or (zp n)
          (not (natp i))
          (not (equal (+ i n) (n))))
      (name)
      (cons (initial-value i)
            (creator-rec (1+ i) (1- n)))))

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

(defun fixer (struct)
  (declare (xargs :guard (recognizer struct)
                  :type-prescription :none))
  (if (recognizer struct)
      struct
      (creator)))

(defun accessor (i struct)
  (declare (xargs :guard (and (natp i)
                              (< i (n))
                              (recognizer struct))
                  :verify-guards nil
                  :type-prescription :none))
  (let ((struct (fixer struct)))
    (if (and (natp i)
             (< i (n)))
        (field-fixer i (nth-wog i struct))
        (nth-wog i struct))))

(defun updater (i field struct)
  (declare (xargs :guard (and (natp i)
                              (< i (n))
                              (field-recognizer i field)
                              (recognizer struct))
                  :verify-guards nil
                  :type-prescription :none))
  (let ((field (field-fixer i field))
        (struct (fixer struct)))
    (if (and (natp i)
             (< i (n)))
        (fixer (update-nth-wog i field struct))
        (update-nth-wog i field struct))))

(defun view-wrapper-rec (i n fields)
  (declare (xargs :guard (and (natp i)
                              (natp n)
                              (equal (+ i n) (n))
                              (recognizer-rec i n fields))
                  :type-prescription :none
                  :measure (acl2-count n)))
  (if (or (zp n)
          (not (natp i))
          (not (equal (+ i n) (n))))
      (name)
      (cons (field-fixer i (nth-wog i fields))
            (view-wrapper-rec (1+ i) (1- n) fields))))

(defun view-wrapper (fields)
  (declare (xargs :guard (and (true-listp fields)
                              (equal (len fields) (n))
                              (recognizer-rec 0 (n) fields))
                  :type-prescription :none))
  (view-wrapper-rec 0 (n) fields))

(defun equiv-rec (i n struct1 struct2)
  (declare (xargs :guard (and (natp i)
                              (natp n)
                              (equal (+ i n) (n))
                              (recognizer struct1)
                              (recognizer struct2))
                  :verify-guards nil
                  :type-prescription :none
                  :measure (acl2-count n)))
  (if (or (zp n)
          (not (natp i))
          (not (equal (+ i n) (n))))
      t
      (and (equal (accessor i struct1)
                  (accessor i struct2))
           (equiv-rec (1+ i) (1- n) struct1 struct2))))

(defun equiv (struct1 struct2)
  (declare (xargs :guard (and (recognizer struct1)
                              (recognizer struct2))
                  :verify-guards nil
                  :type-prescription :none))
  (equiv-rec 0 (n) struct1 struct2))


;;;; Return Types
(local
  (defthm booleanp-of-recognizer-rec
    (booleanp (recognizer-rec i n x))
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
  (defun dec-inc-dec-ind (i j n)
    (declare (xargs :guard (and (natp i)
                                (natp j)
                                (natp n))))
    (if (or (zp i)
            (zp n))
        (list i j n)
        (dec-inc-dec-ind (1- i) (1+ j) (1- n)))))

(local
  (defthm nthcdr-of-creator-rec
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (equal (+ j n) (n)))
             (equal (nthcdr i (creator-rec j n))
                    (cond
                      ((< i n)
                       (creator-rec (+ i j) (- n i)))
                      ((equal i n)
                       (name)))))
    :hints
    (("Goal"
      :induct (dec-inc-dec-ind i j n)))))

(local
  (defthm car-of-creator-rec
    (implies (and (natp i)
                  (natp n)
                  (equal (+ i n) (n)))
             (equal (car (creator-rec i n))
                    (and (< 0 n)
                         (initial-value i))))))

(local
  (defthm nth-of-creator-rec
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (equal (+ j n) (n)))
             (equal (nth i (creator-rec j n))
                    (and (< i n)
                         (initial-value (+ i j)))))
    :hints
    (("Goal"
      :induct (dec-inc-dec-ind i j n)))))

(local
  (defthm recognizer-rec-of-creator-rec
    (implies (and (natp i)
                  (natp n)
                  (equal (+ i n) (n)))
             (recognizer-rec i n (creator-rec 0 (n))))))

(defthm recognizer-of-creator
  (recognizer (creator))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (creator)) t))
   (:forward-chaining :trigger-terms ((creator)))))

(defthm recognizer-of-fixer
  (recognizer (fixer struct))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (fixer struct)) t))
   (:forward-chaining :trigger-terms ((fixer struct)))))

(local
  (defthm field-recognizer-of-nth-lemma
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (<= j i)
                  (< i (n))
                  (equal (+ j n) (n))
                  (recognizer-rec j n struct))
             (field-recognizer i (nth i struct)))
    :rule-classes ()
    :hints
    (("Goal"
      :induct (recognizer-rec j n struct)))))

(local
  (defthm field-recognizer-of-nth
    (implies (and (natp i)
                  (< i (n))
                  (recognizer struct))
             (field-recognizer i (nth i struct)))
    :hints
    (("Goal"
      :use ((:instance field-recognizer-of-nth-lemma
                       (j 0)
                       (n (n))))))))

(verify-guards accessor)

(defthm field-recognizer-of-accessor
  (implies (and (natp i)
                (< i (n)))
           (field-recognizer i (accessor i struct)))
  :rule-classes
  (:rewrite
   (:forward-chaining :trigger-terms ((accessor i struct)))))

(local
  (defthm recognizer-rec-of-update-nth
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (equal (+ j n) (n))
                  (field-recognizer i field)
                  (recognizer-rec j n struct))
             (recognizer-rec j n (update-nth i field struct)))
    :hints
    (("Goal"
      :induct (recognizer-rec j n struct)))))

(verify-guards updater)

(defthm recognizer-of-updater
  (implies (and (natp i)
                (< i (n)))
           (recognizer (updater i field struct)))
  :rule-classes
  ((:rewrite :corollary (implies (and (natp i)
                                      (< i (n)))
                                 (equal (recognizer (updater i field struct)) t)))
   (:forward-chaining :trigger-terms ((updater i field struct)))))

(local
  (defthm nthcdr-of-view-wrapper-rec
    (implies (and (natp i)
                  (natp n)
                  (equal (+ i n) (n)))
             (equal (nthcdr n (view-wrapper-rec i n fields))
                    (name)))))

(local
  (defthm car-of-view-wrapper-rec
    (implies (and (natp i)
                  (natp n)
                  (equal (+ i n) (n)))
             (equal (car (view-wrapper-rec i n fields))
                    (and (< 0 n)
                         (field-fixer i (nth i fields)))))
    :hints
    (("Goal"
      :expand ((view-wrapper-rec i 1 fields))))))

(local
  (defthm nth-of-view-wrapper-rec
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (< i n)
                  (equal (+ j n) (n)))
             (equal (nth i (view-wrapper-rec j n fields))
                    (field-fixer (+ i j) (nth (+ i j) fields))))
    :hints
    (("Goal"
      :induct (dec-inc-dec-ind i j n)))))

(local
  (defthm recognizer-rec-of-view-wrapper-rec
    (implies (and (natp i)
                  (natp n)
                  (equal (+ i n) (n)))
             (recognizer-rec i n (view-wrapper-rec 0 (n) struct)))
    :hints
    (("Goal"
      :induct (creator-rec i n)))))

(local
  (defthm recognizer-of-view-wrapper-rec
    (recognizer (view-wrapper-rec 0 (n) struct))))

(defthm recognizer-of-view-wrapper
  (recognizer (view-wrapper fields))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (view-wrapper fields)) t))
   (:forward-chaining :trigger-terms ((view-wrapper fields)))))

(verify-guards equiv-rec)

(defthm booleanp-of-equiv-rec
  (booleanp (equiv-rec i n struct1 struct2))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (equiv-rec i n struct1 struct2)) t))
   (:type-prescription :typed-term (equiv-rec i n struct1 struct2)))
  :hints
  (("Goal"
    :in-theory (disable accessor))))

(verify-guards equiv)

(defthm booleanp-of-equiv
  (booleanp (equiv struct1 struct2))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (equiv struct1 struct2)) t))
   (:type-prescription :typed-term (equiv struct1 struct2))))


;;;; Bad Arguments
(local
  (defthm fixer-bad-arg-1
    (implies (not (recognizer struct))
             (equal (fixer struct)
                    (creator)))))

(local
  (defthm accessor-bad-arg-2
    (implies (and (natp i)
                  (< i (n))
                  (not (recognizer struct)))
             (equal (accessor i struct)
                    (initial-value i)))))

(local
  (defthm updater-bad-arg-2
    (implies (and (natp i)
                  (< i (n)))
             (equal (updater i (field-fixer i field) struct)
                    (updater i field struct)))))

(local
  (defthm updater-bad-arg-3
    (implies (and (natp i)
                  (< i (n))
                  (not (recognizer struct)))
             (equal (updater i field struct)
                    (updater i field (creator))))))

(local
  (defthm equiv-rec-bad-arg-3
    (implies (and (natp i)
                  (natp n)
                  (equal (+ i n) (n))
                  (not (recognizer struct1)))
             (equal (equiv-rec i n struct1 struct2)
                    (equiv-rec i n (creator) struct2)))
    :hints
    (("Goal"
      :in-theory (disable creator
                          recognizer)))))

(local
  (defthm equiv-rec-bad-arg-4
    (implies (and (natp i)
                  (natp n)
                  (equal (+ i n) (n))
                  (not (recognizer struct2)))
             (equal (equiv-rec i n struct1 struct2)
                    (equiv-rec i n struct1 (creator))))
    :hints
    (("Goal"
      :in-theory (disable creator
                          recognizer)))))

(local
  (defthm equiv-bad-arg-1
    (implies (not (recognizer struct1))
             (equal (equiv struct1 struct2)
                    (equiv (creator) struct2)))))

(local
  (defthm equiv-bad-arg-2
    (implies (not (recognizer struct2))
             (equal (equiv struct1 struct2)
                    (equiv struct1 (creator))))))


;;;; FIELD-EQUIV Congruences
(defthm field-equiv-implies-equal-updater-2
  (implies (and (natp i)
                (< i (n))
                (field-equiv i field field-equiv))
           (equal (updater i field struct)
                  (updater i field-equiv struct)))
  :rule-classes ()
  :hints
  (("Goal"
    :use field-equiv-implies-equal-field-fixer-2)))


;;;; FIXER
(defthm fixer-when-recognizer
  (implies (recognizer struct)
           (equal (fixer struct) struct)))

(defthm fixer-when-not-recognizer
  (implies (not (recognizer struct))
           (equal (fixer struct) (creator))))


;;;; Accesses
(defthm accessor-of-creator
  (implies (and (natp i)
                (< i (n)))
           (equal (accessor i (creator))
                  (initial-value i))))

(local
  (defthm accessor-of-updater
    (implies (and (natp i)
                  (< i (n))
                  (natp j)
                  (< j (n)))
             (equal (accessor i (updater j field struct))
                    (if (equal i j)
                        (field-fixer i field)
                        (accessor i struct))))))

(defthm accessor-of-view-wrapper
  (implies (and (natp i)
                (< i (n)))
           (equal (accessor i (view-wrapper fields))
                  (field-fixer i (nth i fields))))
  :hints
  (("Goal"
    :do-not-induct t)))


;;;; EQUIV-REC
(local
  (defthm equiv-rec-of-fixer-3
    (implies (and (natp i)
                  (natp n)
                  (equal (+ i n) (n)))
             (equal (equiv-rec i n (fixer struct1) struct2)
                    (equiv-rec i n struct1 struct2)))))

(local
  (defthm equiv-rec-of-fixer-4
    (implies (and (natp i)
                  (natp n)
                  (equal (+ i n) (n)))
             (equal (equiv-rec i n struct1 (fixer struct2))
                    (equiv-rec i n struct1 struct2)))))

(defthm equiv-rec-reflexive
  (implies (and (natp i)
                (natp n)
                (equal (+ i n) (n)))
           (equiv-rec i n x x)))

(defthmd equiv-rec-symmetric
  (implies (and (natp i)
                (natp n)
                (equal (+ i n) (n)))
           (equal (equiv-rec i n x y)
                  (equiv-rec i n y x)))
  :rule-classes
  ((:rewrite :loop-stopper ((x y equiv-rec))))
  :hints
  (("Goal"
    :in-theory (disable accessor))))

(defthm equiv-rec-transitive
  (implies (and (natp i)
                (natp n)
                (equal (+ i n) (n))
                (equiv-rec i n x y)
                (equiv-rec i n y z))
           (equiv-rec i n x z))
  :rule-classes ()
  :hints
  (("Goal"
    :in-theory (disable accessor))))

(encapsulate ()
  (local
    (defun equiv-rec/shim (i n struct1 struct2)
      (declare (xargs :guard t
                      :verify-guards nil
                      :measure (acl2-count n)
                      :type-prescription :none))
      (if (or (zp n)
              (not (natp i)))
          t
          (and (equal (nth-wog i struct1)
                      (nth-wog i struct2))
               (equiv-rec/shim (1+ i) (1- n) struct1 struct2)))))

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
    (defthm struct-when-atom
      (implies (and (equal (nthcdr n struct1) (name))
                    (natp n)
                    (atom struct1))
               (and (equal struct1 (name))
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
      (equal (equiv-rec/shim i n (true-list-fix struct1) struct2)
             (equiv-rec/shim i n struct1 struct2))))

  (local
    (defthm equiv-rec/shim-of-true-list-fix-4
      (equal (equiv-rec/shim i n struct1 (true-list-fix struct2))
             (equiv-rec/shim i n struct1 struct2))))

  (local
    (defthm recognizer-rec-of-true-list-fix
      (equal (recognizer-rec i n (true-list-fix struct))
             (recognizer-rec i n struct))))

  (local
    (defthm nth-equal-when-equiv-rec/shim
      (implies (and (natp i)
                    (natp j)
                    (natp n)
                    (<= j i)
                    (< i (+ j n))
                    (equiv-rec/shim j n struct1 struct2))
               (equal (nth i struct1)
                      (nth i struct2)))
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
      (implies (and (consp struct1)
                    (consp struct2)
                    (equal (true-list-fix struct1)
                           (true-list-fix struct2)))
               (equal (equal struct1 struct2)
                      (equal (cdr (last struct1))
                             (cdr (last struct2)))))
      :rule-classes ()
      :hints
      (("Goal"
        :induct (cdr-cdr-ind struct1 struct2)))))

  (local
    (include-book "std/lists/nth" :dir :system))

  (local
    (defthm subgoal-8-lemma-2
      (implies (and (equal (len struct1) (n))
                    (true-listp struct1)
                    (recognizer-rec 0 (n) struct1)
                    (equal (len struct2) (n))
                    (true-listp struct2)
                    (recognizer-rec 0 (n) struct2)
                    (equiv-rec/shim 0 (n) struct1 struct2))
               (equal struct1 struct2))
      :rule-classes ()
      :hints
      ((acl2::equal-by-nths-hint)
       ("Subgoal 1"
        :do-not-induct t
        :use ((:instance nth-equal-when-equiv-rec/shim
                         (i acl2::n)
                         (j 0)
                         (n (n))))))))

  (local
    (defthm subgoal-8-lemma-1
      (implies (and (equal (nthcdr (n) struct1) (name))
                    (recognizer-rec 0 (n) struct1)
                    (not (equal struct1 struct2))
                    (equal (nthcdr (n) struct2) (name))
                    (recognizer-rec 0 (n) struct2))
               (not (equiv-rec/shim 0 (n) struct1 struct2)))
      :hints
      (("Goal"
        :use ((:instance subgoal-8-lemma-2
                         (struct1 (true-list-fix struct1))
                         (struct2 (true-list-fix struct2)))
              subgoal-8-lemma-3)))))

  (local
    (defthm equiv-rec/shim-rw
      (implies (and (natp i)
                    (natp n)
                    (equal (+ i n) (n))
                    (recognizer struct1)
                    (recognizer struct2))
               (equal (equiv-rec i n struct1 struct2)
                      (equiv-rec/shim i n struct1 struct2)))))

  (local
    (defthm subgoal-8
      (implies (and (equal (nthcdr (n) struct1) (name))
                    (recognizer-rec 0 (n) struct1)
                    (not (equal struct1 struct2))
                    (equal (nthcdr (n) struct2) (name))
                    (recognizer-rec 0 (n) struct2))
               (not (equiv-rec 0 (n) struct1 struct2)))))

  (local
    (in-theory
      (disable equiv-rec/shim-rw)))

  (defthmd struct-equality
    (implies (or (recognizer struct1)
                 (recognizer struct2))
             (equal (equal struct1 struct2)
                    (and (recognizer struct1)
                         (recognizer struct2)
                         (equiv-rec 0 (n) struct1 struct2))))
    :hints
    (("Goal"
      :do-not-induct t))))

(local
  (in-theory
    (disable recognizer
             creator
             fixer
             accessor
             updater
             view-wrapper)))


;;;; EQUIV
(defequiv equiv
  :hints
  (("Goal"
    :in-theory (enable equiv-rec-symmetric)
    :use ((:instance equiv-rec-transitive
                     (i 0)
                     (n (n)))))))

(defthm equiv-def
  (equal (equiv struct1 struct2)
         (equal (fixer struct1) (fixer struct2)))
  :rule-classes :definition
  :hints
  (("Goal"
    :in-theory (enable struct-equality))))

(local
  (in-theory
    (disable equiv)))

(defthm equiv-when-equal-fixer
  (implies (equal (fixer struct1) (fixer struct2))
           (equiv struct1 struct2)))

(defthm equiv-when-recognizer
  (implies (and (recognizer struct1)
                (recognizer struct2))
           (equal (equiv struct1 struct2)
                  (equal struct1 struct2))))

(local
  (in-theory
    (disable equiv-def)))


;;;; EQUIV Congruences
(defcong equiv equal (fixer struct) 1
  :hints
  (("Goal"
    :in-theory (enable equiv-def))))

(defthm fixer-mod-equiv
  (equiv (fixer struct) struct))

(defcong equiv equal (accessor i struct) 2
  :hints
  (("Goal"
    :in-theory (enable accessor))))

(defcong equiv equal (updater i field struct) 3
  :hints
  (("Goal"
    :in-theory (enable updater))))

(defcong equiv equal (equiv-rec i n struct1 struct2) 3)

(defcong equiv equal (equiv-rec i n struct1 struct2) 4)


;;;; View-Wrapper Rewrite Theorems
(local
  (defthm view-wrapper-elim-lemma
    (implies (and (natp i)
                  (natp n)
                  (equal (+ i n) (n))
                  (recognizer fields))
             (equiv-rec i n
                        (view-wrapper fields)
                        fields))
    :hints
    (("Goal"
      :in-theory (e/d (accessor
                       view-wrapper
                       fixer
                       recognizer)
                      (equiv-when-equal-fixer
                       equiv-when-recognizer))
      :use ((:instance equiv-when-equal-fixer
                       (struct1 (view-wrapper fields))
                       (struct2 fields)))))))

(defthm view-wrapper-elim
  (implies (recognizer fields)
           (equal (view-wrapper fields)
                  fields))
  :hints
  (("Goal"
    :in-theory (enable struct-equality))))

(local
  (defthm cdr-of-view-wrapper-rec
    (implies (and (natp i)
                  (natp n)
                  (equal (+ i n) (n)))
             (equal (cdr (view-wrapper-rec i n fields))
                    (and (< 0 n)
                         (view-wrapper-rec (1+ i) (1- n) fields))))))

(local
  (defthm updater-of-view-wrapper-lemma-1
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (< i j)
                  (equal (+ j n) (n)))
             (equal (view-wrapper-rec j n (update-nth i field fields))
                    (view-wrapper-rec j n fields)))
    :hints
    (("Goal"
      :induct (view-wrapper-rec j n fields)))))

(local
  (defthm updater-of-view-wrapper-lemma-2
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (< i n)
                  (equal (+ j n) (n))
                  (field-recognizer (+ i j) field))
             (equal (update-nth i field (view-wrapper-rec j n fields))
                    (view-wrapper-rec j n (update-nth (+ i j) field fields))))
    :rule-classes ()
    :hints
    (("Goal"
      :induct (dec-inc-dec-ind i j n)))))

(defthm updater-of-view-wrapper
  (implies (and (natp i)
                (< i (n)))
           (equal (updater i field (view-wrapper fields))
                  (view-wrapper (update-nth i
                                            (field-fixer i field)
                                            fields))))
  :hints
  (("Goal"
    :in-theory (e/d (updater
                     view-wrapper)
                    (update-nth))
    :use ((:instance updater-of-view-wrapper-lemma-2
                     (field (field-fixer i field))
                     (j 0)
                     (n (n)))))))


;;;; Extensionality
(defun-sk same-fields (struct1 struct2)
  (declare (xargs :guard (and (recognizer struct1)
                              (recognizer struct2))
                  :type-prescription :none))
  (forall i
    (if (and (natp i)
             (< i (n)))
        (non-exec
          (equal (accessor i struct1)
                 (accessor i struct2)))
        t))
  :rewrite :direct
  :skolem-name struct-field)

(defthm booleanp-of-same-fields
  (booleanp (same-fields struct1 struct2))
  :rule-classes :type-prescription)

(local
  (in-theory
    (disable same-fields
             same-fields-necc)))

(encapsulate ()
  (local
    (defthm same-fields-reflexive
      (same-fields x x)
      :hints
      (("Goal"
        :expand ((same-fields x x))))))

  (local
    (defthm same-fields-symmetric
      (implies (same-fields x y)
               (same-fields y x))
      :hints
      (("Goal"
        :use ((:instance same-fields-necc
                         (i (struct-field y x))
                         (struct1 x)
                         (struct2 y)))
        :expand ((same-fields y x))))))

  (local
    (defthm same-fields-transitive
      (implies (and (same-fields x y)
                    (same-fields y z))
               (same-fields x z))
      :rule-classes ()
      :hints
      (("Goal"
        :use ((:instance same-fields-necc
                         (i (struct-field x z))
                         (struct1 x)
                         (struct2 y))
              (:instance same-fields-necc
                         (i (struct-field x z))
                         (struct1 y)
                         (struct2 z)))
        :expand ((same-fields x z))))))

  (defequiv same-fields
    :hints
    (("Goal"
      :use same-fields-transitive))))

(defrefinement equiv same-fields
  :hints
  (("Goal"
    :expand ((same-fields x y)))))

(encapsulate ()
  (local
    (defthm %struct-extensionality-lemma-2
      (implies (and (recognizer struct1)
                    (recognizer struct2)
                    (same-fields struct1 struct2))
               (equiv-rec i n struct1 struct2))
      :rule-classes ()
      :hints
      (("Subgoal *1/3"
        :use ((:instance same-fields-necc))))))

  (local
    (defthm %struct-extensionality-lemma-1
      (implies (and (recognizer struct1)
                    (recognizer struct2)
                    (equiv-rec 0 (n) struct1 struct2))
               (same-fields struct1 struct2))
      :rule-classes ()
      :hints
      (("Goal"
        :use equiv
        :expand ((same-fields struct1 struct2))))))

  (local
    (defthm %struct-extensionality-lemma-0
      (implies (and (recognizer struct1)
                    (recognizer struct2))
               (iff (equiv-rec 0 (n) struct1 struct2)
                    (same-fields struct1 struct2)))
      :rule-classes ()
      :hints
      (("Subgoal 2"
        :use ((:instance %struct-extensionality-lemma-2
                         (i 0)
                         (n (n)))))
       ("Subgoal 1"
        :use %struct-extensionality-lemma-1))))

  (defthmd struct-extensionality
    (implies (and (recognizer struct1)
                  (recognizer struct2))
             (equal (equal struct1 struct2)
                    (let ((i (struct-field struct1 struct2)))
                      (if (and (natp i)
                               (< i (n)))
                          (field-equiv i
                                       (accessor i struct1)
                                       (accessor i struct2))
                          t))))
    :rule-classes
    ((:rewrite :corollary (implies (or (recognizer struct1)
                                       (recognizer struct2))
                                   (equal (equal struct1 struct2)
                                          (and (recognizer struct1)
                                               (recognizer struct2)
                                               (let ((i (struct-field struct1 struct2)))
                                                 (if (and (natp i)
                                                          (< i (n)))
                                                     (equal (accessor i struct1)
                                                            (accessor i struct2))
                                                     t)))))))
    :hints
    (("Goal"
      :do-not-induct t
      :in-theory (enable same-fields
                         struct-equality)
      :use %struct-extensionality-lemma-0))))


;;;; FIELD-COPY
(encapsulate (((field-copy * * *) => *
               :formals (i field1 field2)
               :guard (and (natp i)
                           (< i (n))
                           (field-recognizer i field1)
                           (field-recognizer i field2))))
  (local
    (defun field-copy (i field1 field2)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore field1))
      (field-fixer i field2)))

  (defthm field-copy-rw
    (implies (and (natp i)
                  (< i (n)))
             (equal (field-copy i field1 field2)
                    (field-fixer i field2)))))

(defthm field-equiv-implies-equal-field-copy-2
  (implies (and (natp i)
                (< i (n))
                (field-equiv i field1 field1-equiv))
           (equal (field-copy i field1 field2)
                  (field-copy i field1-equiv field2)))
  :rule-classes ()
  :hints
  (("Goal"
    :use ((:instance field-equiv-implies-equal-field-fixer-2
                     (field field1)
                     (field-equiv field1-equiv))))))

(defthm field-equiv-implies-equal-field-copy-3
  (implies (and (natp i)
                (< i (n))
                (field-equiv i field2 field2-equiv))
           (equal (field-copy i field1 field2)
                  (field-copy i field1 field2-equiv)))
  :rule-classes ()
  :hints
  (("Goal"
    :use ((:instance field-equiv-implies-equal-field-fixer-2
                     (field field2)
                     (field-equiv field2-equiv))))))


;;;; `COPY-REC'
(defun copy-rec (i n struct1 struct2)
  (declare (xargs :guard (and (natp i)
                              (natp n)
                              (equal (+ i n) (n))
                              (recognizer struct1)
                              (recognizer struct2))
                  :type-prescription :none
                  :measure (acl2-count n)))
  (if (or (zp n)
          (not (natp i))
          (not (equal (+ i n) (n))))
      (fixer struct1)
      (let* ((field1 (accessor i struct1))
             (field2 (accessor i struct2))
             (field1 (field-copy i field1 field2))
             (struct1 (updater i field1 struct1))
             (struct2 (updater i field2 struct2)))
        (copy-rec (1+ i) (1- n) struct1 struct2))))

(local
  (defthm recognizer-of-copy-rec
    (recognizer (copy-rec i n struct1 struct2))
    :rule-classes
    ((:forward-chaining :trigger-terms ((copy-rec i n struct1 struct2))))))

(local
  (defcong equiv equal (copy-rec j n struct1 struct2) 3))

(local
  (defcong equiv equal (copy-rec j n struct1 struct2) 4))

(local
  (defthm accessor-of-copy-rec
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (< i (n))
                  (equal (+ j n) (n)))
             (equal (accessor i (copy-rec j n struct1 struct2))
                    (if (and (<= j i)
                             (< i (n)))
                        (accessor i struct2)
                        (accessor i struct1))))))

(local
  (in-theory
    (disable copy-rec)))


;;;; `COPY'
(defun copy (struct1 struct2)
  (declare (xargs :guard (and (recognizer struct1)
                              (recognizer struct2))
                  :type-prescription :none))
  (copy-rec 0 (n) struct1 struct2))

(defthm recognizer-of-copy
  (recognizer (copy struct1 struct2))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (copy struct1 struct2)) t))
   (:forward-chaining :trigger-terms ((copy struct1 struct2)))))

(defcong equiv equal (copy struct1 struct2) 1)

(defcong equiv equal (copy struct1 struct2) 2)

(defthm copy-rw
  (equal (copy struct1 struct2)
         (fixer struct2))
  :hints
  (("Goal"
    :in-theory (enable struct-extensionality))))

(local
  (in-theory
    (disable copy)))


;;;; Field Export
(encapsulate (((field-export-p * *) => *
               :formals (i x)
               :guard (and (natp i)
                           (< i (n))))
              ((field-export * *) => *
               :formals (i field)
               :guard (and (natp i)
                           (< i (n))
                           (field-recognizer i field)))
              ((field-import * * *) => *
               :formals (i export field)
               :guard (and (natp i)
                           (< i (n))
                           (field-export-p i export)
                           (field-recognizer i field))))
  (local
    (defun field-export-p (i x)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (field-recognizer i x)))

  (local
    (defun field-export (i field)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (field-fixer i field)))

  (defthm field-export-p-of-field-export
    (implies (and (natp i)
                  (< i (n)))
             (field-export-p i (field-export i field))))

  (defthm field-equiv-implies-equal-field-export-2
    (implies (and (natp i)
                  (< i (n))
                  (field-equiv i field field-equiv))
             (equal (field-export i field)
                    (field-export i field-equiv)))
    :rule-classes ()
    :hints
    (("Goal"
      :use field-equiv-implies-equal-field-fixer-2)))

  (local
    (defun field-import (i export field)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore field))
      (field-fixer i export)))

  (defthm field-recognizer-of-field-import
    (implies (and (natp i)
                  (< i (n)))
             (field-recognizer i (field-import i export field))))

  (defthm field-import-ignores-2
    (implies (and (natp i)
                  (< i (n)))
             (equal (field-import i export field)
                    (field-import i export :ignore)))
    :rule-classes
    ((:rewrite :corollary (implies (and (syntaxp (not (equal field '':ignore)))
                                        (natp i)
                                        (< i (n)))
                                   (equal (field-import i export field)
                                          (field-import i export :ignore))))))

  (defthm field-export-of-field-import
    (implies (and (natp i)
                  (< i (n))
                  (field-export-p i export))
             (equal (field-export i (field-import i export field))
                    export)))

  (defthm field-import-of-field-export
    (implies (and (natp i)
                  (< i (n)))
             (equal (field-import i (field-export i field1) field2)
                    (field-fixer i field1)))))


;;;; `EXPORTP-REC'
(defun exportp-rec (i n x)
  (declare (xargs :guard (and (natp i)
                              (natp n)
                              (equal (+ i n) (n)))
                  :type-prescription :none
                  :measure (acl2-count n)))
  (cond
    ((or (zp n)
         (not (natp i))
         (not (equal (+ i n) (n))))
     (null x))
    ((atom x)
     nil)
    (t
     (and (field-export-p i (car x))
          (exportp-rec (1+ i) (1- n) (cdr x))))))

(defthm exportp-rec-tp
  (booleanp (exportp-rec i n x))
  :rule-classes :type-prescription)

(local
  (defthm exportp-rec-fc
    (implies (and (natp i)
                  (natp n)
                  (equal (+ i n) (n))
                  (exportp-rec i n x))
             (and (true-listp x)
                  (equal (len x) n)))
    :rule-classes
    ((:forward-chaining :trigger-terms ((exportp-rec i n x))))))

(local
  (defthm field-export-p-of-nth-when-exportp-rec-lemma
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (< i n)
                  (equal (+ j n) (n))
                  (exportp-rec j n x))
             (field-export-p (+ i j) (nth i x)))
    :rule-classes ()))

(defthm field-export-p-of-nth-when-exportp-rec
  (implies (and (natp i)
                (< i (n))
                (exportp-rec 0 (n) x))
           (field-export-p i (nth i x)))
  :hints
  (("Goal"
    :use ((:instance field-export-p-of-nth-when-exportp-rec-lemma
                     (j 0)
                     (n (n)))))))

(local
  (defthm len-when-exportp-rec
    (implies (and (natp i)
                  (natp n)
                  (force (equal (+ i n) (n)))
                  (exportp-rec i n x))
             (equal (len x) n))
    :rule-classes
    ((:forward-chaining :trigger-terms ((exportp-rec i n x))))))


;;;; `EXPORTP'
(defun exportp (x)
  (declare (xargs :guard t
                  :type-prescription :none))
  (and (consp x)
       (equal (car x) (name))
       (true-listp x)
       (equal (len x) (1+ (n)))
       (exportp-rec 0 (n) (cdr x))))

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

(local
  (defthm len-when-exportp
    (implies (exportp x)
             (equal (len x) (1+ (n))))
    :hints
    (("Goal"
      :expand ((len x))
      :in-theory (disable nthcdr
                          len)))))


;;;; `EXPORT-REC'
(defun export-rec (i n struct)
  (declare (xargs :guard (and (natp i)
                              (natp n)
                              (equal (+ i n) (n))
                              (recognizer struct))
                  :type-prescription :none
                  :measure (acl2-count n)))
  (if (or (zp n)
          (not (natp i))
          (not (equal (+ i n) (n))))
      ()
      (let* ((field (accessor i struct))
             (field-export (field-export i field)))
        (cons field-export
              (export-rec (1+ i) (1- n) struct)))))

(defthm export-rec-tp
  (true-listp (export-rec i n struct))
  :rule-classes
  ((:rewrite :corollary (equal (true-listp (export-rec i n struct)) t))
   (:type-prescription :typed-term (export-rec i n struct))))

(defthm exportp-rec-of-export-rec
  (implies (and (natp i)
                (natp n)
                (equal (+ i n) (n)))
           (exportp-rec i n (export-rec i n struct))))

(defcong equiv equal (export-rec i n struct) 3)

(local
  (defthm nthcdr-of-export-rec
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (equal (+ i n) (n)))
             (equal (nthcdr j (export-rec i n struct))
                    (and (< j n)
                         (export-rec (+ i j) (- n j) struct))))
    :hints
    (("Goal"
      :induct (dec-inc-dec-ind j i n)))))

(defthm len-of-export-rec
  (implies (and (natp i)
                (natp n)
                (equal (+ i n) (n)))
           (equal (len (export-rec i n struct))
                  n)))

(local
  (defthm car-of-export-rec
    (implies (and (natp j)
                  (natp n)
                  (equal (+ j n) (n)))
             (equal (car (export-rec j n struct))
                    (and (< 0 n)
                         (field-export j (accessor j struct)))))))

(defthm nth-of-export-rec
  (implies (and (natp i)
                (natp j)
                (natp n)
                (< i n)
                (equal (+ j n) (n)))
           (equal (nth i (export-rec j n struct))
                  (field-export (+ i j) (accessor (+ i j) struct))))
  :hints
  (("Goal"
    :induct (dec-inc-dec-ind i j n))))


;;;; `EXPORT'
(defun export (struct)
  (declare (xargs :guard (recognizer struct)
                  :type-prescription :none))
  (cons (name)
        (export-rec 0 (n) struct)))

(defthm export-tp
  (and (consp (export struct))
       (true-listp (export struct)))
  :rule-classes :type-prescription)

(defthm exportp-of-export
  (exportp (export struct))
  :rule-classes
  ((:rewrite :corollary (equal (exportp (export struct)) t))
   (:forward-chaining :trigger-terms ((export struct)))))

(defcong equiv equal (export struct) 1)


;;;; `IMPORT-REC'
(defun import-rec (i n list struct)
  (declare (xargs :guard (and (natp i)
                              (natp n)
                              (equal (+ i n) (n))
                              (exportp-rec i n list)
                              (recognizer struct))
                  :type-prescription :none
                  :measure (acl2-count list)))
  (if (or (zp n)
          (not (natp i))
          (not (equal (+ i n) (n)))
          (atom list))
      (fixer struct)
      (let* ((field (accessor i struct))
             (field (field-import i (car list) field))
             (struct (updater i field struct)))
        (import-rec (1+ i) (1- n) (cdr list) struct))))

(defthm recognizer-of-import-rec
  (recognizer (import-rec i n list struct))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (import-rec i n list struct)) t))
   (:forward-chaining :trigger-terms ((import-rec i n list struct)))))

(defcong equiv equal (import-rec i n list struct) 4)

(local
  (defthm updater-of-updater-same-split
    (implies (and (natp i)
                  (natp j)
                  (< i (n))
                  (< j (n))
                  (case-split (equal i j)))
             (equal (updater i field1 (updater j field2 struct))
                    (updater i field1 struct)))
    :hints
    (("Goal"
      :in-theory (enable struct-extensionality)))))

(local
  (defthm updater-of-updater-diff
    (implies (and (natp i)
                  (natp j)
                  (< i (n))
                  (< j (n))
                  (not (equal i j)))
             (equal (updater i field1 (updater j field2 struct))
                    (updater j field2 (updater i field1 struct))))
    :rule-classes
    ((:rewrite :loop-stopper ((i j updater))))
    :hints
    (("Goal"
      :in-theory (enable struct-extensionality)))))

(local
  (defthm import-rec-of-updater
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (< i (n))
                  (equal (+ j n) (n))
                  (exportp-rec j n list))
             (equal (import-rec j n list (updater i field struct))
                    (if (and (<= j i)
                             (< i (n)))
                        (import-rec j n list struct)
                        (updater i field (import-rec j n list struct)))))))

(defthm accessor-of-import-rec
  (implies (and (natp i)
                (natp j)
                (natp n)
                (< i (n))
                (equal (+ j n) (n))
                (exportp-rec j n list))
           (equal (accessor i (import-rec j n list struct))
                  (if (and (<= j i)
                           (< i (n)))
                      (field-import i (nth (- i j) list) :ignore)
                      (accessor i struct))))
  :hints
  (("Goal"
    :induct (import-rec j n list struct))))


;;;; `IMPORT'
(defun import (export struct)
  (declare (xargs :guard (and (exportp export)
                              (recognizer struct))
                  :type-prescription :none))
  (if (exportp export)
      (let ((list (cdr export))
            (struct (fixer struct)))
        (import-rec 0 (n) list struct))
      (creator)))

(defthm recognizer-of-import
  (recognizer (import export struct))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (import export struct)) t))
   (:forward-chaining :trigger-terms ((import export struct)))))

(defcong equiv equal (import export struct) 2)

(defthm import-ignores-2
  (equal (import export struct)
         (import export :ignore))
  :rule-classes
  ((:rewrite :corollary (implies (syntaxp (not (equal struct '':ignore)))
                                 (equal (import export struct)
                                        (import export :ignore)))))
  :hints
  (("Goal"
    :in-theory (enable struct-extensionality))))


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

  (local
    (in-theory
      (disable exportp
               export-rec)))

  (defthm export-of-import
    (implies (exportp export)
             (equal (export (import export struct))
                    export))
    :hints
    ((acl2::equal-by-nths-hint)
     ("Subgoal 1"
      :in-theory (enable exportp)))))

(defthm import-of-export
  (equal (import (export struct1) struct2)
         (fixer struct1))
  :hints
  (("Goal"
    :in-theory (enable struct-extensionality))))


;;;; Constraints
(defconst *exports* '(name
                      n
                      initial-value
                      field-recognizer
                      field-fixer
                      field-equiv
                      field-copy
                      field-export-p
                      field-export
                      field-import

                      recognizer-rec
                      recognizer
                      creator-rec
                      creator
                      fixer
                      accessor-rec
                      accessor
                      updater-rec
                      updater
                      view-wrapper-rec
                      view-wrapper
                      equiv-rec
                      equiv
                      same-fields
                      struct-field
                      copy-rec
                      copy
                      exportp-rec
                      exportp
                      export-rec
                      export
                      import-rec
                      import))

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
           accessor
           (accessor)
           updater
           (updater)
           view-wrapper-rec
           (view-wrapper-rec)
           view-wrapper
           (view-wrapper)
           equiv-rec
           (equiv-rec)
           equiv
           (equiv)
           same-fields
           copy-rec
           (copy-rec)
           copy
           (copy)
           exportp-rec
           (exportp-rec)
           exportp
           (exportp)
           export-rec
           (export-rec)
           export
           (export)
           import-rec
           (import-rec)
           import
           (import)))
