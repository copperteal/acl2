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
  (let ((i (nfix i))
        (struct (fixer struct)))
    (field-fixer i (nth-without-guard i struct))))

(defun updater (i field struct)
  (declare (xargs :guard (and (natp i)
                              (< i (n))
                              (field-recognizer i field)
                              (recognizer struct))
                  :verify-guards nil
                  :type-prescription :none))
  (let ((i (nfix i))
        (field (field-fixer i field))
        (struct (fixer struct)))
    (fixer (update-nth-without-guard i field struct))))

(defun view-rec (i rem struct)
  (declare (xargs :guard (and (natp i)
                              (natp rem)
                              (recognizer-rec i rem struct))
                  :type-prescription :none))
  (if (zp rem)
      (name)
      (cons (field-fixer i
                         (nth-without-guard i struct))
            (view-rec (1+ i) (1- rem) struct))))

(defun view (struct)
  (declare (xargs :guard (recognizer struct)
                  :verify-guards nil
                  :type-prescription :none))
  (let ((struct (fixer struct)))
    (fixer (view-rec 0 (n) struct))))

(defun equiv-rec (i rem struct1 struct2)
  (declare (xargs :guard (and (natp i)
                              (natp rem)
                              (<= (+ i rem) (n))
                              (recognizer struct1)
                              (recognizer struct2))
                  :verify-guards nil
                  :type-prescription :none
                  :measure (acl2-count rem)))
  (if (zp rem)
      t
      (let ((i (nfix i)))
        (and (equal (accessor i struct1)
                    (accessor i struct2))
             (equiv-rec (1+ i) (1- rem) struct1 struct2)))))

(defun equiv (struct1 struct2)
  (declare (xargs :guard (and (recognizer struct1)
                              (recognizer struct2))
                  :verify-guards nil
                  :type-prescription :none))
  (equiv-rec 0 (n) struct1 struct2))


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
  (recognizer (fixer struct))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (fixer struct)) t))
   (:forward-chaining :trigger-terms ((fixer struct)))))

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
;;                       (recognizer-rec j lem struct))
;;                  (recognizer-rec i j rem struct))
;;         :rule-classes ()
;;         :hints
;;         (("Goal"
;;           :induct (and (recognizer-rec j lem struct)
;;                        (recognizer-rec i j rem struct))))))

;;     (defthm recognizer-rec-when-recognizer
;;       (implies (and (natp i)
;;                     (natp rem)
;;                     (equal (+ i rem) (n))
;;                     (recognizer struct))
;;                (recognizer-rec i j rem struct))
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
                      (recognizer-rec j rem struct))
                 (field-recognizer i (nth i struct)))
        :rule-classes ()
        :hints
        (("Goal"
          :induct (recognizer-rec i rem struct)))))

    (defthm field-recognizer-of-nth
      (implies (and (natp i)
                    (< i (n))
                    (recognizer struct))
               (field-recognizer i (nth i struct)))
      :hints
      (("Goal"
        :use ((:instance field-recognizer-of-nth-lemma
                         (j 0)
                         (rem (n)))))))))

(verify-guards accessor)

(verify-guards equiv-rec)

(verify-guards equiv)

(defthm field-recognizer-of-accessor
  (field-recognizer i (accessor i struct))
  :rule-classes
  ;; TODO: must we restrict to boolean valued field recognizers?
  ((:rewrite :corollary (equal (field-recognizer i (accessor i struct)) t))
   (:forward-chaining :trigger-terms ((accessor i struct)))))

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
;;                     (recognizer struct))
;;                (recognizer-rec i j rem (update-nth j field struct)))
;;       :hints
;;       (("Goal"
;;         :induct (creator-rec i rem))
;;        ("Subgoal *1/2.5"
;;         :use ((:instance nthcdr-when-recognizer-rec
;;                          (x struct)
;;                          (i 1)
;;                          (rem (+ -1 (n))))))))))

(local
  (defthm recognizer-rec-of-update-nth
    (implies (and (natp i)
                  (natp j)
                  (natp rem)
                  (field-recognizer j field)
                  (recognizer-rec i rem struct))
             (recognizer-rec i rem (update-nth j field struct)))
    :hints
    (("Goal"
      :induct (creator-rec i rem)
      :in-theory (disable update-nth
                          nth)))))

(verify-guards updater)

(defthm recognizer-of-updater
  (recognizer (updater i field struct))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (updater i field struct)) t))
   (:forward-chaining :trigger-terms ((updater i field struct)))))

;; TODO: delete
;; (local
;;   (defthm len-of-view-rec
;;     (implies (and (natp i)
;;                   (natp rem)
;;                   (<= (+ i rem) (n))
;;                   (recognizer struct))
;;              (equal (len (view-rec i rem struct))
;;                     (len struct)))))

;; (local
;;   (defthmd field-recognizer-of-nth-force
;;     (implies (force (and (natp i)
;;                          (< i (n))
;;                          (recognizer struct)))
;;              (field-recognizer i (nth i struct)))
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
;;                          (recognizer struct)))
;;              (recognizer-rec i j rem (update-nth j field struct)))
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
;;                     (recognizer struct))
;;                (equal (nthcdr i (view-rec j rem struct))
;;                       (view-rec (+ i j) (- rem i) (nthcdr i struct))))
;;       :hints
;;       (("Goal"
;;         :induct (dec-inc-dec-ind i j rem))
;;        ("Subgoal *1/2.2"
;;         :expand ((nthcdr i (view-rec (+ 1 j) (+ -1 rem) struct))
;;                  (nthcdr i struct)))))))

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
;;                       (recognizer struct))
;;                  (equal (nthcdr (n) (view-rec i rem struct))
;;                         (name)))
;;         :hints
;;         (("Goal"
;;           :induct (view-rec i rem struct)))))

;;     (defthm recognizer-rec-of-view-rec
;;       (implies (and (natp i)
;;                     (posp rem)
;;                     (< i (n))
;;                     (equal (+ i rem) (n))
;;                     (natp j)
;;                     (natp lem)
;;                     (<= j i)
;;                     (equal (+ j lem) (+ i rem))
;;                     (recognizer struct))
;;                (recognizer-rec i j rem (view-rec j lem struct)))
;;       :hints
;;       (("Goal"
;;         :induct (creator-rec i rem)
;;         :in-theory (e/d (field-recognizer-of-nth-force
;;                          recognizer-rec-of-update-nth-force)
;;                         (recognizer)))))))

(local
  (defthm nthcdr-of-view-rec
    (equal (nthcdr rem (view-rec i rem struct))
           (name))))

(local
  (defthm len-of-view-rec
    (implies (and (natp i)
                  (natp rem))
             (equal (len (view-rec i rem struct))
                    rem))))

(local
  (defthm consp-of-view-rec
    (equal (consp (view-rec i rem struct))
           (posp rem))))

(local
  (defthm car-of-view-rec
    (implies (and (natp i)
                  (natp rem))
             (equal (car (view-rec i rem struct))
                    (and (< 0 rem)
                         (field-fixer i (nth i struct)))))
    :hints
    (("Goal"
      :expand ((view-rec i 1 struct))))))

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
             (equal (nth i (view-rec j rem struct))
                    (field-fixer (+ i j) (nth (+ i j) struct))))
    :hints
    (("Goal"
      :induct (dec-inc-dec-ind i j rem)
      :in-theory (enable acl2::nth-when-too-large)))))

(local
  (defthm recognizer-rec-of-view-rec
    (implies (and (natp i)
                  (natp rem)
                  (<= (+ i rem) (n))
                  (recognizer-rec i rem struct))
             (recognizer-rec i rem (view-rec 0 (n) struct)))
    :hints
    (("Goal"
      :induct (recognizer-rec i rem struct)
      :in-theory (disable nth
                          view-rec)))))

(verify-guards view)

(defthm recognizer-of-view
  (recognizer (view struct))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (view struct)) t))
   (:forward-chaining :trigger-terms ((view struct)))))

(defthm booleanp-of-equiv-rec
  (booleanp (equiv-rec i rem struct1 struct2))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (equiv-rec i rem struct1 struct2)) t))
   (:type-prescription :typed-term (equiv-rec i rem struct1 struct2)))
  :hints
  (("Goal"
    :in-theory (disable accessor))))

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
  (defthm accessor-bad-arg-1
    (implies (not (natp i))
             (equal (accessor i struct)
                    (accessor 0 struct)))))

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
                  (not (recognizer struct)))
             (equal (accessor i struct)
                    (initial-value i)))))

(local
  (defthm updater-bad-arg-1
    (implies (not (natp i))
             (equal (updater i field struct)
                    (updater 0 field struct)))))

(local
  (defthm updater-bad-arg-2
    (implies (not (field-recognizer i field))
             (equal (updater i (field-fixer i field) struct)
                    (updater i field struct)))))

(local
  (defthm updater-bad-arg-3
    (implies (and (natp i)
                  (not (recognizer struct)))
             (equal (updater i field struct)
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
    (implies (not (recognizer struct))
             (equal (view struct)
                    (creator)))))

(local
  (defthm equiv-rec-bad-arg-1
    (implies (not (natp i))
             (equal (equiv-rec i rem struct1 struct2)
                    (equiv-rec 0 rem struct1 struct2)))))

(local
  (defthm equiv-rec-bad-arg-2
    (implies (not (natp rem))
             (equal (equiv-rec i rem struct1 struct2)
                    t))))

(local
  (defthm equiv-rec-bad-arg-3
    (implies (not (recognizer struct1))
             (equal (equiv-rec i rem struct1 struct2)
                    (equiv-rec i rem (creator) struct2)))
    :hints
    (("Goal"
      :in-theory (disable creator
                          recognizer)))))

(local
  (defthm equiv-rec-bad-arg-4
    (implies (not (recognizer struct2))
             (equal (equiv-rec i rem struct1 struct2)
                    (equiv-rec i rem struct1 (creator))))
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
  (implies (field-equiv i field field-equiv)
           (equal (updater i field struct)
                  (updater i field-equiv struct)))
  :rule-classes ()
  :hints
  (("Goal"
    :use field-equiv-implies-equal-field-fixer-1)))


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

;; TODO: delete
;; (local
;;   (defthm car-of-updater-rec
;;     (equal (car (updater-rec i field struct))
;;            (if (zp i)
;;                field
;;                (car struct)))))

;; (local
;;   (defthm accessor-rec-of-updater-rec
;;     (implies (and (natp i)
;;                   (< i (n))
;;                   (natp j)
;;                   (< j (n))
;;                   (field-recognizer j field)
;;                   (recognizer struct))
;;              (equal (accessor-rec i (updater-rec j field struct))
;;                     (if (equal i j)
;;                         field
;;                         (accessor-rec i struct))))
;;     :hints
;;     (("Goal"
;;       :in-theory (enable accessor-rec-downward)))))

(defthm accessor-of-updater
  (implies (and (natp i)
                (< i (n))
                (natp j)
                (< j (n)))
           (equal (accessor i (updater j field struct))
                  (if (equal i j)
                      (field-fixer i field)
                      (accessor i struct)))))

;; TODO: delete
;; (local
;;   (defthm accessor-rec-of-view-rec
;;     (implies (and (natp i)
;;                   (natp j)
;;                   (recognizer-rec j struct))
;;              (equal (accessor-rec i (view-rec j struct))
;;                     (accessor-rec i struct)))
;;     :hints
;;     (("Goal"
;;       :induct (dec-inc-cdr-ind i j struct)))))

(defthm accessor-of-view
  (implies (and (natp i)
                (< i (n)))
           (equal (accessor i (view struct))
                  (accessor i struct)))
  :hints
  (("Goal"
    :do-not-induct t)))


;;;; EQUIV-REC
(local
  (defthm equiv-rec-of-fixer-3
    (equal (equiv-rec i rem (fixer struct1) struct2)
           (equiv-rec i rem struct1 struct2))))

(local
  (defthm equiv-rec-of-fixer-4
    (equal (equiv-rec i rem struct1 (fixer struct2))
           (equiv-rec i rem struct1 struct2))))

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
      (defun equiv-rec/shim (i rem struct1 struct2)
        (declare (xargs :guard t
                        :verify-guards nil
                        :measure (acl2-count rem)
                        :type-prescription :none))
        (if (zp rem)
            t
            (let ((i (nfix i)))
              (and (equal (nth-without-guard i struct1)
                          (nth-without-guard i struct2))
                   (equiv-rec/shim (1+ i) (1- rem) struct1 struct2))))))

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
        (equal (equiv-rec/shim i rem (true-list-fix struct1) struct2)
               (equiv-rec/shim i rem struct1 struct2))))

    (local
      (defthm equiv-rec/shim-of-true-list-fix-4
        (equal (equiv-rec/shim i rem struct1 (true-list-fix struct2))
               (equiv-rec/shim i rem struct1 struct2))))

    (local
      (defthm recognizer-rec-of-true-list-fix
        (equal (recognizer-rec i rem (true-list-fix struct))
               (recognizer-rec i rem struct))))

    (local
      (defthm nth-equal-when-equiv-rec/shim
        (implies (and (natp i)
                      (natp rem)
                      (natp n)
                      (<= i n)
                      (< n (+ i rem))
                      (equiv-rec/shim i rem struct1 struct2))
                 (equal (nth n struct1)
                        (nth n struct2)))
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
                           (n acl2::n)
                           (i 0)
                           (rem (n))))))))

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
                      (natp rem)
                      (<= (+ i rem) (n))
                      (recognizer struct1)
                      (recognizer struct2))
                 (equal (equiv-rec i rem struct1 struct2)
                        (equiv-rec/shim i rem struct1 struct2)))))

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

(defcong equiv equal (view struct) 1
  :hints
  (("Goal"
    :in-theory (enable view))))

(defcong equiv equal (equiv-rec i rem struct1 struct2) 3)

(defcong equiv equal (equiv-rec i rem struct1 struct2) 4)


;;;; View Rewrite Theorems
(local
  (defthm view-elim-lemma
    (implies (and (natp i)
                  (natp rem)
                  (<= (+ i rem) (n))
                  (recognizer struct))
             (equiv-rec i rem (view struct) struct))))

(defthm view-elim
  (implies (recognizer struct)
           (equal (view struct)
                  struct))
  :hints
  (("Goal"
    :in-theory (enable struct-equality))))

(defthm updater-of-view
  (equal (updater i field struct)
         (view (updater i field struct))))

(i-am-here)


;;;; Extensionality
(defthmd struct-extensionality
  (implies (and (recognizer struct1)
                (recognizer struct2))
           (equal (equal struct1 struct2)
                  (equiv-rec 0 (n) struct1 struct2)))
  :rule-classes
  ((:rewrite :corollary (implies (or (recognizer struct1)
                                     (recognizer struct2))
                                 (equal (equal struct1 struct2)
                                        (and (recognizer struct1)
                                             (recognizer struct2)
                                             (equiv-rec 0 (n)
                                                        (double-rewrite struct1)
                                                        (double-rewrite struct2)))))))
  :hints
  (("Goal"
    :in-theory (enable struct-equality))))

(defun-sk struct-same-fields (struct1 struct2)
  (declare (xargs :guard (and (recognizer struct1)
                              (recognizer struct2))
                  :type-prescription :none))
  (forall index
    (non-exec
      (equal (accessor i struct1)
             (accessor i struct2))))
  :rewrite :direct
  :skolem-name struct-index)

(defthm booleanp-of-struct-same-fields
  (booleanp (struct-same-fields struct1 struct2))
  :rule-classes :type-prescription)

(local
  (in-theory
    (disable struct-same-fields
             struct-same-fields-necc)))

(encapsulate ()
  (local
    (defthm struct-same-fields-reflexive
      (struct-same-fields x x)
      :hints
      (("Goal"
        :expand ((struct-same-fields x x))))))

  (local
    (defthm struct-same-fields-symmetric
      (implies (struct-same-fields x y)
               (struct-same-fields y x))
      :hints
      (("Goal"
        :in-theory (enable struct-same-fields-necc)
        :expand ((struct-same-fields y x))))))

  (local
    (defthm struct-same-fields-transitive
      (implies (and (struct-same-fields x y)
                    (struct-same-fields y z))
               (struct-same-fields x z))
      :rule-classes ()
      :hints
      (("Goal"
        :in-theory (enable struct-same-fields-necc)
        :expand ((struct-same-fields x z))))))

  (defequiv struct-same-fields
    :hints
    (("Goal"
      :use struct-same-fields-transitive))))

(defrefinement equiv struct-same-fields
  :hints
  (("Goal"
    :expand ((struct-same-fields x y)))))

(encapsulate ()
  (local
    (defthm %struct-extensionality-lemma-2
      (implies (and (recognizer struct1)
                    (recognizer struct2)
                    (equal (length struct1)
                           (length struct2))
                    (struct-same-fields struct1 struct2))
               (equiv-rec i rem struct1 struct2))
      :rule-classes ()
      :hints
      (("Subgoal *1/2"
        :use ((:instance struct-same-fields-necc
                         (index (+ -1 bound))))))))

  (local
    (defthm %struct-extensionality-lemma-1
      (implies (and (recognizer struct1)
                    (recognizer struct2)
                    (equal (length struct1)
                           (length struct2))
                    (equiv-rec (length struct1)
                               struct1 struct2))
               (struct-same-fields struct1 struct2))
      :rule-classes ()
      :hints
      (("Goal"
        :in-theory (disable equiv-def)
        :use equiv
        :expand ((struct-same-fields struct1 struct2))))))

  (local
    (defthm %struct-extensionality-lemma-0
      (implies (and (recognizer struct1)
                    (recognizer struct2)
                    (equal (length struct1)
                           (length struct2)))
               (iff (equiv-rec (length struct1) struct1 struct2)
                    (struct-same-fields struct1 struct2)))
      :rule-classes ()
      :hints
      (("Subgoal 2"
        :use ((:instance %struct-extensionality-lemma-2
                         (bound (length struct1)))))
       ("Subgoal 1"
        :use %struct-extensionality-lemma-1))))

  (defthmd struct-extensionality
    (implies (and (recognizer struct1)
                  (recognizer struct2))
             (equal (equal struct1 struct2)
                    (and (nat-equiv (length struct1) (length struct2))
                         (let ((index (struct-index struct1 struct2)))
                           (field-equiv (accessor i struct1)
                                        (accessor i struct2))))))
    :rule-classes
    ((:rewrite :corollary
               (implies (or (recognizer struct1)
                            (recognizer struct2))
                        (equal (equal struct1 struct2)
                               (and (recognizer struct1)
                                    (recognizer struct2)
                                    (equal (length (double-rewrite struct1))
                                           (length (double-rewrite struct2)))
                                    (let ((index (struct-index struct1 struct2)))
                                      (equal (accessor i struct1)
                                             (accessor i struct2))))))))
    :hints
    (("Goal"
      :do-not-induct t
      :in-theory (enable struct-same-fields
                         struct-equality)
      :use %struct-extensionality-lemma-0))))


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
(defun copy-rec (bound struct1 struct2)
  (declare (xargs :guard (and (natp bound)
                              (recognizer struct1)
                              (<= bound (length struct1))
                              (recognizer struct2)
                              (<= bound (length struct2)))
                  :type-prescription :none))
  (if (zp bound)
      (fixer struct1)
      (let* ((index (1- bound))
             (field1 (accessor i struct1))
             (field2 (accessor i struct2))
             (field1 (field-copy field1 field2))
             (struct1 (updater index field1 struct1))
             (struct2 (updater index field2 struct2)))
        (copy-rec index struct1 struct2))))

(local
  (defthm recognizer-of-copy-rec
    (recognizer (copy-rec bound struct1 struct2))
    :rule-classes
    ((:forward-chaining :trigger-terms ((copy-rec bound struct1 struct2))))))

(local
  (encapsulate ()
    (local
      (defthm length-of-copy-rec-lemma
        (equal (length (copy-rec bound struct1 struct2))
               (length (double-rewrite struct1)))))

    (local
      (defthm accessor-of-copy-rec-lemma
        (equal (accessor i (copy-rec bound struct1 struct2))
               (cond
                 ((<= (length (double-rewrite struct1)) (nfix index))
                  (initial-value))
                 ((< (nfix index) (nfix (double-rewrite bound)))
                  (accessor i (double-rewrite struct2)))
                 (t
                  (accessor i (double-rewrite struct1)))))))

    (local
      (in-theory
        (e/d (struct-extensionality)
             ((:i copy-rec)))))

    (local
      (defthm nat-equiv-implies-equal-copy-rec-1-lemma
        (implies (nat-equiv (double-rewrite bound)
                            (double-rewrite bound-equiv))
                 (equiv-rec b
                            (copy-rec bound struct1 struct2)
                            (copy-rec bound-equiv struct1 struct2)))))

    (defcong nat-equiv equal (copy-rec bound struct1 struct2) 1)

    (local
      (defthm equiv-implies-equal-copy-rec-2-lemma
        (implies (equiv (double-rewrite struct1)
                        (double-rewrite struct1-equiv))
                 (equiv-rec b
                            (copy-rec bound struct1 struct2)
                            (copy-rec bound struct1-equiv struct2)))))

    (defcong equiv equal (copy-rec bound struct1 struct2) 2)

    (local
      (defthm equiv-implies-equal-copy-rec-3-lemma
        (implies (equiv (double-rewrite struct2)
                        (double-rewrite struct2-equiv))
                 (equiv-rec b
                            (copy-rec bound struct1 struct2)
                            (copy-rec bound struct1 struct2-equiv)))))

    (defcong equiv equal (copy-rec bound struct1 struct2) 3)

    (defthm length-of-copy-rec
      (equal (length (copy-rec bound struct1 struct2))
             (length struct1)))

    (defthm accessor-of-copy-rec
      (equal (accessor i (copy-rec bound struct1 struct2))
             (cond
               ((<= (length struct1) (nfix index))
                (initial-value))
               ((< (nfix index) (nfix bound))
                (accessor i struct2))
               (t
                (accessor i struct1)))))))

(local
  (in-theory
    (disable copy-rec)))


;;;; `COPY'
(defun copy (struct1 struct2)
  (declare (xargs :guard (and (recognizer struct1)
                              (recognizer struct2))
                  :type-prescription :none))
  (let* ((length2 (length struct2))
         (struct1 (resizer length2 struct1)))
    (copy-rec length2 struct1 struct2)))

(defthm recognizer-of-copy
  (recognizer (copy struct1 struct2))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (copy struct1 struct2)) t))
   (:forward-chaining :trigger-terms ((copy struct1 struct2)))))

(defcong equiv equal (copy struct1 struct2) 1)

(defcong equiv equal (copy struct1 struct2) 2)

(encapsulate ()
  (local
    (defthm %copy-rw-lemma
      (equiv-rec b
                 (copy-rec (length struct2)
                           (resizer (length struct2) struct1)
                           struct2)
                 struct2)))

  (local
    (in-theory
      (enable struct-extensionality)))

  (defthm copy-rw
    (equal (copy struct1 struct2)
           (fixer struct2))))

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
(defun export-acc (bound acc struct)
  (declare (xargs :guard (and (natp bound)
                              (true-listp acc)
                              (exportp-rec acc)
                              (recognizer struct)
                              (<= bound (length struct)))
                  :type-prescription :none))
  (if (zp bound)
      (true-list-fix acc)
      (let* ((index (1- bound))
             (field (accessor i struct))
             (field-export (field-export field)))
        (export-acc index
                    (cons field-export acc)
                    struct))))

(defthm export-acc-tp
  (true-listp (export-acc bound acc struct))
  :rule-classes
  ((:rewrite :corollary (equal (true-listp (export-acc bound acc struct)) t))
   (:type-prescription :typed-term (export-acc bound acc struct)
                       :corollary (implies (true-listp acc)
                                           (true-listp (export-acc bound acc struct))))))

(defthm exportp-rec-of-export-acc
  (implies (true-listp acc)
           (equal (exportp-rec (export-acc bound acc struct))
                  (exportp-rec acc))))

(defcong nat-equiv equal (export-acc bound acc struct) 1
  :hints
  (("Goal"
    :induct (double-dec-ind bound bound-equiv)
    :in-theory (disable acl2::nat-equiv-implies-equal-zp-1))))

(defcong list-equiv equal (export-acc bound acc struct) 2)

(defcong equiv equal (export-acc bound acc struct) 3)

(defthm len-of-export-acc
  (equal (len (export-acc bound acc struct))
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
               (equal (nth n (export-acc bound acc struct))
                      (cond
                        ((< n bound)
                         (field-export (accessor (double-rewrite n) struct)))
                        ((< n (+ bound (len acc)))
                         (nth (- n bound) acc))
                        (t
                         nil))))))

  (defthm nth-of-export-acc
    (equal (nth n (export-acc bound acc struct))
           (let ((n (nfix n))
                 (bound (nfix bound)))
             (cond
               ((< n bound)
                (field-export (accessor n struct)))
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
(defun export (struct)
  (declare (xargs :guard (recognizer struct)
                  :type-prescription :none))
  (cons (name)
        (export-acc (length struct) () struct)))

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
(defun import-rec (list index struct)
  (declare (xargs :guard (and (exportp-rec list)
                              (natp index)
                              (recognizer struct)
                              (<= (+ (len list) index) (length struct)))
                  :type-prescription :none))
  (if (atom list)
      (fixer struct)
      (let* ((index (nfix index))
             (field (accessor i struct))
             (field (field-import (car list) field))
             (struct (updater i field struct)))
        (import-rec (cdr list) (1+ index) struct))))

(defthm recognizer-of-import-rec
  (recognizer (import-rec list index struct))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (import-rec list index struct)) t))
   (:forward-chaining :trigger-terms ((import-rec list index struct)))))

(defcong nat-equiv equal (import-rec list index struct) 2)

(defcong equiv equal (import-rec list index struct) 3)

(defthm length-of-import-rec
  (equal (length (import-rec list index struct))
         (length struct)))

(encapsulate ()
  (local
    (defthm import-rec-of-updater
      (implies (and (natp index1)
                    (natp index2))
               (equal (import-rec list index1 (updater index2 field struct))
                      (if (or (atom list)
                              (< index2 index1)
                              (<= (+ (len (double-rewrite list)) index1) index2))
                          (updater index2 field (import-rec list index1 struct))
                          (import-rec list index1 struct))))))

  (local
    (defthm accessor-of-import-rec-lemma
      (implies (and (natp index1)
                    (natp index2))
               (equal (accessor i1 (import-rec list index2 struct))
                      (cond
                        ((or (< index1 index2)
                             (<= (length struct) index1))
                         (accessor i1 struct))
                        ((< index1 (+ (len (double-rewrite list)) index2))
                         (field-import (nth (- index1 index2) (double-rewrite list))
                                       :ignore))
                        (t
                         (accessor i1 struct)))))))

  (defthm accessor-of-import-rec
    (equal (accessor i1 (import-rec list index2 struct))
           (let ((index1 (nfix index1))
                 (index2 (nfix index2)))
             (cond
               ((or (< index1 index2)
                    (<= (length struct) index1))
                (accessor i1 struct))
               ((< index1 (+ (len list) index2))
                (field-import (nth (- index1 index2) list)
                              :ignore))
               (t
                (accessor i1 struct)))))
    :hints
    (("Goal"
      :use ((:instance accessor-of-import-rec-lemma
                       (index1 (nfix index1))
                       (index2 (nfix index2))))))))


;;;; `IMPORT'
(defun import (export struct)
  (declare (xargs :guard (and (exportp export)
                              (recognizer struct))
                  :type-prescription :none))
  (if (exportp export)
      (let* ((list (cdr export))
             (struct (resizer (len list) struct)))
        (import-rec list 0 struct))
      (creator)))

(defthm recognizer-of-import
  (recognizer (import export struct))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (import export struct)) t))
   (:forward-chaining :trigger-terms ((import export struct)))))

(defcong equiv equal (import export struct) 2)

(encapsulate ()
  (local
    (defthm import-ignores-2-lemma
      (implies (exportp-rec list)
               (equiv-rec b
                          (import-rec list
                                      0 (resizer (len list) struct))
                          (import-rec list
                                      0
                                      (resizer (len list) :ignore))))
      :hints
      (("Goal"
        :induct (equiv-rec-induction b struct :ignore)))))

  (local
    (in-theory
      (enable struct-extensionality)))

  (defthm import-ignores-2
    (equal (import export struct)
           (import export :ignore))
    :rule-classes
    ((:rewrite :corollary (implies (syntaxp (not (equal struct '':ignore)))
                                   (equal (import export struct)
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
             (equal (export (import export struct))
                    export))
    :hints
    ((acl2::equal-by-nths-hint))))

(encapsulate ()
  (local
    (defthm import-of-export-lemma
      (equiv-rec b
                 (import-rec (export-acc (length struct1)
                                         () struct1)
                             0 (resizer (length struct1) :ignore))
                 struct1)))

  (local
    (in-theory
      (enable struct-extensionality)))

  (defthm import-of-export
    (equal (import (export struct1) struct2)
           (fixer struct1))))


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
                      ;; struct-same-fields
                      ;; struct-index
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
           struct-same-fields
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
