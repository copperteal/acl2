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


(in-package "LEM/TABLE$C")
(set-verify-guards-eagerness 2)

(include-book "std/osets/top" :dir :system)
(local
  (include-book "std/lists/top" :dir :system))
(local
  (include-book "std/alists/top" :dir :system))
(local
  (include-book "mergesort-lemmas"))


;;;; STD Lemmas
(local
  (defthm count-keys-of-hons-remove-assoc-when-hons-assoc-equal
    (implies (hons-assoc-equal k alist)
             (equal (count-keys (hons-remove-assoc k alist))
                    (1- (count-keys alist))))
    :rule-classes
    ((:rewrite :corollary
               (implies (hons-assoc-equal k (double-rewrite alist))
                        (equal (count-keys (hons-remove-assoc k alist))
                               (1- (count-keys alist))))))))

(local
  (defthm count-keys-of-hons-remove-assoc-when-not-hons-assoc-equal
    (implies (not (hons-assoc-equal k alist))
             (equal (count-keys (hons-remove-assoc k alist))
                    (count-keys alist)))
    :rule-classes
    ((:rewrite :corollary
               (implies (not (hons-assoc-equal k (double-rewrite alist)))
                        (equal (count-keys (hons-remove-assoc k alist))
                               (count-keys alist)))))))

(local
  (defthm count-keys-of-alist-fix
    (equal (count-keys (alist-fix x))
           (count-keys x))))


;;;; Key-Value Constraints
(encapsulate (((key-guard *) => *
               :formals (x)
               :guard t)
              ((element-recognizer *) => *
               :formals (x)
               :guard t)
              ((default-value) => *
               :formals ()
               :guard t))
  (local
    (defun key-guard (x)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (symbolp x)))

  (local
    (defun element-recognizer (x)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (symbolp x)))

  (local
    (defun default-value ()
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      '||))

  (defthm default-value-constraint
    (element-recognizer (default-value))))


;;;; Definitions
(defun contents-recognizer (contents)
  (declare (xargs :guard t))
  (cond
    ((atom contents)
     t)
    ((consp (car contents))
     (and (element-recognizer (cdar contents))
          (contents-recognizer (cdr contents))))
    (t
     (contents-recognizer (cdr contents)))))

(defun recognizer (table)
  (declare (xargs :guard t))
  (and (true-listp table)
       (= (cl::length table) 1)
       (contents-recognizer (nth 0 table))
       t))

(defun creator ()
  (declare (xargs :guard t))
  (list nil))

(defun accessor (key table)
  (declare (xargs :guard (and (recognizer table)
                              (key-guard key))))
  (let ((pair (hons-assoc-equal key (nth 0 table))))
    (if pair
        (cdr pair)
        (default-value))))

(defun updater (key value table)
  (declare (xargs :guard (and (recognizer table)
                              (key-guard key)
                              (element-recognizer value))))
  (update-nth 0
              (cons (cons key value)
                    (nth 0 table))
              table))

(defun boundp (key table)
  (declare (xargs :guard (and (recognizer table)
                              (key-guard key))))
  (consp (hons-assoc-equal key (nth 0 table))))

(defun getp (key table)
  (declare (xargs :guard (and (recognizer table)
                              (key-guard key))))
  (mv (accessor key table)
      (boundp key table)))

(defun remover (key table)
  (declare (xargs :guard (and (recognizer table)
                              (key-guard key))))
  (update-nth 0
              (hons-remove-assoc key (nth 0 table))
              table))

(defun count (table)
  (declare (xargs :guard (recognizer table)))
  (count-keys (nth 0 table)))

(defun keys (table)
  (declare (xargs :guard (recognizer table)))
  (remove-adjacent-duplicates
   (merge-sort-lexorder
    (alist-keys (nth 0 table)))))

(defun clear (table)
  (declare (xargs :guard (recognizer table)))
  (update-nth 0 nil table))

(defun init (ht-size rehash-size rehash-threshold table)
  (declare (xargs :guard (and (recognizer table)
                              (or (natp ht-size)
                                  (not ht-size))
                              (or (and (rationalp rehash-size)
                                       (<= 1 rehash-size))
                                  (not rehash-size))
                              (or (and (rationalp rehash-threshold)
                                       (<= 0 rehash-threshold)
                                       (<= rehash-threshold 1))
                                  (not rehash-threshold))))
           (ignorable ht-size rehash-size rehash-threshold))
  (update-nth 0 nil table))


;;;; `CONTENTS-RECOGNIZER'
(local
  (defthm contents-recognizer-of-hons-remove-assoc
    (implies (contents-recognizer contents)
             (contents-recognizer (hons-remove-assoc key contents)))))


;;;; `RECOGNIZER'
(defthm recognizer-of-creator
  (recognizer (creator)))

(defthm recognizer-of-updater
  (implies (and (recognizer table)
                (element-recognizer value))
           (recognizer (updater key value table))))

(defthm recognizer-of-remover
  (implies (recognizer table)
           (recognizer (remover key table))))


;;;; `ACCESSOR'
(defthm accessor-of-creator
  (equal (accessor key (creator))
         (default-value)))

(defthm accessor-of-updater
  (equal (accessor key1 (updater key2 value table))
         (if (equal key1 key2)
             value
             (accessor key1 table))))

(defthm accessor-of-remover
  (equal (accessor key1 (remover key2 table))
         (if (equal key1 key2)
             (default-value)
             (accessor key1 table))))


;;;; `BOUNDP'
(defthm boundp-rw
  (equal (boundp key table)
         (set::in key (keys table))))


;;;; `GETP'
(defthm getp-rw
  (mv-let (v0 v1)
          (getp key table)
    (and (equal v0 (accessor key table))
         (equal v1 (boundp key table)))))


;;;; `COUNT'
(encapsulate ()
  (local
    (defthm alist-keys-of-hons-remove-assoc
      (equal (alist-keys (hons-remove-assoc k x))
             (remove k (alist-keys (double-rewrite x))))
      :hints
      (("Goal"
        :in-theory (enable remove-equal
                           hons-remove-assoc
                           remove-equal)))))

  (local
    (defthm count-keys-rw
      (equal (count-keys alist)
             (len (remove-duplicates (alist-keys (double-rewrite alist)))))))

  (local
    (defthm cardinality-as-len
      (implies (set::setp x)
               (equal (set::cardinality x)
                      (len (double-rewrite x))))
      :hints
      (("Goal"
        :in-theory (enable set::cardinality
                           set::setp
                           set::emptyp
                           set::sfix
                           set::head
                           set::tail)))))

  (local
    (defthm no-duplicatesp-of-remove
      (implies (no-duplicatesp x)
               (no-duplicatesp (remove a x)))
      :hints
      (("Goal"
        :in-theory (enable no-duplicatesp
                           remove)))))

  (local
    (defthm duplicity-when-no-duplicatesp
      (implies (no-duplicatesp x)
               (equal (acl2::duplicity a x)
                      (if (member a (double-rewrite x))
                          1
                          0)))
      :hints
      (("Goal"
        :in-theory (enable no-duplicatesp)))))

  (local
    (defun rem-ind (x y)
      (declare (xargs :guard t
                      :verify-guards nil
                      :measure (acl2-count y)))
      (if (or (atom x)
              (atom y))
          (list x y)
          (rem-ind (remove (car y) x) (cdr y)))))

  (local
    (defthm len-when-no-duplicatesp-lemma-1
      (implies (and (no-duplicatesp-equal x)
                    (no-duplicatesp-equal y)
                    (subsetp-equal x y))
               (<= (len x) (len y)))
      :rule-classes ()
      :hints
      (("Goal"
        :induct (rem-ind x y)
        :in-theory (enable subsetp)))))

  (local
    (defthm len-when-no-duplicatesp
      (implies (and (not (equal (len x) (len y)))
                    (no-duplicatesp x)
                    (no-duplicatesp y))
               (not (acl2::set-equiv x y)))
      :rule-classes ()
      :hints
      (("Goal"
        :do-not-induct t
        :in-theory (enable acl2::set-equiv)
        :use ((:instance len-when-no-duplicatesp-lemma-1)
              (:instance len-when-no-duplicatesp-lemma-1
                         (x y)
                         (y x)))))))

  (local
    (defthm no-duplicatesp-when-setp
      (implies (set::setp x)
               (no-duplicatesp x))
      :hints
      (("Goal"
        :in-theory (enable set::setp)))))

  (defthm count-rw
    (equal (count table)
           (set::cardinality (keys table)))
    :hints
    (("Goal"
      :do-not-induct t
      :use ((:instance len-when-no-duplicatesp
                       (x (remove-duplicates-equal (alist-keys (car table))))
                       (y (set::mergesort (alist-keys (car table))))))))))


;;;; `KEYS'
(defthm keys-of-creator
  (equal (keys (creator))
         nil))

(defthm keys-of-updater
  (equal (keys (updater key value table))
         (set::insert key (keys table))))

(encapsulate ()
  (local
    (defthm remove-of-alist-keys
      (equal (remove key (alist-keys alist))
             (alist-keys (hons-remove-assoc key alist)))
      :hints
      (("Goal"
        :in-theory (enable remove
                           alist-keys
                           hons-remove-assoc)))))

  (defthm keys-of-remover
    (equal (keys (remover key table))
           (set::delete key (keys table)))))


;;;; `CLEAR'
(defthm clear-rw
  (implies (recognizer table)
           (equal (clear table)
                  (creator)))
  :hints
  ((equal-by-nths-hint)))


;;;; `INIT'
(defthm init-rw
  (implies (recognizer table)
           (equal (init ht-size rehash-size rehash-threshold table)
                  (creator)))
  :hints
  ((equal-by-nths-hint)))


;;;; Constraints
(defconst *exports* '(key-guard
                      element-recognizer
                      default-value
                      contents-recognizer
                      recognizer
                      creator
                      accessor
                      updater
                      boundp
                      getp
                      remover
                      count
                      keys
                      clear
                      init))

(encapsulate ()
  (local
    (include-book "../../utilities/top"))

  (make-event
    `(defconst *constraints*
       ',(collect-constraint-info *exports* (w state)))))

(in-theory
  (disable contents-recognizer
           (contents-recognizer)
           recognizer
           (recognizer)
           creator
           (creator)
           accessor
           (accessor)
           updater
           (updater)
           boundp
           (boundp)
           getp
           (getp)
           remover
           (remover)
           count
           (count)
           keys
           (keys)
           clear
           (clear)
           init
           (init)))
