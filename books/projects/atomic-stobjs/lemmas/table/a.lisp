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


(in-package "LEM/TABLE$A")
(set-verify-guards-eagerness 2)


(include-book "oset-defuns")
(local
  (include-book "oset-types"))
(include-book "misc/total-order" :dir :system)
(include-book "std/osets/top" :dir :system)
(include-book "kestrel/fty/set" :dir :system)
(include-book "std/omaps/top" :dir :system)

;; TODO: delete after PR merge
#!SET
(encapsulate ()
  (local
    (in-theory
      (enable sequiv)))

  (defcong sequiv equal (emptyp x) 1
    :hints (("Goal" :in-theory (enable emptyp))))

  (defcong sequiv equal (head x) 1
    :hints (("Goal" :in-theory (enable head))))

  (defcong sequiv equal (tail x) 1
    :hints (("Goal" :in-theory (enable tail))))

  (defcong sequiv equal (insert a x) 2
    :hints (("Goal" :in-theory (enable insert))))

  (defcong sequiv equal (cardinality x) 1
    :hints (("Goal" :in-theory (enable cardinality))))

  (defcong sequiv equal (delete a x) 2
    :hints (("Goal" :in-theory (enable delete))))

  (defcong sequiv equal (difference x y) 1
    :hints (("Goal" :in-theory (enable difference))))

  (defcong sequiv equal (difference x y) 2
    :hints (("Goal" :in-theory (enable difference))))

  (defcong sequiv equal (in a x) 2
    :hints (("Goal" :in-theory (enable in))))

  (defcong sequiv equal (intersect x y) 1
    :hints (("Goal" :in-theory (enable intersect))))

  (defcong sequiv equal (intersect x y) 2
    :hints (("Goal" :in-theory (enable intersect))))

  (defcong sequiv equal (intersectp x y) 1)

  (defcong sequiv equal (intersectp x y) 2)

  (defcong sequiv equal (subset x y) 1
    :hints (("Goal" :in-theory (enable subset))))

  (defcong sequiv equal (subset x y) 2
    :hints (("Goal" :in-theory (enable subset))))

  (defcong sequiv equal (union x y) 1
    :hints (("Goal" :in-theory (enable union))))

  (defcong sequiv equal (union x y) 2
    :hints (("Goal" :in-theory (enable union)))))


;;;; Key-Val Constraints
(encapsulate (((name) => *
               :formals ()
               :guard t)
              ((key-recognizer *) => *
               :formals (x)
               :guard t)
              ((key-fixer *) => *
               :formals (key)
               :guard (key-recognizer key))
              ((key-equiv * *) => *
               :formals (key1 key2)
               :guard (and (key-recognizer key1)
                           (key-recognizer key2)))
              ((default-val) => *
               :formals ()
               :guard t)
              ((val-recognizer *) => *
               :formals (x)
               :guard t)
              ((val-fixer *) => *
               :formals (val)
               :guard (val-recognizer val))
              ((val-equiv * *) => *
               :formals (val1 val2)
               :guard (and (val-recognizer val1)
                           (val-recognizer val2))))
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
    (defun key-recognizer (x)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore x))
      t))

  (defthm booleanp-of-key-recognizer
    (booleanp (key-recognizer x))
    :rule-classes :type-prescription)

  (local
    (defun key-fixer (key)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      key))

  (defthm key-recognizer-of-key-fixer
    (key-recognizer (key-fixer key))
    :rule-classes
    ((:forward-chaining :trigger-terms ((key-fixer key)))))

  (defthm key-fixer-when-key-recognizer
    (implies (key-recognizer key)
             (equal (key-fixer key)
                    key)))

  (local
    (defun key-equiv (key1 key2)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (equal (key-fixer key1)
             (key-fixer key2))))

  (defthm key-equiv-rw
    (equal (key-equiv key1 key2)
           (equal (key-fixer key1)
                  (key-fixer key2))))

  (local
    (defun default-val ()
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      nil))

  (local
    (defun val-recognizer (x)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore x))
      t))

  (defthm booleanp-of-val-recognizer
    (booleanp (val-recognizer x))
    :rule-classes :type-prescription)

  (defthm val-recognizer-of-default-val
    (val-recognizer (default-val))
    :rule-classes
    ((:forward-chaining :trigger-terms ((default-val)))))

  (local
    (defun val-fixer (val)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      val))

  (defthm val-recognizer-of-val-fixer
    (val-recognizer (val-fixer val))
    :rule-classes
    ((:forward-chaining :trigger-terms ((val-fixer val)))))

  (defthm val-fixer-when-val-recognizer
    (implies (val-recognizer val)
             (equal (val-fixer val)
                    val)))

  (local
    (defun val-equiv (val1 val2)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (equal (val-fixer val1)
             (val-fixer val2))))

  (defthm val-equiv-rw
    (equal (val-equiv val1 val2)
           (equal (val-fixer val1)
                  (val-fixer val2)))))

(defequiv key-equiv)

(defthm key-equiv-when-key-fixer
  (implies (equal (key-fixer key1)
                  (key-fixer key2))
           (key-equiv key1 key2)))

(defthm key-equiv-when-key-recognizer
  (implies (and (key-recognizer key1)
                (key-recognizer key2))
           (equal (key-equiv key1 key2)
                  (equal key1 key2))))

(defcong key-equiv equal (key-fixer key) 1)

(defthm key-fixer-mod-key-equiv
  (key-equiv (key-fixer key) key))

(defequiv val-equiv)

(defthm val-equiv-when-val-fixer
  (implies (equal (val-fixer val1)
                  (val-fixer val2))
           (val-equiv val1 val2)))

(defthm val-equiv-when-val-recognizer
  (implies (and (val-recognizer val1)
                (val-recognizer val2))
           (equal (val-equiv val1 val2)
                  (equal val1 val2))))

(defcong val-equiv equal (val-fixer val) 1)

(defthm val-fixer-mod-val-equiv
  (val-equiv (val-fixer val) val))

(local
  (in-theory
    (disable key-equiv-rw
             val-equiv-rw)))

(defun keys-recognizer (x)
  (declare (xargs :guard t
                  :type-prescription :none))
  (cond
    ((atom x)
     (null x))
    ((atom (cdr x))
     (and (key-recognizer (car x))
          (null (cdr x))))
    (t
     (and (key-recognizer (car x))
          (<< (car x) (cadr x))
          (keys-recognizer (cdr x))))))

(defthm booleanp-of-keys-recognizer
  (booleanp (keys-recognizer x))
  :rule-classes :type-prescription)

(defthm keys-recognizer-cr
  (implies (keys-recognizer x)
           (true-listp x))
  :rule-classes :compound-recognizer)

(defthm keys-recognizer-def
  (equal (keys-recognizer x)
         (cond
           ((set::emptyp x)
            (set::setp x))
           ((key-recognizer (set::head x))
            (keys-recognizer (set::tail x)))))
  :rule-classes
  ((:definition :corollary (equal (keys-recognizer x)
                                  (cond
                                    ((set::emptyp (double-rewrite x))
                                     (set::setp x))
                                    ((key-recognizer (set::head (double-rewrite x)))
                                     (keys-recognizer (set::tail (double-rewrite x))))))))
  :hints
  (("Goal"
    :in-theory (enable set::setp
                       set::emptyp
                       set::sfix
                       set::head
                       set::tail))))

(local
  (in-theory
    (disable keys-recognizer)))

(defthm keys-recognizer-ind
  t
  :rule-classes
  ((:induction :pattern (keys-recognizer x)
               :scheme (set::cardinality x))))

(defthm setp-when-keys-recognizer
  (implies (keys-recognizer x)
           (set::setp x))
  :rule-classes
  (:rewrite
   :forward-chaining))

(defthm key-recognizer-when-in-keys-recognizer
  (implies (and (keys-recognizer keys)
                (not (key-recognizer key)))
           (not (set::in key keys))))

(defthm keys-recognizer-of-insert
  (equal (keys-recognizer (set::insert a x))
         (and (key-recognizer a)
              (or (set::emptyp x)
                  (keys-recognizer x)))))

(encapsulate (((keys-fixer *) => *
               :formals (keys)
               :guard (keys-recognizer keys))
              ((keys-equiv * *) => *
               :formals (keys1 keys2)
               :guard (and (keys-recognizer keys1)
                           (keys-recognizer keys2))))
  (local
    (defun keys-fixer (keys)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (if (keys-recognizer keys)
          keys
          ())))

  (defthm keys-fixer-rw
    (equal (keys-fixer keys)
           (if (keys-recognizer keys)
               keys
               ())))

  (local
    (defun keys-equiv (keys1 keys2)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (equal (keys-fixer keys1)
             (keys-fixer keys2))))

  (defthm keys-equiv-rw
    (equal (keys-equiv keys1 keys2)
           (equal (keys-fixer keys1)
                  (keys-fixer keys2)))))

(defthm keys-recognizer-of-keys-fixer
  (keys-recognizer (keys-fixer keys))
  :rule-classes
  ((:forward-chaining :trigger-terms ((keys-fixer keys)))))

(defthm keys-fixer-when-keys-recognizer
  (implies (keys-recognizer keys)
           (equal (keys-fixer keys) keys)))

(defthm keys-fixer-when-not-keys-recognizer
  (implies (not (keys-recognizer keys))
           (equal (keys-fixer keys) ())))

(defthm keys-fixer-of-sfix
  (equal (keys-fixer (set::sfix keys))
         (keys-fixer keys)))

(defequiv keys-equiv)

(defrefinement set::sequiv keys-equiv
  :hints
  (("Goal"
    :expand ((keys-recognizer x)))))

(defthm keys-equiv-when-keys-fixer
  (implies (equal (keys-fixer keys1)
                  (keys-fixer keys2))
           (keys-equiv keys1 keys2)))

(defthm keys-equiv-when-keys-recognizer
  (implies (and (keys-recognizer keys1)
                (keys-recognizer keys2))
           (equal (keys-equiv keys1 keys2)
                  (equal keys1 keys2))))

(defcong keys-equiv equal (keys-fixer keys) 1)

(defthm keys-fixer-mod-keys-equiv
  (keys-equiv (keys-fixer keys) keys))

(defthm keys-equiv-when-not-keys-recognizer
  (and (implies (not (keys-recognizer keys))
                (keys-equiv keys ()))
       (implies (not (keys-recognizer keys))
                (keys-equiv () keys)))
  :rule-classes
  ((:forward-chaining :corollary (implies (not (keys-recognizer keys))
                                          (keys-equiv keys ())))
   (:forward-chaining :corollary (implies (not (keys-recognizer keys))
                                          (keys-equiv () keys)))))

(defthm keys-equiv-of-tail
  (implies (and (keys-equiv keys1 keys2)
                (not (set::emptyp keys1))
                (key-recognizer (set::head keys1))
                (not (set::emptyp keys2))
                (key-recognizer (set::head keys2)))
           (keys-equiv (set::tail keys1)
                       (set::tail keys2)))
  :rule-classes
  ((:forward-chaining :trigger-terms ((keys-equiv (set::tail keys1)
                                                  (set::tail keys2))))))

(local
  (in-theory
    (disable keys-fixer-rw
             keys-equiv-rw)))


;;;; Definitions
(defun recognizer (x)
  (declare (xargs :guard t
                  :type-prescription :none))
  (cond
    ((atom x)
     (equal x (name)))
    ((or (atom (car x))
         (not (key-recognizer (caar x)))
         (not (val-recognizer (cdar x))))
     nil)
    ((atom (cdr x))
     (equal (cdr x) (name)))
    (t
     (and (consp (cadr x))
          (<< (caar x) (caadr x))
          (recognizer (cdr x))))))

(defun creator ()
  (declare (xargs :guard t
                  :type-prescription :none))
  (name))

(local
  (in-theory
    (disable (:e creator))))

(defun fixer (table)
  (declare (xargs :guard (recognizer table)
                  :type-prescription :none))
  (if (recognizer table)
      table
      (creator)))

(defun accessor-rec (key table)
  (declare (xargs :guard (recognizer table)
                  :type-prescription :none))
  (cond
    ((atom table)
     (default-val))
    ((<< key (caar table))
     (default-val))
    ((equal key (caar table))
     (cdar table))
    (t
     (accessor-rec key (cdr table)))))

(defun accessor (key table)
  (declare (xargs :guard (and (key-recognizer key)
                              (recognizer table))
                  :type-prescription :none))
  (let ((key (key-fixer key))
        (table (fixer table)))
    (val-fixer (accessor-rec key table))))

(defun updater-rec (key val table)
  (declare (xargs :guard (recognizer table)
                  :type-prescription :none))
  (cond
    ((atom table)
     (cons (cons key val) (name)))
    ((<< key (caar table))
     (cons (cons key val) table))
    ((equal key (caar table))
     (cons (cons key val) (cdr table)))
    (t
     (cons (car table)
           (updater-rec key val (cdr table))))))

(defun updater (key val table)
  (declare (xargs :guard (and (key-recognizer key)
                              (val-recognizer val)
                              (recognizer table))
                  :type-prescription :none))
  (let ((key (key-fixer key))
        (val (val-fixer val))
        (table (fixer table)))
    (fixer (updater-rec key val table))))

(defun boundp-rec (key table)
  (declare (xargs :guard (recognizer table)
                  :type-prescription :none))
  (cond
    ((atom table)
     nil)
    ((<< key (caar table))
     nil)
    ((equal key (caar table))
     t)
    (t
     (boundp-rec key (cdr table)))))

(defun boundp (key table)
  (declare (xargs :guard (and (key-recognizer key)
                              (recognizer table))
                  :type-prescription :none))
  (let ((key (key-fixer key))
        (table (fixer table)))
    (and (boundp-rec key table)
         t)))

(defun getp (key table)
  (declare (xargs :guard (and (key-recognizer key)
                              (recognizer table))
                  :type-prescription :none))
  (let ((val (accessor key table))
        (boundp (boundp key table)))
    (mv val boundp)))

(defun remover-rec (key table)
  (declare (xargs :guard (recognizer table)
                  :type-prescription :none))
  (cond
    ((atom table)
     (name))
    ((<< key (caar table))
     table)
    ((equal key (caar table))
     (cdr table))
    (t
     (cons (car table)
           (remover-rec key (cdr table))))))

(defun remover (key table)
  (declare (xargs :guard (and (key-recognizer key)
                              (recognizer table))
                  :verify-guards nil
                  :type-prescription :none))
  (let ((key (key-fixer key))
        (table (fixer table)))
    (fixer (remover-rec key table))))

(defun count (table)
  (declare (xargs :guard (recognizer table)
                  :type-prescription :none))
  (let ((table (fixer table)))
    (len table)))

(defun keys-rec (table)
  (declare (xargs :guard (recognizer table)
                  :type-prescription :none))
  (if (consp table)
      (cons (caar table)
            (keys-rec (cdr table)))
      ()))

(defun keys (table)
  (declare (xargs :guard (recognizer table)
                  :type-prescription :none
                  :guard-hints
                  (("Goal"
                    :in-theory (e/d (keys-recognizer)
                                    (keys-recognizer-def))))))
  (let ((table (fixer table)))
    (keys-fixer (keys-rec table))))

(defun clear (table)
  (declare (xargs :guard (recognizer table)
                  :type-prescription :none)
           (ignore table))
  (name))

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
                                  (not rehash-threshold)))
                  :type-prescription :none)
           (ignore ht-size
                   rehash-size
                   rehash-threshold
                   table))
  (name))

(defun equiv-rec (keys table1 table2)
  (declare (xargs :guard (and (keys-recognizer keys)
                              (recognizer table1)
                              (recognizer table2))
                  :type-prescription :none))
  (if (or (set::emptyp keys)
          (not (keys-recognizer keys)))
      t
      (let ((key (set::head keys)))
        (and (equal (accessor key table1)
                    (accessor key table2))
             (equiv-rec (set::tail keys) table1 table2)))))

(defun equiv (table1 table2)
  (declare (xargs :guard (and (recognizer table1)
                              (recognizer table2))
                  :type-prescription :none))
  (and (equal (keys table1) (keys table2))
       (equiv-rec (keys table1) table1 table2)))


;;;; Return Types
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

(defthm recognizer-of-creator
  (recognizer (creator))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (creator)) t))
   (:forward-chaining :trigger-terms ((creator)))))

(defthm recognizer-of-fixer
  (recognizer (fixer table))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (fixer table)) t))
   (:forward-chaining :trigger-terms ((fixer table)))))

(local
  (defthm val-recognizer-of-accessor-rec
    (implies (recognizer table)
             (val-recognizer (accessor-rec key table)))))

(defthm val-recognizer-of-accessor
  (val-recognizer (accessor key table))
  :rule-classes
  ((:rewrite :corollary (equal (val-recognizer (accessor key table)) t))
   (:forward-chaining :trigger-terms ((accessor key table)))))

(local
  (defthm recognizer-of-updater-rec
    (implies (and (key-recognizer key)
                  (val-recognizer val)
                  (recognizer table))
             (recognizer (updater-rec key val table)))))

(defthm recognizer-of-updater
  (recognizer (updater key val table))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (updater key val table)) t))
   (:forward-chaining :trigger-terms ((updater key val table)))))

(local
  (defthm booleanp-of-boundp-rec
    (booleanp (boundp-rec key table))
    :rule-classes :type-prescription))

(defthm booleanp-of-boundp
  (booleanp (boundp key table))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (boundp key table)) t))
   (:type-prescription :typed-term (boundp key table))))

(defthm getp-ts
  (and (consp (getp key table))
       (true-listp (getp key table)))
  :rule-classes :type-prescription)

(local
  (defthm recognizer-of-remover-rec
    (implies (recognizer table)
             (recognizer (remover-rec key table)))
    :hints
    (("Goal"
      :induct (recognizer table)))))

(verify-guards remover)

(defthm recognizer-of-remover
  (recognizer (remover key table))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (remover key table)) t))
   (:forward-chaining :trigger-terms ((remover key table)))))

(defthm natp-of-count
  (natp (count table))
  :rule-classes
  ((:rewrite :corollary (equal (natp (count table)) t))
   (:type-prescription :typed-term (count table))))

(local
  (defthm keys-recognizer-of-keys-rec
    (implies (recognizer table)
             (keys-recognizer (keys-rec table)))
    :hints
    (("Goal"
      :in-theory (e/d (keys-recognizer)
                      (keys-recognizer-def))))))

(defthm keys-recognizer-of-keys
  (keys-recognizer (keys table))
  :rule-classes
  ((:rewrite :corollary (equal (keys-recognizer (keys table)) t))
   (:forward-chaining :trigger-terms ((keys table)))))

(defthm emptyp-of-keys
  (equal (set::emptyp (keys table))
         (equiv table (creator))))

(defthm recognizer-of-clear
  (recognizer (clear table))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (clear table)) t))
   (:forward-chaining :trigger-terms ((clear table)))))

(defthm recognizer-of-init
  (recognizer (init ht-size rehash-size rehash-threshold table))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (init ht-size rehash-size rehash-threshold table)) t))
   (:forward-chaining :trigger-terms ((init ht-size rehash-size rehash-threshold table)))))

(defthm booleanp-of-equiv-rec
  (booleanp (equiv-rec keys table1 table2))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (equiv-rec keys table1 table2)) t))
   (:type-prescription :typed-term (equiv-rec keys table1 table2))))

(defthm booleanp-of-equiv
  (booleanp (equiv table1 table2))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (equiv table1 table2)) t))
   (:type-prescription :typed-term (equiv table1 table2))))


;;;; Bad Arguments
(local
  (defthm fixer-bad-arg-1
    (implies (not (recognizer table))
             (equal (fixer table)
                    (creator)))))

(local
  (defthm accessor-bad-arg-1
    (implies (not (key-recognizer key))
             (equal (accessor (key-fixer key) table)
                    (accessor key table)))))

(local
  (defthm accessor-bad-arg-2
    (implies (not (recognizer table))
             (equal (accessor key table)
                    (accessor key (creator))))))

(local
  (defthm updater-bad-arg-1
    (implies (not (key-recognizer key))
             (equal (updater (key-fixer key) val table)
                    (updater key val table)))))

(local
  (defthm updater-bad-arg-2
    (implies (not (val-recognizer val))
             (equal (updater key (val-fixer val) table)
                    (updater key val table)))))

(local
  (defthm updater-bad-arg-3
    (implies (not (recognizer table))
             (equal (updater key val table)
                    (updater key val (creator))))))

(local
  (defthm boundp-bad-arg-1
    (implies (not (key-recognizer key))
             (equal (boundp (key-fixer key) table)
                    (boundp key table)))))

(local
  (defthm boundp-bad-arg-2
    (implies (not (recognizer table))
             (equal (boundp key table)
                    (boundp key (creator))))))

(local
  (defthm remover-bad-arg-1
    (implies (not (key-recognizer key))
             (equal (remover (key-fixer key) table)
                    (remover key table)))))

(local
  (defthm remover-bad-arg-2
    (implies (not (recognizer table))
             (equal (remover key table)
                    (remover key (creator))))))

(local
  (defthm count-bad-arg-1
    (implies (not (recognizer table))
             (equal (count table) 0))))

(local
  (defthm keys-bad-arg-1
    (implies (not (recognizer table))
             (equal (keys table) ()))))

(local
  (defthm clear-bad-arg-1
    (implies (not (recognizer table))
             (equal (clear table)
                    (creator)))))

(local
  (defthm init-bad-arg-4
    (implies (not (recognizer table))
             (equal (init ht-size rehash-size rehash-threshold table)
                    (creator)))))


;;;; KEY-EQUIV and VAL-EQUIV Congruences
(defcong key-equiv equal (accessor key table) 1)

(defcong key-equiv equal (updater key val table) 1)

(defcong val-equiv equal (updater key val table) 2)

(defcong key-equiv equal (boundp key table) 1)

(defcong key-equiv equal (getp key table) 1)

(defcong key-equiv equal (remover key table) 1)

(local
  (defun double-tail-ind (keys1 keys2)
    (declare (xargs :guard (and (keys-recognizer keys1)
                                (keys-recognizer keys2))))
    (if (or (set::emptyp keys1)
            (not (keys-recognizer keys1))
            (set::emptyp keys2)
            (not (keys-recognizer keys2)))
        (list keys1 keys2)
        (double-tail-ind (set::tail keys1)
                         (set::tail keys2)))))

(defcong keys-equiv equal (equiv-rec keys table1 table2) 1
  :hints
  (("Goal"
    :induct (double-tail-ind keys keys-equiv))))


;;;; FIXER
(defthm fixer-when-recognizer
  (implies (recognizer table)
           (equal (fixer table) table)))

(defthm fixer-when-not-recognizer
  (implies (not (recognizer table))
           (equal (fixer table) (creator))))


;;;; Keys
(defthm key-recognizer-when-in-keys
  (implies (not (key-recognizer key))
           (not (set::in key (keys table))))
  :rule-classes
  (:rewrite
   (:forward-chaining :trigger-terms ((set::in key (keys table)))
                      :corollary (implies (set::in key (keys table))
                                          (key-recognizer key)))))

(local
  (defthmd key-recognizer-when-in-keys-split
    (implies (case-split (not (key-recognizer key)))
             (not (set::in key (keys table))))
    :hints
    (("Goal"
      :in-theory (disable keys)))))

(defthm keys-of-creator
  (equal (keys (creator))
         ()))

(defthm keys-of-fixer
  (equal (keys (fixer table))
         (keys table)))

(local
  (defthm keys-rec-of-updater-rec
    (implies (and (key-recognizer key)
                  (val-recognizer val)
                  (recognizer table))
             (equal (keys-rec (updater-rec key val table))
                    (set::insert key (keys-rec table))))
    :hints
    (("Goal"
      :in-theory (enable set::insert
                         set::emptyp
                         set::setp
                         set::sfix
                         set::head
                         set::tail)))))

(defthm keys-of-updater
  (equal (keys (updater key val table))
         (set::insert (key-fixer key) (keys table)))
  :hints
  (("Goal"
    :in-theory (disable updater-rec))))

(defthmd insert-of-keys
  (implies (key-recognizer key)
           (equal (set::insert key (keys table))
                  (keys (updater key :ignore table))))
  :rule-classes
  ((:rewrite :corollary (implies (key-recognizer key)
                                 (equal (set::insert key (keys table))
                                        (keys (updater (double-rewrite key) :ignore table))))))
  :hints
  (("Goal"
    :in-theory (disable keys
                        updater))))

(local
  (encapsulate ()
    (local
      (in-theory
        (enable set::delete
                set::insert
                set::emptyp
                set::setp
                set::sfix
                set::head
                set::tail)))

    (local
      (defthm delete-when-small
        (implies (and (consp (double-rewrite x))
                      (<< a (car (double-rewrite x))))
                 (equal (set::delete a x)
                        (set::sfix x)))))

    (local
      (defthm consp-of-keys-rec
        (equal (consp (keys-rec table))
               (consp (double-rewrite table)))))

    (local
      (defthm car-of-keys-rec
        (implies (consp (double-rewrite table))
                 (equal (car (keys-rec table))
                        (caar (double-rewrite table))))))

    (defthm keys-rec-of-remover-rec
      (implies (and (key-recognizer key)
                    (recognizer table))
               (equal (keys-rec (remover-rec key table))
                      (set::delete key (keys-rec table))))
      :hints
      (("Goal"
        :induct (recognizer table))))))

(defthm keys-of-remover
  (equal (keys (remover key table))
         (set::delete (key-fixer key) (keys table)))
  :hints
  (("Goal"
    :in-theory (disable remover-rec))))

(defthmd delete-of-keys
  (implies (key-recognizer key)
           (equal (set::delete key (keys table))
                  (keys (remover key table))))
  :rule-classes
  ((:rewrite :corollary (implies (key-recognizer key)
                                 (equal (set::delete key (keys table))
                                        (keys (remover (double-rewrite key)
                                                       table))))))
  :hints
  (("Goal"
    :in-theory (disable keys
                        remover))))


;;;; Vals
(defthm accessor-unbound
  (implies (not (boundp key table))
           (equal (accessor key table)
                  (default-val))))

(defthm accessor-of-creator
  (equal (accessor key (creator))
         (default-val)))

(local
  (defthm accessor-rec-of-updater-rec
    (implies (and (key-recognizer key1)
                  (key-recognizer key2)
                  (val-recognizer val))
             (equal (accessor-rec key1 (updater-rec key2 val table))
                    (if (equal key1 key2)
                        val
                        (accessor-rec key1 table))))))

(defthm accessor-of-updater
  (equal (accessor key1 (updater key2 val table))
         (if (key-equiv key1 key2)
             (val-fixer val)
             (accessor key1 table)))
  :hints
  (("Goal"
    :in-theory (disable accessor-rec
                        updater-rec))))

(local
  (defthm accessor-rec-of-remover-rec
    (implies (and (key-recognizer key1)
                  (key-recognizer key2)
                  (recognizer table))
             (equal (accessor-rec key1 (remover-rec key2 table))
                    (if (equal key1 key2)
                        (default-val)
                        (accessor-rec key1 table))))))

(defthm accessor-of-remover
  (equal (accessor key1 (remover key2 table))
         (if (key-equiv key1 key2)
             (default-val)
             (accessor key1 table)))
  :hints
  (("Goal"
    :in-theory (disable accessor-rec
                        remover-rec))))

(defthm remover-unbound
  (implies (not (boundp key table))
           (equal (remover key table)
                  (fixer table))))


;;;; Reductions
(local
  (defthm boundp-rec-rw-keys-rec
    (implies (and (key-recognizer key)
                  (recognizer table))
             (equal (boundp-rec key table)
                    (set::in key (keys-rec table))))
    :hints
    (("Goal"
      :in-theory (enable set::in
                         set::setp
                         set::emptyp
                         set::head
                         set::tail)))))

(defthm boundp-rw
  (equal (boundp key table)
         (set::in (key-fixer key) (keys table)))
  :hints
  (("Goal"
    :in-theory (disable keys-rec))))

(defthmd in-of-keys
  (implies (key-recognizer key)
           (equal (set::in key (keys table))
                  (boundp key table)))
  :rule-classes
  ((:rewrite :corollary (implies (key-recognizer key)
                                 (equal (set::in key (keys table))
                                        (boundp (double-rewrite key)
                                                table)))))
  :hints
  (("Goal"
    :in-theory (disable keys
                        boundp))))

(defthm getp-rw
  (equal (getp key table)
         (mv (accessor key table)
             (boundp key table))))

(encapsulate ()
  (local
    (defthm count-when-recognizer
      (implies (recognizer table)
               (equal (count table)
                      (len (double-rewrite table))))))

  (local
    (defthm cardinality-when-setp
      (implies (set::setp set)
               (equal (set::cardinality set)
                      (len (double-rewrite set))))
      :hints
      (("Goal"
        :in-theory (enable set::cardinality
                           set::emptyp
                           set::head
                           set::tail
                           set::setp)))))

  (defthm count-rw-keys
    (equal (count table)
           (set::cardinality (keys table)))))

(defthmd cardinality-of-keys
  (equal (set::cardinality (keys table))
         (count table))
  :hints
  (("Goal"
    :in-theory (disable keys
                        count))))

(defthm clear-rw
  (equal (clear table)
         (creator)))

(defthm init-rw
  (equal (init ht-size rehash-size rehash-threshold table)
         (creator)))


;;;; EQUIV-REC
(defun equiv-rec-induction (keys table1 table2)
  (declare (xargs :guard (keys-recognizer keys)))
  (cond
    ((set::emptyp keys)
     (list keys table1 table2))
    ((keys-recognizer keys)
     (equiv-rec-induction (set::tail keys) table1 table2))))

(defthm equiv-rec-ind
  t
  :rule-classes
  ((:induction :pattern (equiv-rec keys table1 table2)
               :scheme (equiv-rec-induction keys table1 table2))))

(local
  (in-theory
    (disable (:i equiv-rec))))

(local
  (defthm equiv-rec-of-keys-fixer-1
    (equal (equiv-rec (keys-fixer keys) table1 table2)
           (equiv-rec keys table1 table2))))

(local
  (defthm equiv-rec-of-fixer-2
    (equal (equiv-rec keys (fixer table1) table2)
           (equiv-rec keys table1 table2))))

(local
  (defthm equiv-rec-of-fixer-3
    (equal (equiv-rec keys table1 (fixer table2))
           (equiv-rec keys table1 table2))))

(defthm equiv-rec-reflexive
  (equiv-rec keys x x))

(defthmd equiv-rec-symmetric
  (equal (equiv-rec keys x y)
         (equiv-rec keys y x))
  :rule-classes
  ((:rewrite :loop-stopper ((x y equiv-rec)))))

(defthm equiv-rec-transitive
  (implies (and (equiv-rec keys x y)
                (equiv-rec keys y z))
           (equiv-rec keys x z))
  :rule-classes ())

(encapsulate ()
  (local
    (defthm equiv-rec-of-insert-lemma
      (implies (and (key-recognizer key)
                    (keys-recognizer keys))
               (equal (equiv-rec (set::insert key keys) table1 table2)
                      (and (val-equiv (accessor (double-rewrite key) table1)
                                      (accessor (double-rewrite key) table2))
                           (equiv-rec (double-rewrite keys) table1 table2))))
      :hints
      (("Goal"
        :induct (set::insert key keys)
        :in-theory (disable accessor)))))

  (defthm equiv-rec-of-insert
    (equal (equiv-rec (set::insert key keys) table1 table2)
           (cond
             ((not (key-recognizer key))
              t)
             ((set::emptyp keys)
              (val-equiv (accessor key table1)
                         (accessor key table2)))
             ((keys-recognizer keys)
              (and (val-equiv (accessor key table1)
                              (accessor key table2))
                   (equiv-rec keys table1 table2)))
             (t t)))
    :rule-classes
    ((:rewrite :corollary (equal (equiv-rec (set::insert key keys) table1 table2)
                                 (cond
                                   ((not (key-recognizer key))
                                    t)
                                   ((set::emptyp keys)
                                    (equal (accessor (double-rewrite key)
                                                     table1)
                                           (accessor (double-rewrite key)
                                                     table2)))
                                   ((keys-recognizer keys)
                                    (and (equal (accessor (double-rewrite key)
                                                          table1)
                                                (accessor (double-rewrite key)
                                                          table2))
                                         (equiv-rec (double-rewrite keys)
                                                    table1 table2)))
                                   (t t)))))
    :hints
    (("Goal"
      :do-not-induct t
      :cases ((and (key-recognizer key)
                   (keys-recognizer keys)))
      :in-theory (disable keys-recognizer-def
                          accessor)))))

(encapsulate ()
  (local
    (defun equiv-rec/shim (keys table1 table2)
      (declare (xargs :guard (and (recognizer table1)
                                  (recognizer table2))))
      (if (atom keys)
          t
          (and (equal (accessor-rec (car keys) table1)
                      (accessor-rec (car keys) table2))
               (equiv-rec/shim (cdr keys) table1 table2)))))

  (local
    (defthm keys-rec-iff-not-equal-name
      (implies (recognizer table)
               (iff (keys-rec table)
                    (and (not (equal (name) table))
                         (consp (double-rewrite table)))))))

  (local
    (defthm equiv-rec/shim-when-consp
      (implies (consp (double-rewrite list))
               (equal (equiv-rec/shim list table1 table2)
                      (and (equal (accessor-rec (car (double-rewrite list)) table1)
                                  (accessor-rec (car (double-rewrite list)) table2))
                           (equiv-rec/shim (cdr list) table1 table2))))))

  (local
    (defthm cdr-of-keys-rec
      (implies (recognizer x)
               (equal (cdr (keys-rec x))
                      (keys-rec (cdr x))))))

  (local
    (defthm len-of-keys-rec
      (equal (len (keys-rec x))
             (len x))
      :rule-classes ()))

  (local
    (defthm equiv-rec/shim-when-same-car
      (implies (and (recognizer x)
                    (recognizer y)
                    (equal (car (double-rewrite x))
                           (car (double-rewrite y))))
               (equal (equiv-rec/shim keys (cdr x) (cdr y))
                      (equiv-rec/shim keys x y)))))

  (local
    (defun subgoal-8-ind (table1 table2)
      (declare (xargs :guard t))
      (if (or (atom table1)
              (atom table2))
          (list table1 table2)
          (subgoal-8-ind (cdr table1) (cdr table2)))))

  (local
    (defthm subgoal-8/shim
      (implies (and (recognizer table1)
                    (not (equal table1 table2))
                    (recognizer table2)
                    (equal (keys-rec table1)
                           (keys-rec table2)))
               (not (equiv-rec/shim (keys-rec table1)
                                    table1 table2)))
      :hints
      (("Goal"
        :cases ((equal (len table1)
                       (len table2))))
       ("Subgoal 2"
        :use ((:instance len-of-keys-rec
                         (x table1))
              (:instance len-of-keys-rec
                         (x table2))))
       ("Subgoal 1"
        :induct (subgoal-8-ind table1 table2)))))

  (local
    (defthm equiv-rec/shim-rw
      (implies (and (keys-recognizer keys)
                    (recognizer table1)
                    (recognizer table2))
               (equal (equiv-rec keys table1 table2)
                      (equiv-rec/shim keys table1 table2)))
      :hints
      (("Goal"
        :in-theory (e/d (set::emptyp
                         set::setp
                         set::head
                         set::tail
                         keys-recognizer)
                        (keys-recognizer-def))))))

  (local
    (defthm subgoal-8
      (implies (and (recognizer table1)
                    (not (equal table1 table2))
                    (recognizer table2)
                    (equal (keys-rec table1)
                           (keys-rec table2)))
               (not (equiv-rec (keys-rec table1)
                               table1 table2)))
      :hints
      (("Goal"
        :in-theory (disable recognizer
                            keys-rec
                            equiv-rec/shim)))))

  (local
    (in-theory
      (disable equiv-rec/shim-rw)))

  (defthmd table-equality
    (implies (or (recognizer table1)
                 (recognizer table2))
             (equal (equal table1 table2)
                    (and (recognizer table1)
                         (recognizer table2)
                         (equal (keys table1)
                                (keys table2))
                         (equiv-rec (keys table1) table1 table2))))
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
             boundp
             getp
             remover
             count
             keys
             clear
             init)))


;;;; EQUIV
(defequiv equiv
  :hints
  (("Goal"
    :in-theory (enable equiv-rec-symmetric)
    :use ((:instance equiv-rec-transitive
                     (keys (keys x)))))))

(defthm equiv-def
  (equal (equiv table1 table2)
         (equal (fixer table1) (fixer table2)))
  :rule-classes :definition
  :hints
  (("Goal"
    :in-theory (enable table-equality))))

(local
  (in-theory
    (disable equiv)))

(defthm equiv-when-equal-fixer
  (implies (equal (fixer table1) (fixer table2))
           (equiv table1 table2)))

(defthm equiv-when-recognizer
  (implies (and (recognizer table1)
                (recognizer table2))
           (equal (equiv table1 table2)
                  (equal table1 table2))))

(local
  (in-theory
    (disable equiv-def)))


;;;; EQUIV Congruences
(defcong equiv equal (fixer table) 1
  :hints
  (("Goal"
    :in-theory (enable equiv-def))))

(defthm fixer-mod-equiv
  (equiv (fixer table) table))

(defcong equiv equal (accessor key table) 2
  :hints
  (("Goal"
    :in-theory (enable accessor))))

(defcong equiv equal (updater key val table) 3
  :hints
  (("Goal"
    :in-theory (enable updater))))

(defcong equiv equal (keys table) 1
  :hints
  (("Goal"
    :in-theory (enable keys))))

(defcong equiv equal (boundp key table) 2)

(defcong equiv equal (getp key table) 2)

(defcong equiv equal (remover key table) 2
  :hints
  (("Goal"
    :in-theory (enable remover))))

(defcong equiv equal (count table) 1)

(defcong equiv equal (clear table) 1)

(defcong equiv equal (init ht-size rehash-size rehash-threshold table) 4)

(defcong equiv equal (equiv-rec keys table1 table2) 2)

(defcong equiv equal (equiv-rec keys table1 table2) 3)

(local
  (in-theory
    (disable equiv-def)))


;;;; Composition Theorems
(local
  (defthm updater-of-accessor-lemma
    (implies (set::in (key-fixer key)
                      (keys table))
             (equiv-rec keys
                        (updater key (accessor key table)
                                 table)
                        table))))

(defthm updater-of-accessor
  (implies (boundp key table)
           (equal (updater key (accessor key table) table)
                  (fixer table)))
  :hints
  (("Goal"
    :in-theory (enable table-equality))))

(local
  (defthmd updater-of-accessor-split
    (implies (case-split (boundp key table))
             (equal (updater key (accessor key table) table)
                    (fixer table)))))

(local
  (defthm updater-of-updater-same-lemma
    (implies (key-equiv key1 key2)
             (equiv-rec keys
                        (updater key1
                                 val1 (updater key2 val2 table))
                        (updater key1 val1 table)))))

(defthm updater-of-updater-same
  (implies (key-equiv key1 key2)
           (equal (updater key1 val1 (updater key2 val2 table))
                  (updater key1 val1 table)))
  :hints
  (("Goal"
    :in-theory (enable table-equality))))

(local
  (defthmd updater-of-updater-same-split
    (implies (case-split (key-equiv key1 key2))
             (equal (updater key1 val1 (updater key2 val2 table))
                    (updater key1 val1 table)))))

(local
  (defthm updater-of-updater-diff-lemma
    (implies (not (key-equiv key1 key2))
             (equiv-rec keys
                        (updater key1
                                 val1 (updater key2 val2 table))
                        (updater key2
                                 val2 (updater key1 val1 table))))))

(defthm updater-of-updater-diff
  (implies (not (key-equiv key1 key2))
           (equal (updater key1 val1 (updater key2 val2 table))
                  (updater key2 val2 (updater key1 val1 table))))
  :rule-classes
  ((:rewrite :loop-stopper ((key1 key2 updater))))
  :hints
  (("Goal"
    :in-theory (enable table-equality))))

(local
  (defthm remover-of-remover-same-lemma
    (implies (key-equiv key1 key2)
             (equiv-rec keys
                        (remover key2 table)
                        (remover key1 table)))))

(defthm remover-of-remover-same
  (implies (key-equiv key1 key2)
           (equal (remover key1 (remover key2 table))
                  (remover key1 table))))

(local
  (defthm remover-of-remover-diff-lemma
    (implies (not (key-equiv key1 key2))
             (equiv-rec keys
                        (remover key1 (remover key2 table))
                        (remover key2 (remover key1 table))))))

(defthm remover-of-remover-diff
  (implies (not (key-equiv key1 key2))
           (equal (remover key1 (remover key2 table))
                  (remover key2 (remover key1 table))))
  :rule-classes
  ((:rewrite :loop-stopper ((key1 key2 remover))))
  :hints
  (("Goal"
    :in-theory (enable table-equality))))

(local
  (defthm updater-of-remover-lemma
    (implies (key-equiv key1 key2)
             (equiv-rec keys
                        (updater key1 val (remover key2 table))
                        (updater key1 val table)))))

(defthm updater-of-remover
  (implies (key-equiv key1 key2)
           (equal (updater key1 val (remover key2 table))
                  (updater key1 val table)))
  :hints
  (("Goal"
    :in-theory (enable table-equality))))

(local
  (defthm remover-of-updater-lemma
    (implies (key-equiv key1 key2)
             (equiv-rec keys
                        (remover key1 (updater key2 val table))
                        (remover key1 table)))))

(defthm remover-of-updater
  (implies (key-equiv key1 key2)
           (equal (remover key1 (updater key2 val table))
                  (remover key1 table)))
  :hints
  (("Goal"
    :in-theory (enable table-equality))))


;;;; Extensionality
(defun-sk table-same-elements (table1 table2)
  (declare (xargs :guard (and (recognizer table1)
                              (recognizer table2))
                  :type-prescription :none))
  (forall key
    (non-exec
      (equal (accessor key table1)
             (accessor key table2))))
  :rewrite :direct
  :skolem-name table-key)

(defthm booleanp-of-table-same-elements
  (booleanp (table-same-elements table1 table2))
  :rule-classes :type-prescription)

(local
  (in-theory
    (disable table-same-elements
             table-same-elements-necc)))

(encapsulate ()
  (local
    (defthm table-same-elements-reflexive
      (table-same-elements x x)
      :hints
      (("Goal"
        :expand ((table-same-elements x x))))))

  (local
    (defthm table-same-elements-symmetric
      (implies (table-same-elements x y)
               (table-same-elements y x))
      :hints
      (("Goal"
        :in-theory (enable table-same-elements-necc)
        :expand ((table-same-elements y x))))))

  (local
    (defthm table-same-elements-transitive
      (implies (and (table-same-elements x y)
                    (table-same-elements y z))
               (table-same-elements x z))
      :rule-classes ()
      :hints
      (("Goal"
        :in-theory (enable table-same-elements-necc)
        :expand ((table-same-elements x z))))))

  (defequiv table-same-elements
    :hints
    (("Goal"
      :use table-same-elements-transitive))))

(defrefinement equiv table-same-elements
  :hints
  (("Goal"
    :expand ((table-same-elements x y)))))

(encapsulate ()
  (local
    (defthm %table-extensionality-lemma-2
      (implies (and (recognizer table1)
                    (recognizer table2)
                    (equal (keys table1)
                           (keys table2))
                    (table-same-elements table1 table2))
               (equiv-rec keys
                          table1 table2))
      :rule-classes ()
      :hints
      (("Subgoal *1/2"
        :use ((:instance table-same-elements-necc
                         (key (set::head keys))))))))

  (local
    (defthm %table-extensionality-lemma-1
      (implies (and (recognizer table1)
                    (recognizer table2)
                    (equal (keys table1)
                           (keys table2))
                    (equiv-rec (keys table1)
                               table1 table2))
               (table-same-elements table1 table2))
      :rule-classes ()
      :hints
      (("Goal"
        :in-theory (disable equiv-def)
        :use equiv
        :expand ((table-same-elements table1 table2))))))

  (local
    (defthm %table-extensionality-lemma-0
      (implies (and (recognizer table1)
                    (recognizer table2)
                    (equal (keys table1)
                           (keys table2)))
               (iff (equiv-rec (keys table1)
                               table1 table2)
                    (table-same-elements  table1 table2)))
      :rule-classes ()
      :hints
      (("Subgoal 2"
        :use ((:instance %table-extensionality-lemma-2
                         (keys (keys table1)))))
       ("Subgoal 1"
        :use %table-extensionality-lemma-1))))

  (defthmd table-extensionality
    (implies (and (recognizer table1)
                  (recognizer table2))
             (equal (equal table1 table2)
                    (and (keys-equiv (keys table1) (keys table2))
                         (let ((key (table-key table1 table2)))
                           (val-equiv (accessor key table1)
                                      (accessor key table2))))))
    :rule-classes
    ((:rewrite :corollary
               (implies (or (recognizer table1)
                            (recognizer table2))
                        (equal (equal table1 table2)
                               (and (recognizer table1)
                                    (recognizer table2)
                                    (equal (keys (double-rewrite table1))
                                           (keys (double-rewrite table2)))
                                    (let ((key (table-key table1 table2)))
                                      (equal (accessor key table1)
                                             (accessor key table2))))))))
    :hints
    (("Goal"
      :do-not-induct t
      :in-theory (enable table-same-elements
                         table-equality)
      :use %table-extensionality-lemma-0))))


;;;; Val Copy
(encapsulate (((val-copy * *) => *
               :formals (val1 val2)
               :guard (and (val-recognizer val1)
                           (val-recognizer val2))))
  (local
    (defun val-copy (val1 val2)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore val1))
      (val-fixer val2)))

  (local
    (defcong val-equiv equal (val-copy val1 val2) 1))

  (local
    (defcong val-equiv equal (val-copy val1 val2) 2))

  (defthm val-copy-rw
    (equal (val-copy val1 val2)
           (val-fixer val2))))

(defcong val-equiv equal (val-copy val1 val2) 1)

(defcong val-equiv equal (val-copy val1 val2) 2)


;;;; `COPY-REC'
(defun copy-rec (keys table1 table2)
  (declare (xargs :guard (and (keys-recognizer keys)
                              (recognizer table1)
                              (recognizer table2))
                  :type-prescription :none))
  (if (or (set::emptyp keys)
          (not (keys-recognizer keys)))
      (fixer table1)
      (let* ((key (set::head keys))
             (val1 (accessor key table1))
             (val2 (accessor key table2))
             (val1 (val-copy val1 val2))
             (table1 (updater key val1 table1))
             (table2 (updater key val2 table2)))
        (copy-rec (set::tail keys) table1 table2))))

(local
  (defthm recognizer-of-copy-rec
    (recognizer (copy-rec keys table1 table2))
    :rule-classes
    ((:forward-chaining :trigger-terms ((copy-rec keys table1 table2))))))

(local
  (defcong keys-equiv equal (copy-rec keys table1 table2) 1
    :hints
    (("Goal"
      :induct (double-tail-ind keys keys-equiv)))))

(local
  (defcong equiv equal (copy-rec keys table1 table2) 2))

(local
  (defcong equiv equal (copy-rec keys table1 table2) 3))

(local
  (defthm copy-rec-of-updater-2
    (equal (copy-rec keys (updater key val table1) table2)
           (if (set::in (key-fixer key) (keys-fixer keys))
               (copy-rec keys table1 table2)
               (updater key val (copy-rec keys table1 table2))))
    :hints
    (("Goal"
      :in-theory (enable updater-of-updater-same-split)))))

(local
  (encapsulate ()
    (local
      (defthm keys-copy-rec-subset-union-lemma
        (implies (and (keys-recognizer keys)
                      (not (or (set::in key keys)
                               (set::in key (keys table1)))))
                 (not (set::in key (keys (copy-rec keys table1 table2)))))))

    (local
      (defthm keys-copy-rec-subset-union
        (implies (keys-recognizer keys)
                 (set::subset (keys (copy-rec keys table1 table2))
                              (set::union keys (keys table1))))
        :hints
        (("Goal"
          :in-theory (enable set::pick-a-point-subset-strategy)))))

    (local
      (defthm keys-union-subset-keys-copy-rec-lemma-2
        (implies (and (keys-recognizer keys)
                      (set::in key (keys table1)))
                 (set::in key (keys (copy-rec keys table1 table2))))))

    (local
      (defthm keys-union-subset-keys-copy-rec-lemma-1
        (implies (and (keys-recognizer keys)
                      (set::in key keys))
                 (set::in key (keys (copy-rec keys table1 table2))))))

    (local
      (defthm keys-union-subset-keys-copy-rec
        (implies (keys-recognizer keys)
                 (set::subset (set::union keys (keys table1))
                              (keys (copy-rec keys table1 table2))))
        :hints
        (("Goal"
          :in-theory (enable set::pick-a-point-subset-strategy)))))

    (local
      (defthm keys-of-copy-rec-lemma
        (implies (keys-recognizer keys)
                 (equal (keys (copy-rec keys table1 table2))
                        (set::union keys (keys table1))))
        :rule-classes ()
        :hints
        (("Goal"
          :in-theory (enable set::double-containment)))))

    (defthm keys-of-copy-rec
      (equal (keys (copy-rec keys table1 table2))
             (set::union (keys-fixer keys) (keys table1)))
      :hints
      (("Goal"
        :use ((:instance keys-of-copy-rec-lemma
                         (keys (keys-fixer keys)))))))))

(local
  (defthm accessor-of-copy-rec
    (equal (accessor key (copy-rec keys table1 table2))
           (cond
             ((set::in (key-fixer key) (keys-fixer keys))
              (accessor key table2))
             ((set::in (key-fixer key) (keys table1))
              (accessor key table1))
             (t
              (default-val))))
    :hints
    (("Goal"))))

(local
  (in-theory
    (disable copy-rec)))


;;;; `COPY'
(defun copy (table1 table2)
  (declare (xargs :guard (and (recognizer table1)
                              (recognizer table2))
                  :type-prescription :none))
  (let* ((keys2 (keys table2))
         (count (count table2))
         (table1 (init count nil nil table1)))
    (copy-rec keys2 table1 table2)))

(defthm recognizer-of-copy
  (recognizer (copy table1 table2))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (copy table1 table2)) t))
   (:forward-chaining :trigger-terms ((copy table1 table2)))))

(defcong equiv equal (copy table1 table2) 1)

(defcong equiv equal (copy table1 table2) 2)

(encapsulate ()
  (local
    (defthm copy-rw-lemma
      (equiv-rec keys
                 (copy-rec (keys table2)
                           (creator)
                           table2)
                 table2)))

  (local
    (in-theory
      (enable table-extensionality)))

  (defthm copy-rw
    (equal (copy table1 table2)
           (fixer table2))))

(local
  (in-theory
    (disable copy)))


;;;; Val Export
(encapsulate (((val-export-p *) => *
               :formals (x)
               :guard t)
              ((val-export *) => *
               :formals (val)
               :guard (val-recognizer val))
              ((val-import * *) => *
               :formals (export val)
               :guard (and (val-export-p export)
                           (val-recognizer val))))
  (local
    (defun val-export-p (x)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (val-recognizer x)))

  (defthm booleanp-of-val-export-p
    (booleanp (val-export-p x))
    :rule-classes :type-prescription)

  (local
    (defun val-export (val)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      (val-fixer val)))

  (defthm val-export-p-of-val-export
    (val-export-p (val-export val))
    :rule-classes
    ((:forward-chaining :trigger-terms ((val-export val)))))

  (defcong val-equiv equal (val-export val) 1)

  (local
    (defun val-import (export val)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore val))
      (val-fixer export)))

  (defthm val-recognizer-of-val-import
    (val-recognizer (val-import export val))
    :rule-classes
    ((:forward-chaining :trigger-terms ((val-import export val)))))

  (defcong val-equiv equal (val-import export val) 2)

  (defthm val-import-ignores-2
    (equal (val-import export val)
           (val-import export :ignore))
    :rule-classes
    ((:rewrite :corollary (implies (syntaxp (not (equal val '':ignore)))
                                   (equal (val-import export val)
                                          (val-import export :ignore))))))

  (defthm val-export-of-val-import
    (implies (val-export-p export)
             (equal (val-export (val-import export val))
                    export)))

  (defthm val-import-of-val-export
    (equal (val-import (val-export val1) val2)
           (val-fixer val1))))


;;;; `EXPORTP-REC'
(defun exportp-rec (x)
  (declare (xargs :guard t
                  :type-prescription :none))
  (cond
    ((atom x)
     (null x))
    ((or (atom (car x))
         (not (key-recognizer (caar x)))
         (not (val-export-p (cdar x))))
     nil)
    ((atom (cdr x))
     (null (cdr x)))
    (t
     (and (consp (cadr x))
          (<< (caar x) (caadr x))
          (exportp-rec (cdr x))))))

(defthm exportp-rec-tp
  (booleanp (exportp-rec x))
  :rule-classes
  ((:rewrite :corollary (equal (booleanp (exportp-rec x)) t))
   (:type-prescription :typed-term (exportp-rec x))))

(defthm exportp-rec-cr
  (implies (exportp-rec x)
           (true-listp x))
  :rule-classes :compound-recognizer)

(local
  (defun-sk all-keys-recognized (x)
    (declare (xargs :guard t
                    :verify-guards nil))
    (forall key
      (implies (omap::assoc key x)
               (key-recognizer key)))))

(local
  (defthm all-keys-recognized-nil
    (all-keys-recognized ())))

(local
  (defun-sk all-vals-exports (x)
    (declare (xargs :guard t
                    :verify-guards nil))
    (forall key
      (implies (omap::assoc key x)
               (val-export-p (cdr (omap::assoc key x)))))))

(local
  (defthm all-vals-exports-nil
    (all-vals-exports ())))

(local
  (in-theory
    (disable all-keys-recognized
             all-keys-recognized-necc
             all-vals-exports
             all-vals-exports-necc)))

(local
  (defthm all-keys-recognized-of-tail
    (implies (and (omap::mapp x)
                  (all-keys-recognized x))
             (all-keys-recognized (omap::tail x)))
    :hints
    (("Goal"
      :use ((:instance all-keys-recognized-necc
                       (key (all-keys-recognized-witness (omap::tail x)))))
      :expand ((all-keys-recognized (omap::tail x))))
     ("Subgoal 2"
      :expand ((omap::assoc (all-keys-recognized-witness (omap::tail x))
                            x))))))

(local
  (defthm all-vals-exports-of-tail
    (implies (and (omap::mapp x)
                  (all-vals-exports x))
             (all-vals-exports (omap::tail x)))
    :hints
    (("Goal"
      :use ((:instance all-vals-exports-necc
                       (key (all-vals-exports-witness (omap::tail x)))))
      :expand ((all-vals-exports (omap::tail x))))
     ("Subgoal 2"
      :expand ((omap::assoc (all-vals-exports-witness (omap::tail x))
                            x))))))

(local
  (defthm all-keys-recognized-of-update
    (implies (and (all-keys-recognized m)
                  (key-recognizer k))
             (all-keys-recognized (omap::update k v m)))
    :hints
    (("Goal"
      :do-not-induct t
      :expand ((all-keys-recognized (omap::update k v m))))
     ("Subgoal 1"
      :use ((:instance all-keys-recognized-necc
                       (x m)
                       (key (all-keys-recognized-witness (omap::update k v m)))))))))

(local
  (defthm all-vals-exports-of-update
    (implies (and (all-vals-exports m)
                  (val-export-p v))
             (all-vals-exports (omap::update k v m)))
    :hints
    (("Goal"
      :do-not-induct t
      :expand ((all-vals-exports (omap::update k v m))))
     ("Subgoal 1"
      :use ((:instance all-vals-exports-necc
                       (x m)
                       (key (all-vals-exports-witness (omap::update k v m)))))))))

(local
  (encapsulate ()
    (local
      (in-theory
        (enable omap::mapp
                omap::emptyp
                omap::mfix
                omap::head
                omap::tail
                omap::assoc)))

    (local
      (defthm exportp-rec-as-omap-lemma-1
        (implies (exportp-rec x)
                 (and (omap::mapp x)
                      (all-keys-recognized x)
                      (all-vals-exports x)))
        :hints
        (("Goal"
          :induct (exportp-rec x))
         ("Subgoal *1/4.2"
          :use ((:instance all-keys-recognized-necc
                           (key (all-keys-recognized-witness x))
                           (x (cdr x))))
          :expand ((all-keys-recognized x)))
         ("Subgoal *1/4.1"
          :use ((:instance all-vals-exports-necc
                           (key (all-vals-exports-witness x))
                           (x (cdr x))))
          :expand ((all-vals-exports x)))
         ("Subgoal *1/3.2"
          :in-theory (enable all-keys-recognized))
         ("Subgoal *1/3.1"
          :in-theory (enable all-vals-exports)))))

    (local
      (defthm all-keys-recognized-of-cdr
        (implies (and (omap::mapp x)
                      (all-keys-recognized x))
                 (all-keys-recognized (cdr x)))
        :hints
        (("Goal"
          :do-not-induct t
          :in-theory (disable all-keys-recognized-of-tail)
          :use all-keys-recognized-of-tail))))

    (local
      (defthm all-vals-exports-of-cdr
        (implies (and (omap::mapp x)
                      (all-vals-exports x))
                 (all-vals-exports (cdr x)))
        :hints
        (("Goal"
          :do-not-induct t
          :in-theory (disable all-vals-exports-of-tail)
          :use all-vals-exports-of-tail))))

    (local
      (defthm key-recognizer-when-all-keys-recognized
        (implies (and (consp x)
                      (omap::mapp x)
                      (all-keys-recognized x))
                 (key-recognizer (car (car x))))
        :hints
        (("Goal"
          :use ((:instance all-keys-recognized-necc
                           (key (car (car x)))))))))

    (local
      (defthm val-export-p-when-all-vals-exports
        (implies (and (consp x)
                      (omap::mapp x)
                      (all-vals-exports x))
                 (val-export-p (cdr (car x))))
        :hints
        (("Goal"
          :use ((:instance all-vals-exports-necc
                           (key (car (car x)))))))))

    (local
      (defthm exportp-rec-as-omap-lemma-2
        (implies (and (omap::mapp x)
                      (all-keys-recognized x)
                      (all-vals-exports x))
                 (exportp-rec x))
        :hints
        (("Goal"
          :induct (exportp-rec x)))))

    (defthm exportp-rec-as-omap
      (equal (exportp-rec x)
             (and (omap::mapp x)
                  (all-keys-recognized x)
                  (all-vals-exports x)))
      :rule-classes :definition
      :hints
      (("Goal"
        :use ((:instance (:theorem (iff (exportp-rec x)
                                        (and (omap::mapp x)
                                             (all-keys-recognized x)
                                             (all-vals-exports x)))))))))))

(defthm mapp-when-exportp-rec
  (implies (exportp-rec x)
           (omap::mapp x)))

(local
  (in-theory
    (disable exportp-rec)))

(defthm assoc-when-exportp-rec
  (implies (exportp-rec x)
           (iff (omap::assoc key x)
                (let ((pair (omap::assoc key x)))
                  (and (consp pair)
                       (key-recognizer key)
                       (val-export-p (cdr pair))))))
  :rule-classes
  ((:rewrite :corollary (implies (and (exportp-rec x)
                                      (or (not (key-recognizer key))
                                          (not (val-export-p (cdr (omap::assoc key x))))))
                                 (not (omap::assoc key x)))))
  :hints
  (("Subgoal 2"
    :use ((:instance all-keys-recognized-necc)))
   ("Subgoal 1"
    :use ((:instance all-vals-exports-necc)))))

(encapsulate ()
  (local
    (defthm key-recognizer-of-head-0
      (implies (and (exportp-rec x)
                    (not (omap::emptyp x)))
               (key-recognizer (mv-nth 0 (omap::head x))))
      :hints
      (("Goal"
        :in-theory (disable assoc-when-exportp-rec)
        :use ((:instance assoc-when-exportp-rec
                         (key (mv-nth 0 (omap::head x)))))))))

  (defthm keys-recognizer-of-keys/omap
    (implies (exportp-rec x)
             (keys-recognizer (omap::keys x)))
    :hints
    (("Goal"
      :in-theory (enable omap::keys)))))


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
(defun export-acc (keys acc table)
  ;; TODO: Define a performant executable counterpart for this function
  (declare (xargs :guard (and (keys-recognizer keys)
                              (exportp-rec acc)
                              (recognizer table))
                  :type-prescription :none))
  (if (or (set::emptyp keys)
          (not (keys-recognizer keys)))
      (omap::mfix acc)
      (let* ((key (set::head keys))
             (val (accessor key table))
             (val-export (val-export val)))
        (export-acc (set::tail keys)
                    (omap::update key val-export acc)
                    table))))

(defthm export-acc-tp
  (true-listp (export-acc keys acc table))
  :rule-classes
  ((:rewrite :corollary (equal (true-listp (export-acc keys acc table)) t))
   (:type-prescription :typed-term (export-acc keys acc table))))

(defcong keys-equiv equal (export-acc keys acc table) 1
  :hints
  (("Goal"
    :induct (double-tail-ind keys keys-equiv))))

(defcong omap::mequiv equal (export-acc keys acc table) 2)

(defcong equiv equal (export-acc keys acc table) 3)

(defthm exportp-rec-of-export-acc
  (implies (exportp-rec acc)
           (exportp-rec (export-acc keys acc table))))

(defthm mapp-of-export-acc
  (omap::mapp (export-acc keys acc table)))

(encapsulate ()
  (local
    (defthm keys-export-acc-subset-union-lemma
      (implies (and (keys-recognizer keys)
                    (exportp-rec acc)
                    (set::in key (omap::keys (export-acc keys acc table))))
               (or (set::in key keys)
                   (set::in key (omap::keys acc))))
      :rule-classes ()))

  (local
    (defthm keys-export-acc-subset-union
      (implies (and (keys-recognizer keys)
                    (exportp-rec acc))
               (set::subset (omap::keys (export-acc keys acc table))
                            (set::union keys (omap::keys acc))))
      :hints
      (("Goal"
        :in-theory (enable set::pick-a-point-subset-strategy))
       ("Subgoal 2"
        :use ((:instance keys-export-acc-subset-union-lemma
                         (key set::arbitrary-element)))))))

  (local
    (defthmd update-same-split/omap
      (implies (case-split (equal key1 key2))
               (equal (omap::update key1 val1
                                    (omap::update key2 val2 map))
                      (omap::update key1 val1 map)))))

  (local
    (defthm export-acc-of-update
      (implies (and (keys-recognizer keys)
                    (exportp-rec map))
               (equal (export-acc keys
                                  (omap::update key val-export map)
                                  table)
                      (if (set::in key keys)
                          (export-acc keys map table)
                          (omap::update key
                                        val-export
                                        (export-acc keys
                                                    map
                                                    table)))))
      :hints
      (("Goal"
        :in-theory (enable update-same-split/omap)))))

  (local
    (defthm subset-union-keys-export-acc-lemma-2
      (implies (and (keys-recognizer keys)
                    (exportp-rec acc)
                    (set::in key (omap::keys acc)))
               (set::in key (omap::keys (export-acc keys acc table))))
      :hints
      (("Goal"
        :in-theory (enable set::in)))))

  (local
    (defthm subset-union-keys-export-acc-lemma-1
      (implies (and (keys-recognizer keys)
                    (exportp-rec acc)
                    (set::in key keys))
               (set::in key (omap::keys (export-acc keys acc table))))
      :hints
      (("Goal"
        :in-theory (enable set::in)))))

  (local
    (defthm subset-union-keys-export-acc
      (implies (and (keys-recognizer keys)
                    (exportp-rec acc))
               (set::subset (set::union keys (omap::keys acc))
                            (omap::keys (export-acc keys acc table))))
      :hints
      (("Goal"
        :in-theory (enable set::pick-a-point-subset-strategy)))))

  (local
    (defthm keys-of-export-acc-lemma
      (implies (and (keys-recognizer keys)
                    (exportp-rec acc))
               (equal (omap::keys (export-acc keys acc table))
                      (set::union keys (omap::keys acc))))
      :rule-classes ()
      :hints
      (("Goal"
        :in-theory (enable set::double-containment)))))

  (defthm keys-of-export-acc
    (implies (exportp-rec acc)
             (equal (omap::keys (export-acc keys acc table))
                    (set::union (keys-fixer keys) (omap::keys acc))))
    :hints
    (("Goal"
      :use ((:instance keys-of-export-acc-lemma
                       (keys (keys-fixer keys))))))))

(defthm assoc-of-export-acc
  (implies (exportp-rec acc)
           (equal (omap::assoc key (export-acc keys acc table))
                  (cond
                    ((not (key-recognizer key))
                     nil)
                    ((set::in key (keys-fixer keys))
                     (cons key (val-export (accessor key table))))
                    ((omap::assoc key acc)))))
  :rule-classes
  ((:rewrite :corollary (implies (exportp-rec acc)
                                 (equal (omap::assoc key (export-acc keys acc table))
                                        (cond
                                          ((not (key-recognizer key))
                                           nil)
                                          ((set::in key (keys-fixer keys))
                                           (cons key (val-export (accessor (double-rewrite key) table))))
                                          ((omap::assoc key acc)))))))
  :hints
  (("Goal"
    :use ((:instance assoc-when-exportp-rec
                     (x acc))))))


;;;; `EXPORT'
(defun export (table)
  (declare (xargs :guard (recognizer table)
                  :type-prescription :none))
  (cons (name)
        (export-acc (keys table) () table)))

(defthm export-tp
  (and (consp (export table))
       (true-listp (export table)))
  :rule-classes :type-prescription)

(defthm exportp-of-export
  (exportp (export table))
  :rule-classes
  ((:rewrite :corollary (equal (exportp (export table)) t))
   (:forward-chaining :trigger-terms ((export table))))
  :hints
  (("Goal"
    :in-theory (disable exportp-rec-as-omap))))

(defcong equiv equal (export table) 1)


;;;; `IMPORT-REC'
(defun import-rec (map keys table)
  ;; TODO: Define a performant executable counterpart for this function
  (declare (xargs :guard (and (exportp-rec map)
                              (keys-recognizer keys)
                              (set::subset keys (omap::keys map))
                              (recognizer table))
                  :guard-hints
                  (("Goal"
                    :in-theory (enable set::subset
                                       omap::lookup))
                   ("Subgoal *1/4"
                    :cases ((omap::assoc (set::head keys) map)))
                   ("Subgoal *1/2"
                    :cases ((omap::assoc (set::head keys) map))))
                  :type-prescription :none))
  (if (or (set::emptyp keys)
          (not (keys-recognizer keys)))
      (fixer table)
      (let* ((key (set::head keys))
             (val (accessor key table))
             (val (val-import (omap::lookup key map) val))
             (table (updater key val table)))
        (import-rec map (set::tail keys) table))))

(defthm recognizer-of-import-rec
  (recognizer (import-rec map keys table))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (import-rec map keys table)) t))
   (:forward-chaining :trigger-terms ((import-rec map keys table)))))

(defcong omap::mequiv equal (import-rec map keys table) 1)

(defcong keys-equiv equal (import-rec map keys table) 2
  :hints
  (("Goal"
    :induct (double-tail-ind keys keys-equiv))))

(defcong equiv equal (import-rec map keys table) 3)

(encapsulate ()
  (local
    (defthm import-rec-of-updater
      (implies (keys-recognizer keys)
               (equal (import-rec map keys (updater key val table))
                      (if (set::in (key-fixer key) keys)
                          (import-rec map keys table)
                          (updater key val (import-rec map keys table)))))
      :hints
      (("Goal"
        :in-theory (enable updater-of-updater-same-split)))))

  (local
    (defthm keys-import-rec-subset-union-lemma
      (implies (and (keys-recognizer keys)
                    (set::in key (keys (import-rec map
                                                   (double-rewrite keys)
                                                   table))))
               (or (set::in key (keys table))
                   (set::in key (double-rewrite keys))))
      :rule-classes ()))

  (local
    (defthm keys-import-rec-subset-union
      (implies (keys-recognizer keys)
               (set::subset (keys (import-rec map keys table))
                            (set::union keys (keys table))))
      :hints
      (("Goal"
        :in-theory (enable set::pick-a-point-subset-strategy))
       ("Subgoal 2"
        :use ((:instance keys-import-rec-subset-union-lemma
                         (key set::arbitrary-element)))))))

  (local
    (defthm keys-in-import-rec
      (implies (and (keys-recognizer keys)
                    (set::in key keys))
               (set::in key (keys (import-rec map keys table))))
      :hints
      (("Goal"
        :in-theory (enable set::in)))))

  (local
    (defthm keys-in-import-rec-2
      (implies (set::in key (keys table))
               (set::in key (keys (import-rec map keys table))))))

  (local
    (defthm keys-of-import-rec-lemma-2
      (implies (keys-recognizer keys)
               (set::subset (set::union keys (keys table))
                            (keys (import-rec map keys table))))
      :hints
      (("Goal"
        :in-theory (enable set::pick-a-point-subset-strategy)))))

  (local
    (defthm keys-of-import-rec-lemma-1
      (implies (keys-recognizer keys)
               (equal (keys (import-rec map keys table))
                      (set::union keys (keys table))))
      :rule-classes ()
      :hints
      (("Goal"
        :in-theory (enable set::double-containment)))))

  (defthm keys-of-import-rec
    (equal (keys (import-rec map keys table))
           (set::union (keys-fixer keys) (keys table)))
    :hints
    (("Goal"
      :use ((:instance keys-of-import-rec-lemma-1
                       (keys (keys-fixer keys)))))))

  (local
    (in-theory
      (enable omap::lookup)))

  (defthm accessor-of-import-rec
    (equal (accessor key (import-rec map keys table))
           (if (set::in (key-fixer key) (keys-fixer keys))
               (val-import (omap::lookup (key-fixer key) map) :ignore)
               (accessor key table)))))


;;;; `IMPORT'
(defun import (export table)
  (declare (xargs :guard (and (exportp export)
                              (recognizer table))
                  :type-prescription :none))
  (if (exportp export)
      (let* ((map (cdr export))
             (keys (omap::keys map))
             (table (init (set::cardinality keys) nil nil table)))
        (import-rec map keys table))
      (creator)))

(defthm recognizer-of-import
  (recognizer (import export table))
  :rule-classes
  ((:rewrite :corollary (equal (recognizer (import export table)) t))
   (:forward-chaining :trigger-terms ((import export table)))))

(defcong equiv equal (import export table) 2)

(defthm import-ignores-2
  (equal (import export table)
         (import export :ignore))
  :rule-classes
  ((:rewrite :corollary (implies (syntaxp (not (equal table '':ignore)))
                                 (equal (import export table)
                                        (import export :ignore))))))


;;;; `EXPORT' and `IMPORT' Compositions
(encapsulate ()
  (local
    (defthm export-of-import-lemma
      (implies (exportp-rec map)
               (equal (export-acc (omap::keys map)
                                  nil
                                  (import-rec map
                                              (omap::keys map)
                                              (creator)))
                      map))
      :hints
      (("Goal"
        :in-theory (enable omap::extensionality
                           omap::lookup))
       ("Subgoal 2"
        :in-theory (disable assoc-when-exportp-rec)
        :use ((:instance assoc-when-exportp-rec
                         (key (omap::ext-equal-witness (export-acc (omap::keys map)
                                                                   nil
                                                                   (import-rec map (omap::keys map)
                                                                               (creator)))
                                                       map))
                         (x map))))
       ("Subgoal 1"
        :in-theory (enable omap::assoc-to-in-of-keys)))))

  (defthm export-of-import
    (implies (exportp export)
             (equal (export (import export table))
                    export))))

(encapsulate ()
  (local
    (in-theory
      (enable table-extensionality
              omap::lookup)))

  (defthm import-of-export
    (equal (import (export table1) table2)
           (fixer table1))))


;;;; Constraints
(defconst *exports* '(name
                      key-recognizer
                      key-fixer
                      key-equiv
                      default-val
                      val-recognizer
                      val-fixer
                      val-equiv
                      keys-recognizer
                      keys-fixer
                      keys-equiv
                      val-copy
                      val-export-p
                      val-export
                      val-import

                      recognizer
                      creator
                      fixer
                      accessor-rec
                      accessor
                      updater-rec
                      updater
                      boundp-rec
                      boundp
                      getp
                      remover-rec
                      remover
                      count
                      keys-rec
                      keys
                      clear
                      init
                      equiv-rec
                      equiv
                      equiv-rec-induction
                      table-same-elements
                      table-key
                      copy-rec
                      copy
                      exportp-rec
                      exportp
                      export-acc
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
  (disable recognizer
           (recognizer)
           creator
           (creator)
           fixer
           (fixer)
           accessor-rec
           (accessor-rec)
           accessor
           (accessor)
           updater-rec
           (updater-rec)
           updater
           (updater)
           boundp-rec
           (boundp-rec)
           boundp
           (boundp)
           remover-rec
           (remover-rec)
           remover
           (remover)
           count
           (count)
           keys-rec
           (keys-rec)
           keys
           (keys)
           clear
           (clear)
           init
           (init)
           equiv-rec
           (equiv-rec)
           equiv
           (equiv)
           equiv-rec-induction
           (equiv-rec-induction)
           table-same-elements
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
