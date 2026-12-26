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


(in-package "ATOMIC-STOBJS")
(set-verify-guards-eagerness 2)

#|
(include-book "../lemmas/table/a")
|#

(include-book "std/util/bstar" :dir :system)
(include-book "std/osets/top" :dir :system)
(include-book "std/omaps/top" :dir :system)

(include-book "../utilities/top")
(include-book "../lemmas/table/oset-defuns")


;;;; `DEFTABLE$A/PARSE-FORM'
(defun deftable$a/parse-form (form state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (true-listp form)))
  (b* (((list* & name kvl) form)
       ((unless (legal-variablep name))
        (mv-er 2 hard 'deftable$a
               "Invalid stobj name: ~x0." name))
       ((unless (keyword-value-listp kvl))
        (mv-er 2 hard 'deftable$a
               "Invalid form: ~x0." form))

       (pkg-witness (let ((suppliedp (assoc-keyword :pkg-witness kvl)))
                      (pkg-witness-fix (if suppliedp
                                           (second suppliedp)
                                           (current-package state)))))

       (recognizer (let ((recognizer (assoc-keyword :recognizer kvl)))
                     (if recognizer
                         (second recognizer)
                         (symbolicate$ pkg-witness name (make-predicate-suffix name)))))
       ((unless (legal-variablep recognizer))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." recognizer))
       (creator (let ((creator (assoc-keyword :creator kvl)))
                  (if creator
                      (second creator)
                      (symbolicate$ pkg-witness "CREATE-" name))))
       ((unless (legal-variablep creator))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." creator))
       (fixer (let ((fixer (assoc-keyword :fixer kvl)))
                (if fixer
                    (second fixer)
                    (symbolicate$ pkg-witness name "-FIX"))))
       ((unless (legal-variablep fixer))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." fixer))
       (equiv (let ((equiv (assoc-keyword :equiv kvl)))
                (if equiv
                    (second equiv)
                    (symbolicate$ pkg-witness name "-EQV"))))
       ((unless (legal-variablep equiv))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." equiv))
       (accessor (let ((accessor (assoc-keyword :accessor kvl)))
                   (if accessor
                       (second accessor)
                       (symbolicate$ pkg-witness name "-GET"))))
       ((unless (legal-variablep accessor))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." accessor))
       (updater (let ((updater (assoc-keyword :updater kvl)))
                  (if updater
                      (second updater)
                      (symbolicate$ pkg-witness name "-PUT"))))
       ((unless (legal-variablep updater))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." updater))
       ((unless (legal-variablep updater))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." updater))
       (boundp (let ((boundp (assoc-keyword :boundp kvl)))
                 (if boundp
                     (second boundp)
                     (symbolicate$ pkg-witness name "-BNDP"))))
       ((unless (legal-variablep boundp))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." boundp))
       (getp (let ((getp (assoc-keyword :getp kvl)))
               (if getp
                   (second getp)
                   (symbolicate$ pkg-witness name "-GETP"))))
       ((unless (legal-variablep getp))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." getp))
       (remover (let ((remover (assoc-keyword :remover kvl)))
                  (if remover
                      (second remover)
                      (symbolicate$ pkg-witness name "-REM"))))
       ((unless (legal-variablep remover))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." remover))
       (count (let ((count (assoc-keyword :count kvl)))
                (if count
                    (second count)
                    (symbolicate$ pkg-witness name "-CNT"))))
       ((unless (legal-variablep count))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." count))
       (keys (let ((keys (assoc-keyword :keys kvl)))
               (if keys
                   (second keys)
                   (symbolicate$ pkg-witness name "-KEYS"))))
       ((unless (legal-variablep keys))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." keys))
       (clear (let ((clear (assoc-keyword :clear kvl)))
                (if clear
                    (second clear)
                    (symbolicate$ pkg-witness name "-CLR"))))
       ((unless (legal-variablep clear))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." clear))
       (init (let ((init (assoc-keyword :init kvl)))
               (if init
                   (second init)
                   (symbolicate$ pkg-witness name "-INIT"))))
       ((unless (legal-variablep init))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." init))
       (copy (let ((copy (assoc-keyword :copy kvl)))
               (if copy
                   (second copy)
                   (symbolicate$ pkg-witness name "-COPY"))))
       ((unless (legal-variablep copy))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." copy))
       (export (let ((export (assoc-keyword :export kvl)))
                 (if export
                     (second export)
                     (symbolicate$ pkg-witness name "-EXPORT"))))
       ((unless (legal-variablep export))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." export))
       (exportp (let ((exportp (assoc-keyword :exportp kvl)))
                  (if exportp
                      (second exportp)
                      (symbolicate$ pkg-witness export (make-predicate-suffix export)))))
       ((unless (legal-variablep exportp))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." exportp))
       (import (let ((import (assoc-keyword :import kvl)))
                 (if import
                     (second import)
                     (symbolicate$ pkg-witness name "-IMPORT"))))
       ((unless (legal-variablep import))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." import))

       (debug (let ((debug (assoc-keyword :debug kvl)))
                (and debug
                     (second debug))))
       ((unless (booleanp debug))
        (mv-er 2 hard 'deftable$a
               "If provided, ~x0 must be boolean." :debug))

       (key-recognizer (let ((key-recognizer (assoc-keyword :key-recognizer kvl)))
                         (and key-recognizer
                              (second key-recognizer))))
       ((unless (or (null key-recognizer)
                    (legal-variablep key-recognizer)))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." key-recognizer))
       (key-fixer (let ((key-fixer (assoc-keyword :key-fixer kvl)))
                    (and key-fixer
                         (second key-fixer))))
       ((unless (or (null key-fixer)
                    (legal-variablep key-fixer)))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." key-fixer))
       (key-equiv (let ((key-equiv (assoc-keyword :key-equiv kvl)))
                    (and key-equiv
                         (second key-equiv))))
       ((unless (or (null key-equiv)
                    (legal-variablep key-equiv)))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." key-equiv))

       (keys-recognizer (let ((keys-recognizer (assoc-keyword :keys-recognizer kvl)))
                          (if keys-recognizer
                              (second keys-recognizer)
                              'set::setp)))
       ((unless (legal-variablep keys-recognizer))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." keys-recognizer))
       (keys-fixer (let ((keys-fixer (assoc-keyword :keys-fixer kvl)))
                     (if keys-fixer
                         (second keys-fixer)
                         'set::sfix)))
       ((unless (legal-variablep keys-fixer))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." keys-fixer))
       (keys-equiv (let ((keys-equiv (assoc-keyword :keys-equiv kvl)))
                     (if keys-equiv
                         (second keys-equiv)
                         'set::sequiv)))
       ((unless (legal-variablep keys-equiv))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." keys-equiv))

       (val-type (let ((val-type (assoc-keyword :val-type kvl)))
; `VAL-TYPE' must be a stobj name or `NIL'.  We want to extend to FTY types
; eventually.
                   (and val-type
                        (second val-type))))
       (val-stobj-property (and val-type
                                (getpropc val-type 'acl2::stobj)))
       ((unless (or (null val-type)
                    val-stobj-property))
        (mv-er 2 hard 'deftable$a
               "~x0 must be a stobj name or NIL: ~x1."
               :val-type val-type))
       (default-val (let ((default-val (assoc-keyword :default-val kvl)))
                      (and default-val
                           (second default-val))))
       ((unless (cond
                  (val-stobj-property
                   (null default-val))
                  ((legal-constantp default-val)
                   (getpropc default-val 'acl2::const))
                  (t
                   t)))
        (mv-er 2 hard 'deftable$a
               "Bad ~x0: ~x1.  If ~x0 is provided, ~x2 must be a NIL and ~
               ~x0 must satisfy it.  Here, ~x2 is ~x3."
               :default-val default-val
               :val-type val-type))
       ((mv default-val default-val-val)
        (cond
          (val-stobj-property
           (mv nil nil))
          ((legal-constantp default-val)
           (mv default-val
               (getpropc default-val 'acl2::const)))
          (t
           (mv (symbolicate$ pkg-witness "*" name "-DEFAULT-VAL*")
               (kwote default-val)))))
       (val-absstobj-info (and val-stobj-property
                               (getpropc val-type 'acl2::absstobj-info)))
       (val-stobj$a-property (and val-stobj-property
                                  (stobj$a-property val-type (w state))))

       ;; We may want to cause an error if VAL-TYPE is given and at least one of
       ;; VAL-RECOGNIZER, VAL-FIXER, or VAL-EQUIV is given.
       (val-recognizer (let ((val-recognizer (assoc-keyword :val-recognizer kvl)))
                         (cond
                           (val-stobj$a-property
                            (access stobj$a-property
                                    val-stobj$a-property
                                    :recognizer))
                           (val-recognizer
                            (second val-recognizer))
                           (t
                            'nil))))
       ((unless (or (null val-recognizer)
                    (legal-variablep val-recognizer)))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." val-recognizer))
       (val-creator (and val-stobj$a-property
                         (access stobj$a-property
                                 val-stobj$a-property
                                 :creator)))
       ((unless (or (null val-creator)
                    (legal-variablep val-creator)))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." val-creator))
       (val-fixer (let ((val-fixer (assoc-keyword :val-fixer kvl)))
                    (cond
                      (val-stobj$a-property
                       (access stobj$a-property
                               val-stobj$a-property
                               :fixer))
                      (val-fixer
                       (second val-fixer))
                      (t
                       'nil))))
       ((unless (or (null val-fixer)
                    (legal-variablep val-fixer)))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." val-fixer))
       (val-equiv (let ((val-equiv (assoc-keyword :val-equiv kvl)))
                    (cond
                      (val-stobj$a-property
                       (access stobj$a-property
                               val-stobj$a-property
                               :equiv))
                      (val-equiv
                       (second val-equiv))
                      (t
                       'nil))))
       ((unless (or (null val-equiv)
                    (legal-variablep val-equiv)))
        (mv-er 2 hard 'deftable$a
               "~x0 is not a legal variable name." val-equiv))
       (val-copy (and val-stobj$a-property
                      (access stobj$a-property val-stobj$a-property :copy)))
       (val-export-p (and val-stobj$a-property
                          (access stobj$a-property val-stobj$a-property :exportp)))
       (val-export (and val-stobj$a-property
                        (access stobj$a-property val-stobj$a-property :export)))
       (val-import (and val-stobj$a-property
                        (access stobj$a-property val-stobj$a-property :import))))

    (mv (list (cons :default-val-val default-val-val)
              (cons :val-stobj-property val-stobj-property)
              (cons :val-absstobj-info val-absstobj-info)
              (cons :val-stobj$a-property val-stobj$a-property)
              (cons :val-copy val-copy)
              (cons :val-export-p val-export-p)
              (cons :val-export val-export)
              (cons :val-import val-import)
              (cons :debug debug))
        (make table$a-property
              :name name
              :recognizer recognizer
              :creator creator
              :fixer fixer
              :equiv equiv
              :accessor accessor
              :updater updater
              :boundp boundp
              :getp getp
              :remover remover
              :count count
              :keys keys
              :clear clear
              :init init
              :copy copy
              :exportp exportp
              :export export
              :import import

              :key-recognizer key-recognizer
              :key-fixer key-fixer
              :key-equiv key-equiv

              :keys-recognizer keys-recognizer
              :keys-fixer keys-fixer
              :keys-equiv keys-equiv

              :val-type val-type
              :default-val default-val
              :val-recognizer val-recognizer
              :val-creator val-creator
              :val-fixer val-fixer
              :val-equiv val-equiv

              :theory (symbolicate$ pkg-witness name "-THEORY")
              :pkg-witness pkg-witness))))


;;;; `DEFTABLE$A/KEY-VAL-CONSTRAINTS'
(defun deftable$a/key-val-constraints (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (table$a-property-p property))))
  (b* ((key-recognizer (access table$a-property property :key-recognizer))
       (key-fixer (access table$a-property property :key-fixer))
       (key-equiv (access table$a-property property :key-equiv))

       (keys-recognizer (access table$a-property property :keys-recognizer))
       (keys-fixer (access table$a-property property :keys-fixer))
       (keys-equiv (access table$a-property property :keys-equiv))

       (default-val (access table$a-property property :default-val))
       (val-recognizer (access table$a-property property :val-recognizer))
       (val-creator (access table$a-property property :val-creator))
       (val-fixer (access table$a-property property :val-fixer))
       (val-equiv (access table$a-property property :val-equiv))
       (val-copy (cdr (assoc :val-copy tmp)))
       (val-export-p (cdr (assoc :val-export-p tmp)))
       (val-export (cdr (assoc :val-export tmp)))
       (val-import (cdr (assoc :val-import tmp))))
    (append
     (and key-recognizer
          key-fixer
          key-equiv
          `((local
              (defthm key-recognizer-of-key-fixer
                (,key-recognizer (,key-fixer key))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,key-fixer key))))))

            (local
              (defthm key-fixer-when-key-recognizer
                (implies (,key-recognizer key)
                         (equal (,key-fixer key)
                                key))))

            (local
              (defthm key-equiv-rw
                (equal (,key-equiv key1 key2)
                       (equal (,key-fixer key1)
                              (,key-fixer key2)))))

            (local
              (defequiv ,key-equiv))))

     (and keys-recognizer
          keys-fixer
          keys-equiv
          `((local
              (defthmd keys-recognizer-prologue
                (implies (syntaxp (not (and (consp x)
                                            (eq (car x) 'cdr))))
                         (equal (,keys-recognizer x)
                                (cond
                                  ((atom x)
                                   (null x))
                                  ((atom (cdr x))
                                   (and ,@(and key-recognizer
                                               `((,key-recognizer (car x))))
                                        (null (cdr x))))
                                  (t
                                   (and ,@(and key-recognizer
                                               `((,key-recognizer (car x))))
                                        (<< (car x) (cadr x))
                                        (,keys-recognizer (cdr x)))))))))

            (local
              (defthm keys-fixer-when-keys-recognizer
                (equal (,keys-fixer keys)
                       (if (,keys-recognizer keys)
                           keys
                           ()))
                :hints
                (("Goal"
                  :in-theory (disable ,keys-recognizer)))))

            (local
              (defthm keys-equiv-rw
                (equal (,keys-equiv keys1 keys2)
                       (equal (,keys-fixer keys1)
                              (,keys-fixer keys2)))
                :hints
                (("Goal"
                  :in-theory (disable ,keys-fixer)))))

            (local
              (defequiv ,keys-equiv
                :hints
                (("Goal"
                  :in-theory (disable ,keys-fixer)))))))

     (and val-recognizer
          val-fixer
          val-equiv
          `((local
              (defthm val-recognizer-of-default-val
                (,val-recognizer ,(if val-creator
                                      `(,val-creator)
                                      default-val))
                :rule-classes
                ,(and val-creator
                      `((:forward-chaining :trigger-terms ((,val-creator)))))))

            (local
              (defthm val-recognizer-of-val-fixer
                (,val-recognizer (,val-fixer val))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,val-fixer val))))))

            (local
              (defthm val-fixer-when-val-recognizer
                (implies (,val-recognizer val)
                         (equal (,val-fixer val)
                                val))))

            (local
              (defthm val-equiv-rw
                (equal (,val-equiv val1 val2)
                       (equal (,val-fixer val1)
                              (,val-fixer val2)))))

            (local
              (defequiv ,val-equiv))))

     (and val-copy
          val-fixer
          `((local
              (defthm val-copy-rw
                (equal (,val-copy val1 val2)
                       (,val-fixer val2))))))

     (and val-recognizer
          val-fixer
          val-equiv
          val-export-p
          val-export
          val-import
          `((local
              (defthm val-export-p-of-val-export
                (,val-export-p (,val-export val))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,val-export val))))))

            (local
              (defcong ,val-equiv equal (,val-export val) 1))

            (local
              (defthm val-recognizer-of-val-import
                (,val-recognizer (,val-import export val))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,val-import export val))))))

            (local
              (defcong ,val-equiv equal (,val-import export val) 2))

            (local
              (defthm val-import-ignores-2
                (equal (,val-import export val)
                       (,val-import export :ignore))
                :rule-classes
                ((:rewrite :corollary (implies (syntaxp (not (equal val '':ignore)))
                                               (equal (,val-import export val)
                                                      (,val-import export :ignore)))))))

            (local
              (defthm val-export-of-val-import
                (implies (,val-export-p export)
                         (equal (,val-export (,val-import export val))
                                export))))

            (local
              (defthm val-import-of-val-export
                (equal (,val-import (,val-export val1) val2)
                       (,val-fixer val1)))))))))



;;;; `DEFTABLE$A/MAKE-DEFUNS'
(defun deftable$a/make-defuns (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (table$a-property-p property))))
  (b* ((pkg-witness (access table$a-property property :pkg-witness))
       (name (access table$a-property property :name))
       (name1 (symbolicate$ pkg-witness name 1))
       (name2 (symbolicate$ pkg-witness name 2))
       (recognizer (access table$a-property property :recognizer))
       (creator (access table$a-property property :creator))
       (fixer (access table$a-property property :fixer))
       (equiv (access table$a-property property :equiv))
       (equiv-rec (symbolicate$ pkg-witness equiv "-REC"))
       (accessor (access table$a-property property :accessor))
       (accessor-rec (symbolicate$ pkg-witness accessor "-REC"))
       (updater (access table$a-property property :updater))
       (updater-rec (symbolicate$ pkg-witness updater "-REC"))
       (boundp (access table$a-property property :boundp))
       (boundp-rec (symbolicate$ pkg-witness boundp "-REC"))
       (getp (access table$a-property property :getp))
       (remover (access table$a-property property :remover))
       (remover-rec (symbolicate$ pkg-witness remover "-REC"))
       (count (access table$a-property property :count))
       (keys (access table$a-property property :keys))
       (keys-rec (symbolicate$ pkg-witness keys "-REC"))
       (clear (access table$a-property property :clear))
       (init (access table$a-property property :init))
       (same-vals (symbolicate$ pkg-witness name "-SAME-VALS"))
       (table-key (symbolicate$ pkg-witness name "-KEY"))
       (copy (access table$a-property property :copy))
       (copy-rec (symbolicate$ pkg-witness copy "-REC"))
       (exportp (access table$a-property property :exportp))
       (exportp-rec (symbolicate$ pkg-witness exportp "-REC"))
       (export (access table$a-property property :export))
       (export-acc (symbolicate$ pkg-witness export "-ACC"))
       (import (access table$a-property property :import))
       (import-rec (symbolicate$ pkg-witness import "-REC"))

       (key-recognizer (access table$a-property property :key-recognizer))
       (key-fixer (access table$a-property property :key-fixer))

       (keys-recognizer (access table$a-property property :keys-recognizer))
       (keys-fixer (access table$a-property property :keys-fixer))

       (default-val (access table$a-property property :default-val))
       (val-recognizer (access table$a-property property :val-recognizer))
       (val-creator (access table$a-property property :val-creator))
       (val-fixer (access table$a-property property :val-fixer))
       (val-copy (cdr (assoc :val-copy tmp)))
       (val-export-p (cdr (assoc :val-export-p tmp)))
       (val-export (cdr (assoc :val-export tmp)))
       (val-import (cdr (assoc :val-import tmp)))

       (key (symbolicate$ pkg-witness "KEY"))
       (val (symbolicate$ pkg-witness "VAL"))
       (val1 (symbolicate$ pkg-witness val 1))
       (val2 (symbolicate$ pkg-witness val 2))
       (x (symbolicate$ pkg-witness "X"))
       (ht-size (symbolicate$ pkg-witness "HT-SIZE"))
       (rehash-size (symbolicate$ pkg-witness "REHASH-SIZE"))
       (rehash-threshold (symbolicate$ pkg-witness "REHASH-THRESHOLD"))
       (map (symbolicate$ pkg-witness "MAP"))
       (acc (symbolicate$ pkg-witness "ACC")))

    `((defun ,recognizer (,name)
        (declare (xargs :guard t
                        :verify-guards nil
                        :type-prescription :none))
        (cond
          ((atom ,name)
           (equal ,name ',name))
          ((or (atom (car ,name))
               ,@(and key-recognizer
                      `((not (,key-recognizer (caar ,name)))))
               ,@(and val-recognizer
                      `((not (,val-recognizer (cdar ,name))))))
           nil)
          ((atom (cdr ,name))
           (equal (cdr ,name) ',name))
          (t
           (and (consp (cadr ,name))
                (<< (caar ,name) (caadr ,name))
                (,recognizer (cdr ,name))))))

      (defun ,creator ()
        (declare (xargs :guard t
                        :verify-guards nil
                        :type-prescription :none))
        ',name)

      (defun ,fixer (,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none))
        (if (,recognizer ,name)
            ,name
            (,creator)))

      (defun ,accessor-rec (,key ,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none))
        (cond
          ((atom ,name)
           ,(if val-creator
                `(,val-creator)
                default-val))
          ((<< ,key (caar ,name))
           ,(if val-creator
                `(,val-creator)
                default-val))
          ((equal ,key (caar ,name))
           (cdar ,name))
          (t
           (,accessor-rec ,key (cdr ,name)))))

      (defun ,accessor (,key ,name)
        (declare (xargs :guard ,(if key-recognizer
                                    `(and (,key-recognizer ,key)
                                          (,recognizer ,name))
                                    `(,recognizer ,name))
                        :verify-guards nil
                        :type-prescription :none))
        (let (,@(and key-fixer
                     `((,key (,key-fixer ,key))))
              (,name (,fixer ,name)))
          ,(if val-fixer
               `(,val-fixer (,accessor-rec ,key ,name))
               `(,accessor-rec ,key ,name))))

      (defun ,updater-rec (,key ,val ,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none))
        (cond
          ((atom ,name)
           (cons (cons ,key ,val) ',name))
          ((<< ,key (caar ,name))
           (cons (cons ,key ,val) ,name))
          ((equal ,key (caar ,name))
           (cons (cons ,key ,val) (cdr ,name)))
          (t
           (cons (car ,name)
                 (,updater-rec ,key ,val (cdr ,name))))))

      (defun ,updater (,key ,val ,name)
        (declare (xargs :guard ,(cond
                                  ((and key-recognizer
                                        val-recognizer)
                                   `(and (,key-recognizer ,key)
                                         (,val-recognizer ,val)
                                         (,recognizer ,name)))
                                  (key-recognizer
                                   `(and (,key-recognizer ,key)
                                         (,recognizer ,name)))
                                  (val-recognizer
                                   `(and (,val-recognizer ,val)
                                         (,recognizer ,name)))
                                  (t
                                   `(,recognizer ,name)))
                        :verify-guards nil
                        :type-prescription :none))
        (let (,@(and key-fixer
                     `((,key (,key-fixer ,key))))
              ,@(and val-fixer
                     `((,val (,val-fixer ,val))))
                (,name (,fixer ,name)))
          (,fixer (,updater-rec ,key ,val ,name))))

      (defun ,boundp-rec (,key ,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none))
        (cond
          ((atom ,name)
           nil)
          ((<< ,key (caar ,name))
           nil)
          ((equal ,key (caar ,name))
           t)
          (t
           (,boundp-rec ,key (cdr ,name)))))

      (defun ,boundp (,key ,name)
        (declare (xargs :guard ,(if key-recognizer
                                    `(and (,key-recognizer ,key)
                                          (,recognizer ,name))
                                    `(,recognizer ,name))
                        :verify-guards nil
                        :type-prescription :none))
        (let (,@(and key-fixer
                     `((,key (,key-fixer ,key))))
              (,name (,fixer ,name)))
          (and (,boundp-rec ,key ,name)
               t)))

      (defun ,getp (,key ,name)
        (declare (xargs :guard ,(if key-recognizer
                                    `(and (,key-recognizer ,key)
                                          (,recognizer ,name))
                                    `(,recognizer ,name))
                        :verify-guards nil
                        :type-prescription :none))
        (let ((,val (,accessor ,key ,name))
              (,boundp (,boundp ,key ,name)))
          (mv ,val ,boundp)))

      (defun ,remover-rec (,key ,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none))
        (cond
          ((atom ,name)
           ',name)
          ((<< ,key (caar ,name))
           ,name)
          ((equal ,key (caar ,name))
           (cdr ,name))
          (t
           (cons (car ,name)
                 (,remover-rec ,key (cdr ,name))))))

      (defun ,remover (,key ,name)
        (declare (xargs :guard ,(if key-recognizer
                                    `(and (,key-recognizer ,key)
                                          (,recognizer ,name))
                                    `(,recognizer ,name))
                        :verify-guards nil
                        :type-prescription :none))
        (let (,@(and key-fixer
                     `((,key (,key-fixer ,key))))
              (,name (,fixer ,name)))
          (,fixer (,remover-rec ,key ,name))))

      (defun ,count (,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none))
        (let ((,name (,fixer ,name)))
          (len ,name)))

      (defun ,keys-rec (,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none))
        (if (consp ,name)
            (cons (caar ,name)
                  (,keys-rec (cdr ,name)))
            ()))

      (defun ,keys (,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none))
        (let ((,name (,fixer ,name)))
          (,keys-fixer (,keys-rec ,name))))

      (defun ,clear (,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none)
                 (ignore ,name))
        ',name)

      (defun ,init (,ht-size ,rehash-size ,rehash-threshold ,name)
        (declare (xargs :guard (and (,recognizer ,name)
                                    (or (natp ,ht-size)
                                        (not ,ht-size))
                                    (or (and (rationalp ,rehash-size)
                                             (<= 1 ,rehash-size))
                                        (not ,rehash-size))
                                    (or (and (rationalp ,rehash-threshold)
                                             (<= 0 ,rehash-threshold)
                                             (<= ,rehash-threshold 1))
                                        (not ,rehash-threshold)))
                        :verify-guards nil
                        :type-prescription :none)
                 (ignore ,ht-size
                         ,rehash-size
                         ,rehash-threshold
                         ,name))
        ',name)

      (defun ,equiv-rec (,keys ,name1 ,name2)
        (declare (xargs :guard (and (,keys-recognizer ,keys)
                                    (,recognizer ,name1)
                                    (,recognizer ,name2))
                        :verify-guards nil
                        :type-prescription :none))
        (if (or (set::emptyp ,keys)
                (not (,keys-recognizer ,keys)))
            t
            (let ((,key (set::head ,keys)))
              (and (equal (,accessor ,key ,name1)
                          (,accessor ,key ,name2))
                   (,equiv-rec (set::tail ,keys) ,name1 ,name2)))))

      (defun ,equiv (,name1 ,name2)
        (declare (xargs :guard (and (,recognizer ,name1)
                                    (,recognizer ,name2))
                        :verify-guards nil
                        :type-prescription :none))
        (and (equal (,keys ,name1) (,keys ,name2))
             (,equiv-rec (,keys ,name1) ,name1 ,name2)))

      (defun-sk ,same-vals (,name1 ,name2)
        (declare (xargs :guard (and (,recognizer ,name1)
                                    (,recognizer ,name2))
                        :verify-guards nil
                        :type-prescription :none))
        (forall ,key
          (non-exec
            (equal (,accessor ,key ,name1)
                   (,accessor ,key ,name2))))
        :rewrite :direct
        :skolem-name ,table-key)

      (defun ,copy-rec (,keys ,name1 ,name2)
        (declare (xargs :guard (and (,keys-recognizer ,keys)
                                    (,recognizer ,name1)
                                    (,recognizer ,name2))
                        :verify-guards nil
                        :type-prescription :none))
        (if (or (set::emptyp ,keys)
                (not (,keys-recognizer ,keys)))
            (,fixer ,name1)
            (let* ((,key (set::head ,keys))
                   ,@(and val-copy
                          `((,val1 (,accessor ,key ,name1))))
                   (,val2 (,accessor ,key ,name2))
                   (,val1 ,(cond
                             (val-copy
                              `(,val-copy ,val1 ,val2))
                             (val-fixer
                              `(,val-fixer ,val2))
                             (t
                              val2)))
                   (,name1 (,updater ,key ,val1 ,name1))
                   (,name2 (,updater ,key ,val2 ,name2)))
              (,copy-rec (set::tail ,keys) ,name1 ,name2))))

      (defun ,copy (,name1 ,name2)
        (declare (xargs :guard (and (,recognizer ,name1)
                                    (,recognizer ,name2))
                        :verify-guards nil
                        :type-prescription :none))
        (let* ((,keys (,keys ,name2))
               (,count (,count ,name2))
               (,name1 (,init ,count nil nil ,name1)))
          (,copy-rec ,keys ,name1 ,name2)))

      (defun ,exportp-rec (,x)
        (declare (xargs :guard t
                        :verify-guards nil
                        :type-prescription :none))
        (cond
          ((atom ,x)
           (null ,x))
          ((or (atom (car ,x))
               ,@(and key-recognizer
                      `((not (,key-recognizer (caar ,x)))))
               ,@(cond
                   (val-export-p
                    `((not (,val-export-p (cdar ,x)))))
                   (val-recognizer
                    `((not (,val-recognizer (cdar ,x)))))))
           nil)
          ((atom (cdr ,x))
           (null (cdr ,x)))
          (t
           (and (consp (cadr ,x))
                (<< (caar ,x) (caadr ,x))
                (,exportp-rec (cdr ,x))))))

      (defun ,exportp (,x)
        (declare (xargs :guard t
                        :verify-guards nil
                        :type-prescription :none))
        (and (consp ,x)
             (equal (car ,x) ',name)
             (,exportp-rec (cdr ,x))))

      (defun ,export-acc (,keys ,acc ,name)
        (declare (xargs :guard (and (,keys-recognizer ,keys)
                                    (,exportp-rec ,acc)
                                    (,recognizer ,name))
                        :verify-guards nil
                        :type-prescription :none))
        (if (or (set::emptyp ,keys)
                (not (,keys-recognizer ,keys)))
            (omap::mfix ,acc)
            (let* ((,key (set::head ,keys))
                   (,val (,accessor ,key ,name))
                   (,x ,(cond
                          (val-export
                           `(,val-export ,val))
                          (val-fixer
                           `(,val-fixer ,val))
                          (t
                           val))))
              (,export-acc (set::tail ,keys)
                           (omap::update ,key ,x ,acc)
                           ,name))))

      (defun ,export (,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none))
        (cons ',name
              (,export-acc (,keys ,name) () ,name)))

      (defun ,import-rec (,map ,keys ,name)
        (declare (xargs :guard (and (,exportp-rec ,map)
                                    (,keys-recognizer ,keys)
                                    (set::subset ,keys (omap::keys ,map))
                                    (,recognizer ,name))
                        :verify-guards nil
                        :type-prescription :none))
        (if (or (set::emptyp ,keys)
                (not (,keys-recognizer ,keys)))
            (,fixer ,name)
            (let* ((,key (set::head ,keys))
                   ,@(and val-import
                          `((,val (,accessor ,key ,name))))
                   (,val ,(cond
                            (val-import
                             `(,val-import (omap::lookup ,key ,map) ,val))
                            (val-fixer
                             `(,val-fixer (omap::lookup ,key ,map)))
                            (t
                             `(omap::lookup ,key ,map))))
                   (,name (,updater ,key ,val ,name)))
              (,import-rec ,map (set::tail ,keys) ,name))))

      (defun ,import (,x ,name)
        (declare (xargs :guard (and (,exportp ,x)
                                    (,recognizer ,name))
                        :verify-guards nil
                        :type-prescription :none))
        (if (,exportp ,x)
            (let* ((,map (cdr ,x))
                   (,keys (omap::keys ,map))
                   (,name (,init (set::cardinality ,keys) nil nil ,name)))
              (,import-rec ,map ,keys ,name))
            (,creator))))))


;;;; `DEFTABLE$A/MAKE-FI-BINDINGS'
(defun deftable$a/make-fi-bindings (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (table$a-property-p property))))
  (b* ((pkg-witness (access table$a-property property :pkg-witness))
       (name (access table$a-property property :name))
       (recognizer (access table$a-property property :recognizer))
       (creator (access table$a-property property :creator))
       (fixer (access table$a-property property :fixer))
       (equiv (access table$a-property property :equiv))
       (equiv-rec (symbolicate$ pkg-witness equiv "-REC"))
       (accessor (access table$a-property property :accessor))
       (accessor-rec (symbolicate$ pkg-witness accessor "-REC"))
       (updater (access table$a-property property :updater))
       (updater-rec (symbolicate$ pkg-witness updater "-REC"))
       (boundp (access table$a-property property :boundp))
       (boundp-rec (symbolicate$ pkg-witness boundp "-REC"))
       (getp (access table$a-property property :getp))
       (remover (access table$a-property property :remover))
       (remover-rec (symbolicate$ pkg-witness remover "-REC"))
       (count (access table$a-property property :count))
       (keys (access table$a-property property :keys))
       (keys-rec (symbolicate$ pkg-witness keys "-REC"))
       (clear (access table$a-property property :clear))
       (init (access table$a-property property :init))
       (same-vals (symbolicate$ pkg-witness name "-SAME-VALS"))
       (table-key (symbolicate$ pkg-witness name "-KEY"))
       (copy (access table$a-property property :copy))
       (copy-rec (symbolicate$ pkg-witness copy "-REC"))
       (exportp (access table$a-property property :exportp))
       (exportp-rec (symbolicate$ pkg-witness exportp "-REC"))
       (export (access table$a-property property :export))
       (export-acc (symbolicate$ pkg-witness export "-ACC"))
       (import (access table$a-property property :import))
       (import-rec (symbolicate$ pkg-witness import "-REC"))

       (key-recognizer (access table$a-property property :key-recognizer))
       (key-fixer (access table$a-property property :key-fixer))
       (key-equiv (access table$a-property property :key-equiv))

       (keys-recognizer (access table$a-property property :keys-recognizer))
       (keys-fixer (access table$a-property property :keys-fixer))
       (keys-equiv (access table$a-property property :keys-equiv))

       (default-val (access table$a-property property :default-val))
       (val-recognizer (access table$a-property property :val-recognizer))
       (val-creator (access table$a-property property :val-creator))
       (val-fixer (access table$a-property property :val-fixer))
       (val-equiv (access table$a-property property :val-equiv))
       (val-copy (cdr (assoc :val-copy tmp)))
       (val-export-p (cdr (assoc :val-export-p tmp)))
       (val-export (cdr (assoc :val-export tmp)))
       (val-import (cdr (assoc :val-import tmp))))

    `((lem/table$a::name (lambda ()
                           ',name))
      (lem/table$a::key-recognizer ,(or key-recognizer
                                        `(lambda (x)
                                           t)))
      (lem/table$a::key-fixer ,(or key-fixer
                                   `(lambda (x)
                                      x)))
      (lem/table$a::key-equiv ,(or key-equiv
                                   'equal))
      (lem/table$a::keys-recognizer ,keys-recognizer)
      (lem/table$a::keys-fixer ,keys-fixer)
      (lem/table$a::keys-equiv ,keys-equiv)
      (lem/table$a::default-val ,(or val-creator
                                     `(lambda ()
                                        ,default-val)))
      (lem/table$a::val-recognizer ,(or val-recognizer
                                        `(lambda (x)
                                           t)))
      (lem/table$a::val-fixer ,(or val-fixer
                                   `(lambda (x)
                                      x)))
      (lem/table$a::val-equiv ,(or val-equiv
                                   'equal))
      (lem/table$a::val-copy ,(cond
                                (val-copy)
                                (val-fixer
                                 `(lambda (x y)
                                    (,val-fixer y)))
                                (t
                                 `(lambda (x y)
                                    y))))
      (lem/table$a::val-export-p ,(cond
                                    (val-export-p)
                                    (val-recognizer)
                                    (t
                                     `(lambda (x)
                                        t))))
      (lem/table$a::val-export ,(cond
                                  (val-export)
                                  (val-fixer)
                                  (t
                                   `(lambda (x)
                                      x))))
      (lem/table$a::val-import ,(cond
                                  (val-import)
                                  (val-fixer
                                   `(lambda (x y)
                                      (,val-fixer x)))
                                  (t
                                   `(lambda (x y)
                                      x))))

      (lem/table$a::recognizer ,recognizer)
      (lem/table$a::creator ,creator)
      (lem/table$a::fixer ,fixer)
      (lem/table$a::accessor-rec ,accessor-rec)
      (lem/table$a::accessor ,accessor)
      (lem/table$a::updater-rec ,updater-rec)
      (lem/table$a::updater ,updater)
      (lem/table$a::boundp-rec ,boundp-rec)
      (lem/table$a::boundp ,boundp)
      (lem/table$a::getp ,getp)
      (lem/table$a::remover-rec ,remover-rec)
      (lem/table$a::remover ,remover)
      (lem/table$a::count ,count)
      (lem/table$a::keys-rec ,keys-rec)
      (lem/table$a::keys ,keys)
      (lem/table$a::clear ,clear)
      (lem/table$a::init ,init)
      (lem/table$a::equiv-rec ,equiv-rec)
      (lem/table$a::equiv ,equiv)
      (lem/table$a::same-vals ,same-vals)
      (lem/table$a::table-key ,table-key)
      (lem/table$a::copy-rec ,copy-rec)
      (lem/table$a::copy ,copy)
      (lem/table$a::exportp-rec ,exportp-rec)
      (lem/table$a::exportp ,exportp)
      (lem/table$a::export-acc ,export-acc)
      (lem/table$a::export ,export)
      (lem/table$a::import-rec ,import-rec)
      (lem/table$a::import ,import))))


;;;; `DEFTABLE$A/MAKE-THEOREMS'
(defun deftable$a/make-theorems (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (table$a-property-p property))))
  (b* ((pkg-witness (access table$a-property property :pkg-witness))
       (name (access table$a-property property :name))
       (name1 (symbolicate$ pkg-witness name 1))
       (name2 (symbolicate$ pkg-witness name 2))
       (recognizer (access table$a-property property :recognizer))
       (creator (access table$a-property property :creator))
       (fixer (access table$a-property property :fixer))
       (equiv (access table$a-property property :equiv))
       (equiv-rec (symbolicate$ pkg-witness equiv "-REC"))
       (accessor (access table$a-property property :accessor))
       (accessor-rec (symbolicate$ pkg-witness accessor "-REC"))
       (updater (access table$a-property property :updater))
       (updater-rec (symbolicate$ pkg-witness updater "-REC"))
       (boundp (access table$a-property property :boundp))
       (boundp-rec (symbolicate$ pkg-witness boundp "-REC"))
       (getp (access table$a-property property :getp))
       (remover (access table$a-property property :remover))
       (remover-rec (symbolicate$ pkg-witness remover "-REC"))
       (count (access table$a-property property :count))
       (keys (access table$a-property property :keys))
       (keys-rec (symbolicate$ pkg-witness keys "-REC"))
       (clear (access table$a-property property :clear))
       (init (access table$a-property property :init))
       (same-vals (symbolicate$ pkg-witness name "-SAME-VALS"))
       (table-key (symbolicate$ pkg-witness name "-KEY"))
       (copy (access table$a-property property :copy))
       (copy-rec (symbolicate$ pkg-witness copy "-REC"))
       (exportp (access table$a-property property :exportp))
       (exportp-rec (symbolicate$ pkg-witness exportp "-REC"))
       (export (access table$a-property property :export))
       (export-acc (symbolicate$ pkg-witness export "-ACC"))
       (import (access table$a-property property :import))
       (import-rec (symbolicate$ pkg-witness import "-REC"))

       (key-recognizer (access table$a-property property :key-recognizer))
       (key-fixer (access table$a-property property :key-fixer))
       (key-equiv (access table$a-property property :key-equiv))

       (keys-recognizer (access table$a-property property :keys-recognizer))
       (keys-fixer (access table$a-property property :keys-fixer))
       (keys-equiv (access table$a-property property :keys-equiv))

       (default-val (access table$a-property property :default-val))
       (val-recognizer (access table$a-property property :val-recognizer))
       (val-creator (access table$a-property property :val-creator))
       (val-fixer (access table$a-property property :val-fixer))
       (val-equiv (access table$a-property property :val-equiv))
       (val-copy (cdr (assoc :val-copy tmp)))
       (val-export-p (cdr (assoc :val-export-p tmp)))
       (val-export (cdr (assoc :val-export tmp)))
       (val-import (cdr (assoc :val-import tmp)))
       (fi-bindings (deftable$a/make-fi-bindings tmp property))

       ;; Theorem Names
       (booleanp-of-recognizer (symbolicate$ pkg-witness "BOOLEANP-OF-" recognizer))

       (recognizer-cr (symbolicate$ pkg-witness recognizer "-CR"))
       (recognizer-of-creator (symbolicate$ pkg-witness recognizer "-OF-" creator))
       (recognizer-of-fixer (symbolicate$ pkg-witness recognizer "-OF-" fixer))
       (val-recognizer-of-accessor (symbolicate$ pkg-witness val-recognizer "-OF-" accessor))
       (recognizer-of-updater (symbolicate$ pkg-witness recognizer "-OF-" updater))
       (booleanp-of-boundp (symbolicate$ pkg-witness "BOOLEANP-OF-" boundp))
       (getp-tp (symbolicate$ pkg-witness getp "-TP"))
       (recognizer-of-remover (symbolicate$ pkg-witness recognizer "-OF-" remover))
       (natp-of-count (symbolicate$ pkg-witness "NATP-OF-" count))
       (keys-recognizer-of-keys (symbolicate$ pkg-witness keys-recognizer "-OF-" keys))
       (recognizer-of-clear (symbolicate$ pkg-witness recognizer "-OF-" clear))
       (recognizer-of-init (symbolicate$ pkg-witness recognizer "-OF-" init))
       (booleanp-of-equiv (symbolicate$ pkg-witness "BOOLEANP-OF-" equiv))
       (recognizer-of-copy (symbolicate$ pkg-witness recognizer "-OF-" copy))
       (exportp-rec-tp (symbolicate$ pkg-witness exportp "-REC-TP"))
       (exportp-rec-cr (symbolicate$ pkg-witness exportp "-REC-CR"))
       (mapp-when-exportp-rec (symbolicate$ pkg-witness "MAPP-WHEN-" exportp-rec))
       (assoc-when-exportp-rec (symbolicate$ pkg-witness "ASSOC-WHEN-" exportp "-REC"))
       (keys-recognizer-of-keys-when-exportp-rec (symbolicate$ pkg-witness
                                                               keys-recognizer-of-keys
                                                               "-WHEN-"
                                                               exportp-rec))
       (exportp-tp (symbolicate$ pkg-witness exportp "-TP"))
       (exportp-cr (symbolicate$ pkg-witness exportp "-CR"))
       (exportp-of-export (symbolicate$ pkg-witness exportp "-OF-" export))
       (recognizer-of-import (symbolicate$ pkg-witness recognizer "-OF-" import))

       (equiv-def (symbolicate$ pkg-witness equiv "-DEF"))
       (equiv-when-equal-fixer (symbolicate$ pkg-witness equiv "-WHEN-EQUAL-" fixer))
       (equiv-when-recognizer (symbolicate$ pkg-witness equiv "-WHEN-" recognizer))
       (fixer-when-recognizer (symbolicate$ pkg-witness fixer "-WHEN-" recognizer))
       (fixer-when-not-recognizer (symbolicate$ pkg-witness fixer "-WHEN-NOT-" recognizer))
       (fixer-mod-equiv (symbolicate$ pkg-witness fixer "-MOD-" equiv))

       (key-recognizer-when-in-keys (symbolicate$ pkg-witness key-recognizer "-WHEN-IN-" keys))
       (keys-of-creator (symbolicate$ pkg-witness keys "-OF-" creator))
       (emptyp-of-keys (symbolicate$ pkg-witness "EMPTYP-OF-" keys))
       (keys-of-updater (symbolicate$ pkg-witness keys "-OF-" updater))
       (insert-of-keys (symbolicate$ pkg-witness "INSERT-OF-" keys))
       (keys-of-remover (symbolicate$ pkg-witness keys "-OF-" remover))
       (delete-of-keys (symbolicate$ pkg-witness "DELETE-OF-" keys))

       (accessor-unbound (symbolicate$ pkg-witness accessor "-UNBOUND"))
       (accessor-of-creator (symbolicate$ pkg-witness accessor "-OF-" creator))
       (accessor-of-updater (symbolicate$ pkg-witness accessor "-OF-" updater))
       (accessor-of-remover (symbolicate$ pkg-witness accessor "-OF-" remover))

       (updater-of-accessor (symbolicate$ pkg-witness updater "-OF-" accessor))
       (updater-of-updater-same (symbolicate$ pkg-witness updater "-OF-" updater "-SAME"))
       (updater-of-updater-diff (symbolicate$ pkg-witness updater "-OF-" updater "-DIFF"))
       (updater-of-remover (symbolicate$ pkg-witness updater "-OF-" remover))

       (boundp-rw (symbolicate$ pkg-witness boundp "-RW"))
       (in-of-keys (symbolicate$ pkg-witness "IN-OF-" keys))

       (getp-rw (symbolicate$ pkg-witness getp "-RW"))

       (remover-unbound (symbolicate$ pkg-witness remover "-UNBOUND"))
       (remover-of-remover-same (symbolicate$ pkg-witness remover "-OF-" remover "-SAME"))
       (remover-of-remover-diff (symbolicate$ pkg-witness remover "-OF-" remover "-DIFF"))
       (remover-of-updater (symbolicate$ pkg-witness remover "-OF-" updater))

       (count-rw (symbolicate$ pkg-witness count "-RW"))
       (cardinality-of-keys (symbolicate$ pkg-witness "CARDINALITY-OF-" keys))

       (clear-rw (symbolicate$ pkg-witness clear "-RW"))

       (init-rw (symbolicate$ pkg-witness init "-RW"))

       (extensionality (symbolicate$ pkg-witness name "-EXTENSIONALITY"))

       (copy-rw (symbolicate$ pkg-witness copy "-RW"))
       (import-ignores-2 (symbolicate$ pkg-witness import "-IGNORES-2"))
       (export-of-import (symbolicate$ pkg-witness export "-OF-" import))
       (import-of-export (symbolicate$ pkg-witness import "-OF-" export))

       (x (symbolicate$ pkg-witness "X"))
       (ht-size (symbolicate$ pkg-witness "HT-SIZE"))
       (rehash-size (symbolicate$ pkg-witness "REHASH-SIZE"))
       (rehash-threshold (symbolicate$ pkg-witness "REHASH-THRESHOLD"))
       (key (symbolicate$ pkg-witness "KEY"))
       (key1 (symbolicate$ pkg-witness key 1))
       (key2 (symbolicate$ pkg-witness key 2))
       (val (symbolicate$ pkg-witness "VAL"))
       (val1 (symbolicate$ pkg-witness val 1))
       (val2 (symbolicate$ pkg-witness val 2))
       (acc (symbolicate$ pkg-witness "ACC")))

    `((set-ignore-ok t)

      (local
        (defthm name-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            ,@(and key-recognizer
                   key-fixer
                   key-equiv
                   (member key-equiv '(iff))
                   `(:in-theory (enable ,key-recognizer
                                        ,key-fixer
                                        ,key-equiv)))
            ,@(and val-recognizer
                   val-fixer
                   val-equiv
                   (member val-equiv '(iff))
                   `(:in-theory (enable ,val-recognizer
                                        ,val-fixer
                                        ,val-equiv)))
            :by (:functional-instance lem/table$a::name-tp
                                      ,@fi-bindings)))))

      (local
        (defthm keys-recognizer-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (enable keys-recognizer-prologue)
            :by (:functional-instance lem/table$a::keys-recognizer
                                      ,@fi-bindings)))))

      (local
        (defthm-fi keys-fixer-fi
          t
          :rule-classes ()
          :theorem lem/table$a::keys-fixer-rw
          :bindings ,fi-bindings))

      (local
        (defthm-fi val-copy-fi
          t
          :rule-classes ()
          :theorem lem/table$a::val-copy-rw
          :bindings ,fi-bindings))

      (local
        (defthm val-export-p-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            ,@(and (member val-equiv '(iff))
                   `(:in-theory (enable ,val-recognizer
                                        ,val-fixer
                                        ,val-equiv)))
            :by (:functional-instance lem/table$a::val-export-p-of-val-export
                                      ,@fi-bindings)))))

      (local
        (defthm-fi recognizer-fi
          t
          :rule-classes ()
          :theorem lem/table$a::recognizer
          :bindings ,fi-bindings))

      (local
        (defthm-fi creator-fi
          t
          :rule-classes ()
          :theorem lem/table$a::creator
          :bindings ,fi-bindings))

      (local
        (defthm fixer-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,recognizer
                                ,creator)
            :by (:functional-instance lem/table$a::fixer
                                      ,@fi-bindings)))))

      (local
        (defthm-fi accessor-rec-fi
          t
          :rule-classes ()
          :theorem lem/table$a::accessor-rec
          :bindings ,fi-bindings))

      (local
        (defthm accessor-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,accessor-rec
                                ,@(and key-fixer
                                       `(,key-fixer))
                                ,@(and val-fixer
                                       `(,val-fixer)))
            :by (:functional-instance lem/table$a::accessor
                                      ,@fi-bindings)))))

      (local
        (defthm-fi updater-rec-fi
          t
          :rule-classes ()
          :theorem lem/table$a::updater-rec
          :bindings ,fi-bindings))

      (local
        (defthm updater-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,updater-rec
                                ,@(and key-fixer
                                       `(,key-fixer))
                                ,@(and val-fixer
                                       `(,val-fixer)))
            :by (:functional-instance lem/table$a::updater
                                      ,@fi-bindings)))))

      (local
        (defthm-fi boundp-rec-fi
          t
          :rule-classes ()
          :theorem lem/table$a::boundp-rec
          :bindings ,fi-bindings))

      (local
        (defthm boundp-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,boundp-rec
                                ,@(and key-fixer
                                       `(,key-fixer)))
            :by (:functional-instance lem/table$a::boundp
                                      ,@fi-bindings)))))

      (local
        (defthm getp-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,accessor
                                ,boundp
                                ,@(and key-fixer
                                       `(,key-fixer)))
            :by (:functional-instance lem/table$a::getp
                                      ,@fi-bindings)))))

      (local
        (defthm-fi remover-rec-fi
          t
          :rule-classes ()
          :theorem lem/table$a::remover-rec
          :bindings ,fi-bindings))

      (local
        (defthm remover-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,remover-rec
                                ,@(and key-fixer
                                       `(,key-fixer)))
            :by (:functional-instance lem/table$a::remover
                                      ,@fi-bindings)))))

      (local
        (defthm-fi count-fi
          t
          :rule-classes ()
          :theorem lem/table$a::count
          :bindings ,fi-bindings))

      (local
        (defthm-fi keys-rec-fi
          t
          :rule-classes ()
          :theorem lem/table$a::keys-rec
          :bindings ,fi-bindings))

      (local
        (defthm keys-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,keys-rec)
            :by (:functional-instance lem/table$a::keys
                                      ,@fi-bindings)))))

      (local
        (defthm-fi clear-fi
          t
          :rule-classes ()
          :theorem lem/table$a::clear
          :bindings ,fi-bindings))

      (local
        (defthm-fi init-fi
          t
          :rule-classes ()
          :theorem lem/table$a::init
          :bindings ,fi-bindings))

      (local
        (defthm equiv-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,accessor)
            :by (:functional-instance lem/table$a::equiv-rec
                                      ,@fi-bindings)))))

      (local
        (defthm equiv-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,keys
                                ,equiv-rec)
            :by (:functional-instance lem/table$a::equiv
                                      ,@fi-bindings)))))

      (local
        (defthm same-vals-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,accessor
                                ,same-vals)
            :by (:functional-instance lem/table$a::same-vals
                                      ,@fi-bindings))
           ("Subgoal 1"
            :in-theory (enable ,same-vals)))))

      (local
        (defthm copy-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,accessor
                                ,updater
                                ,@(and key-fixer
                                       `(,key-fixer))
                                ,@(and keys-fixer
                                       `(,keys-fixer))
                                ,@(and val-fixer
                                       `(,val-fixer))
                                ,@(and val-copy
                                       `(,val-copy)))
            :by (:functional-instance lem/table$a::copy-rec
                                      ,@fi-bindings)))))

      (local
        (defthm copy-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,keys
                                ,copy-rec)
            :by (:functional-instance lem/table$a::copy
                                      ,@fi-bindings)))))

      (local
        (defthm exportp-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            ,@(cond
                (val-export-p
                 `(:in-theory (disable ,val-export-p)))
                (val-recognizer
                 `(:in-theory (disable ,val-recognizer))))
            :by (:functional-instance lem/table$a::exportp-rec
                                      ,@fi-bindings)))))

      (local
        (defthm exportp-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,exportp-rec)
            :by (:functional-instance lem/table$a::exportp
                                      ,@fi-bindings)))))

      (local
        (defthm export-acc-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,accessor
                                ,@(cond
                                    (val-export
                                     `(,val-export))
                                    (val-fixer
                                     `(,val-fixer))))
            :by (:functional-instance lem/table$a::export-acc
                                      ,@fi-bindings)))))

      (local
        (defthm export-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,export-acc)
            :by (:functional-instance lem/table$a::export
                                      ,@fi-bindings)))))

      (local
        (defthm import-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,accessor
                                ,updater
                                ,@(cond
                                    (val-import
                                     `(,val-import))
                                    (val-fixer
                                     `(,val-fixer))))
            :by (:functional-instance lem/table$a::import-rec
                                      ,@fi-bindings)))))

      (local
        (defthm import-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,creator
                                ,fixer
                                ,exportp
                                ,import-rec)
            :by (:functional-instance lem/table$a::import
                                      ,@fi-bindings)))))

      (local
        (in-theory
          (current-theory 'acl2::ground-zero)))

      ;; Verify Guards
      (verify-guards ,recognizer
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::recognizer)
                                    ,@fi-bindings))))

      (verify-guards ,creator
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::creator)
                                    ,@fi-bindings))))

      (verify-guards ,fixer
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::fixer)
                                    ,@fi-bindings))))

      (verify-guards ,accessor-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::accessor-rec)
                                    ,@fi-bindings))))

      (verify-guards ,accessor
        :hints
        (("Goal"
          :use (:instance (:functional-instance (:guard-theorem lem/table$a::accessor)
                                                ,@fi-bindings)
                          (key ,key)
                          (table ,name)))))

      (verify-guards ,updater-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::updater-rec)
                                    ,@fi-bindings))))

      (verify-guards ,updater
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::updater)
                                    ,@fi-bindings))))

      (verify-guards ,boundp-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::boundp-rec)
                                    ,@fi-bindings))))

      (verify-guards ,boundp
        :hints
        (("Goal"
          :use (:instance (:functional-instance (:guard-theorem lem/table$a::boundp)
                                                ,@fi-bindings)
                          ,@(and key-fixer
                                 `((key ,key)))
                          (table ,name)))))

      (verify-guards ,getp
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::getp)
                                    ,@fi-bindings))))

      (verify-guards ,remover-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::remover-rec)
                                    ,@fi-bindings))))

      (verify-guards ,remover
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::remover)
                                    ,@fi-bindings))))

      (verify-guards ,count
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::count)
                                    ,@fi-bindings))))

      (verify-guards ,keys-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::keys-rec)
                                    ,@fi-bindings))))

      (verify-guards ,keys
        :hints
        (("Goal"
          :use (:instance (:functional-instance (:guard-theorem lem/table$a::keys)
                                                ,@fi-bindings)
                          (table ,name)))))

      (verify-guards ,clear
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::clear)
                                    ,@fi-bindings))))

      (verify-guards ,init
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::init)
                                    ,@fi-bindings))))

      (verify-guards ,equiv-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::equiv-rec)
                                    ,@fi-bindings))))

      (verify-guards ,equiv
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::equiv)
                                    ,@fi-bindings))))

      (verify-guards ,same-vals
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::same-vals)
                                    ,@fi-bindings))))

      (verify-guards ,copy-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::copy-rec)
                                    ,@fi-bindings))))

      (verify-guards ,copy
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::copy)
                                    ,@fi-bindings))))

      (verify-guards ,exportp-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::exportp-rec)
                                    ,@fi-bindings))))

      (verify-guards ,exportp
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::exportp)
                                    ,@fi-bindings))))

      (verify-guards ,export-acc
        :hints
        (("Goal"
          :use (:instance (:functional-instance (:guard-theorem lem/table$a::export-acc)
                                                ,@fi-bindings)
                          (keys ,keys)
                          (acc ,acc)
                          (table ,name)))))

      (verify-guards ,export
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::export)
                                    ,@fi-bindings))))

      (verify-guards ,import-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/table$a::import-rec)
                                    ,@fi-bindings))))

      (verify-guards ,import
        :hints
        (("Goal"
          :by (:instance (:functional-instance (:guard-theorem lem/table$a::import)
                                               ,@fi-bindings)
                         (table ,name)
                         (export ,x)))))

      ;; Return Values
      (defthm-fi ,booleanp-of-recognizer
        (booleanp (,recognizer ,name))
        :rule-classes
        ((:rewrite :corollary (equal (booleanp (,recognizer ,name)) t))
         (:type-prescription :typed-term (,recognizer ,name)))
        :theorem lem/table$a::booleanp-of-recognizer
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-cr
        (implies (,recognizer ,name)
                 (or (and (consp ,name)
                          (not (true-listp ,name)))
                     (and (symbolp ,name)
                          (not (equal ,name nil))
                          (not (equal ,name t)))))
        :rule-classes :compound-recognizer
        :theorem lem/table$a::recognizer-cr
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-creator
        (,recognizer (,creator))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,creator)) t))
         (:forward-chaining :trigger-terms ((,creator))))
        :theorem lem/table$a::recognizer-of-creator
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-fixer
        (,recognizer (,fixer ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,fixer ,name)) t))
         (:forward-chaining :trigger-terms ((,fixer ,name))))
        :theorem lem/table$a::recognizer-of-fixer
        :bindings ,fi-bindings)

      ,@(and val-recognizer
             `((defthm-fi ,val-recognizer-of-accessor
                 (,val-recognizer (,accessor ,key ,name))
                 :rule-classes
                 (:rewrite
                  (:forward-chaining :trigger-terms ((,accessor ,key ,name))))
                 :theorem lem/table$a::val-recognizer-of-accessor
                 :bindings ,fi-bindings)))

      (defthm-fi ,recognizer-of-updater
        (,recognizer (,updater ,key ,val ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,updater ,key ,val ,name)) t))
         (:forward-chaining :trigger-terms ((,updater ,key ,val ,name))))
        :theorem lem/table$a::recognizer-of-updater
        :bindings ,fi-bindings)

      (defthm-fi ,booleanp-of-boundp
        (booleanp (,boundp ,key ,name))
        :rule-classes
        ((:rewrite :corollary (equal (booleanp (,boundp ,key ,name)) t))
         (:type-prescription :typed-term (,boundp ,key ,name)))
        :theorem lem/table$a::booleanp-of-boundp
        :bindings ,fi-bindings)

      (defthm-fi ,getp-tp
        (and (consp (,getp ,key ,name))
             (true-listp (,getp ,key ,name)))
        :rule-classes :type-prescription
        :theorem lem/table$a::getp-tp
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-remover
        (,recognizer (,remover ,key ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,remover ,key ,name)) t))
         (:forward-chaining :trigger-terms ((,remover ,key ,name))))
        :theorem lem/table$a::recognizer-of-remover
        :bindings ,fi-bindings)

      (defthm-fi ,natp-of-count
        (natp (,count ,name))
        :rule-classes
        ((:rewrite :corollary (equal (natp (,count ,name)) t))
         (:type-prescription :typed-term (,count ,name)))
        :theorem lem/table$a::natp-of-count
        :bindings ,fi-bindings)

      (defthm-fi ,keys-recognizer-of-keys
        (,keys-recognizer (,keys ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,keys-recognizer (,keys ,name)) t))
         (:forward-chaining :trigger-terms ((,keys ,name))))
        :theorem lem/table$a::keys-recognizer-of-keys
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-clear
        (,recognizer (,clear ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,clear ,name)) t))
         (:forward-chaining :trigger-terms ((,clear ,name))))
        :theorem lem/table$a::recognizer-of-clear
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-init
        (,recognizer (,init ,ht-size ,rehash-size ,rehash-threshold ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,init ,ht-size ,rehash-size ,rehash-threshold ,name)) t))
         (:forward-chaining :trigger-terms ((,init ,ht-size ,rehash-size ,rehash-threshold ,name))))
        :theorem lem/table$a::recognizer-of-init
        :bindings ,fi-bindings)

      (defthm-fi ,booleanp-of-equiv
        (booleanp (,equiv ,name1 ,name2))
        :rule-classes
        ((:rewrite :corollary (equal (booleanp (,equiv ,name1 ,name2)) t))
         (:type-prescription :typed-term (,equiv ,name1 ,name2)))
        :theorem lem/table$a::booleanp-of-equiv
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-copy
        (,recognizer (,copy ,name1 ,name2))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,copy ,name1 ,name2)) t))
         (:forward-chaining :trigger-terms ((,copy ,name1 ,name2))))
        :theorem lem/table$a::recognizer-of-copy
        :bindings ,fi-bindings)

      (defthm-fi ,exportp-rec-tp
        (booleanp (,exportp-rec ,x))
        :rule-classes
        ((:rewrite :corollary (equal (booleanp (,exportp-rec ,x)) t))
         (:type-prescription :typed-term (,exportp-rec ,x)))
        :theorem lem/table$a::exportp-rec-tp
        :bindings ,fi-bindings)

      (defthm-fi ,exportp-rec-cr
        (implies (,exportp-rec ,x)
                 (true-listp ,x))
        :rule-classes :compound-recognizer
        :theorem lem/table$a::exportp-rec-cr
        :bindings ,fi-bindings)

      (defthm-fi ,mapp-when-exportp-rec
        (implies (,exportp-rec ,x)
                 (omap::mapp ,x))
        :rule-classes
        ((:rewrite :corollary (implies (,exportp-rec ,x)
                                       (equal (omap::mapp ,x) t)))
         (:forward-chaining :trigger-terms ((,exportp-rec ,x))))
        :theorem lem/table$a::mapp-when-exportp-rec
        :bindings ,fi-bindings)

      ,@(and (or key-recognizer
                 val-recognizer
                 val-export-p)
             `((defthm ,assoc-when-exportp-rec
                 (implies (,exportp-rec ,x)
                          (iff (omap::assoc ,key ,x)
                               (let ((,x (omap::assoc ,key ,x)))
                                 (and (consp ,x)
                                      ,@(and key-recognizer
                                             `((,key-recognizer ,key)))
                                      ,@(and (or val-export-p
                                                 val-recognizer)
                                             `((,(or val-export-p
                                                     val-recognizer)
                                                 (cdr ,x))))))))
                 :rule-classes
                 ((:rewrite :corollary (implies (and (,exportp-rec ,x)
                                                     ,(cond
                                                        ((and key-recognizer
                                                              (or val-recognizer
                                                                  val-export-p))
                                                         `(or (not (,key-recognizer ,key))
                                                              (not (,(or val-export-p
                                                                         val-recognizer)
                                                                     (cdr (omap::assoc ,key ,x))))))
                                                        (key-recognizer
                                                         `(not (,key-recognizer
                                                                ,key)))
                                                        (t ; (or val-export-p val-recognizer)
                                                         `(not (,(or val-export-p val-recognizer)
                                                                 (cdr (omap::assoc ,key ,x)))))))
                                                (not (omap::assoc ,key ,x)))))
                 :hints
                 (("Goal"
                   :use ((:instance (:functional-instance lem/table$a::assoc-when-exportp-rec
                                                          ,@fi-bindings)
                                    (x ,x)
                                    (key ,key))))))))

      (defthm-fi ,keys-recognizer-of-keys-when-exportp-rec
        (implies (,exportp-rec ,x)
                 (,keys-recognizer (omap::keys ,x)))
        :rule-classes
        ((:rewrite :corollary (implies (,exportp-rec ,x)
                                       (equal (,keys-recognizer (omap::keys ,x))
                                              t)))
         (:forward-chaining :trigger-terms ((,exportp-rec ,x))))
        :theorem lem/table$a::keys-recognizer-of-keys-when-exportp-rec
        :bindings ,fi-bindings)

      (defthm-fi ,exportp-tp
        (booleanp (,exportp ,export))
        :rule-classes
        ((:rewrite :corollary (equal (booleanp (,exportp ,export)) t))
         (:type-prescription :typed-term (,exportp ,export)))
        :theorem lem/table$a::exportp-tp
        :bindings ,fi-bindings)

      (defthm-fi ,exportp-cr
        (implies (,exportp ,export)
                 (and (consp ,export)
                      (true-listp ,export)))
        :rule-classes :compound-recognizer
        :theorem lem/table$a::exportp-cr
        :bindings ,fi-bindings)

      (defthm-fi ,exportp-of-export
        (,exportp (,export ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,exportp (,export ,name)) t))
         (:forward-chaining :trigger-terms ((,export ,name))))
        :theorem lem/table$a::exportp-of-export
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-import
        (,recognizer (,import ,export ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,import ,export ,name)) t))
         (:forward-chaining :trigger-terms ((,import ,export ,name))))
        :theorem lem/table$a::recognizer-of-import
        :bindings ,fi-bindings)

      ;; Congruences
      (defequiv ,equiv
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-is-an-equivalence
                                    ,@fi-bindings))))

      (defthmd ,equiv-def
        (equal (,equiv ,name1 ,name2)
               (equal (,fixer ,name1) (,fixer ,name2)))
        :rule-classes :definition
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-def
                                    ,@fi-bindings))))

      (defthm-fi ,equiv-when-equal-fixer
        (implies (equal (,fixer ,name1) (,fixer ,name2))
                 (,equiv ,name1 ,name2))
        :theorem lem/table$a::equiv-when-equal-fixer
        :bindings ,fi-bindings)

      (defthm-fi ,equiv-when-recognizer
        (implies (and (,recognizer ,name1)
                      (,recognizer ,name2))
                 (equal (,equiv ,name1 ,name2)
                        (equal ,name1 ,name2)))
        :theorem lem/table$a::equiv-when-recognizer
        :bindings ,fi-bindings)

      (defthm-fi ,fixer-when-recognizer
        (implies (,recognizer ,name)
                 (equal (,fixer ,name) ,name))
        :theorem lem/table$a::fixer-when-recognizer
        :bindings ,fi-bindings)

      (defthm-fi ,fixer-when-not-recognizer
        (implies (not (,recognizer ,name))
                 (equal (,fixer ,name) (,creator)))
        :theorem lem/table$a::fixer-when-not-recognizer
        :bindings ,fi-bindings)

      (defcong ,equiv equal (,fixer ,name) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-fixer-1
                                    ,@fi-bindings))))

      (defthm-fi ,fixer-mod-equiv
        (,equiv (,fixer ,name) ,name)
        :theorem lem/table$a::fixer-mod-equiv
        :bindings ,fi-bindings)

      ,@(and key-equiv
             `((defcong ,key-equiv equal (,accessor ,key ,name) 1
                 :hints
                 (("Goal"
                   :by (:functional-instance lem/table$a::key-equiv-implies-equal-accessor-1
                                             ,@fi-bindings))))))

      (defcong ,equiv equal (,accessor ,key ,name) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-accessor-2
                                    ,@fi-bindings))))

      ,@(and key-equiv
             `((defcong ,key-equiv equal (,updater ,key ,val ,name) 1
                 :hints
                 (("Goal"
                   :by (:functional-instance lem/table$a::key-equiv-implies-equal-updater-1
                                             ,@fi-bindings))))))

      ,@(and val-equiv
             `((defcong ,val-equiv equal (,updater ,key ,val ,name) 2
                 :hints
                 (("Goal"
                   :by (:functional-instance lem/table$a::val-equiv-implies-equal-updater-2
                                             ,@fi-bindings))))))

      (defcong ,equiv equal (,updater ,key ,val ,name) 3
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-updater-3
                                    ,@fi-bindings))))

      ,@(and key-equiv
             `((defcong ,key-equiv equal (,boundp ,key ,name) 1
                 :hints
                 (("Goal"
                   :by (:functional-instance lem/table$a::key-equiv-implies-equal-boundp-1
                                             ,@fi-bindings))))))

      (defcong ,equiv equal (,boundp ,key ,name) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-boundp-2
                                    ,@fi-bindings))))

      ,@(and key-equiv
             `((defcong ,key-equiv equal (,getp ,key ,name) 1
                 :hints
                 (("Goal"
                   :by (:functional-instance lem/table$a::key-equiv-implies-equal-getp-1
                                             ,@fi-bindings))))))

      (defcong ,equiv equal (,getp ,key ,name) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-getp-2
                                    ,@fi-bindings))))

      ,@(and key-equiv
             `((defcong ,key-equiv equal (,remover ,key ,name) 1
                 :hints
                 (("Goal"
                   :by (:functional-instance lem/table$a::key-equiv-implies-equal-remover-1
                                             ,@fi-bindings))))))

      (defcong ,equiv equal (,remover ,key ,name) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-remover-2
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,count ,name) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-count-1
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,keys ,name) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-keys-1
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,clear ,name) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-clear-1
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,init ,ht-size ,rehash-size ,rehash-threshold ,name) 4
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-init-4
                                    ,@fi-bindings))))

      (defcong ,keys-equiv equal (,copy-rec ,keys ,name1 ,name2) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::keys-equiv-implies-equal-copy-rec-1
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,copy-rec ,keys ,name1 ,name2) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-copy-rec-2
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,copy-rec ,keys ,name1 ,name2) 3
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-copy-rec-3
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,copy ,name1 ,name2) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-copy-1
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,copy ,name1 ,name2) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-copy-2
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,export ,name) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-export-1
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,import ,export ,name) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/table$a::equiv-implies-equal-import-2
                                    ,@fi-bindings))))

      ;; Keys
      ,@(and key-recognizer
             `((defthm-fi ,key-recognizer-when-in-keys
                 (implies (not (,key-recognizer ,key))
                          (not (set::in ,key (,keys ,name))))
                 :rule-classes
                 (:rewrite
                  (:forward-chaining :trigger-terms ((set::in ,key (,keys ,name)))
                                     :corollary (implies (set::in ,key (,keys ,name))
                                                         (,key-recognizer ,key))))
                 :theorem lem/table$a::key-recognizer-when-in-keys
                 :bindings ,fi-bindings)))

      (defthm-fi ,keys-of-creator
        (equal (,keys (,creator))
               ())
        :theorem lem/table$a::keys-of-creator
        :bindings ,fi-bindings)

      (defthm-fi ,emptyp-of-keys
        (equal (set::emptyp (,keys ,name))
               (,equiv ,name (,creator)))
        :rule-classes
        (:rewrite
         (:forward-chaining :corollary (implies (set::emptyp (,keys ,name))
                                                (,equiv ,name (,creator)))))
        :theorem lem/table$a::emptyp-of-keys
        :bindings ,fi-bindings)

      (defthm-fi ,keys-of-updater
        (equal (,keys (,updater ,key ,val ,name))
               (set::insert ,(if key-fixer
                                 `(,key-fixer ,key)
                                 key)
                            (,keys ,name)))
        :theorem lem/table$a::keys-of-updater
        :bindings ,fi-bindings)

      (defthm-fi ,insert-of-keys
        ,(if key-recognizer
             `(implies (,key-recognizer ,key)
                       (equal (set::insert ,key (,keys ,name))
                              (,keys (,updater ,key :ignore ,name))))
             `(equal (set::insert ,key (,keys ,name))
                     (,keys (,updater ,key :ignore ,name))))
        :rule-classes
        ((:rewrite :corollary ,(if key-recognizer
                                   `(implies (,key-recognizer ,key)
                                             (equal (set::insert ,key (,keys ,name))
                                                    (,keys (,updater (double-rewrite ,key)
                                                                     :ignore
                                                                     ,name))))
                                   `(equal (set::insert ,key (,keys ,name))
                                           (,keys (,updater (double-rewrite ,key)
                                                            :ignore
                                                            ,name))))))
        :theorem lem/table$a::insert-of-keys
        :bindings ,fi-bindings)

      (in-theory
        (disable ,insert-of-keys))

      (defthm-fi ,keys-of-remover
        (equal (,keys (,remover ,key ,name))
               (set::delete ,(if key-fixer
                                 `(,key-fixer ,key)
                                 key)
                            (,keys ,name)))
        :theorem lem/table$a::keys-of-remover
        :bindings ,fi-bindings)

      (defthm-fi ,delete-of-keys
        ,(if key-recognizer
             `(implies (,key-recognizer ,key)
                       (equal (set::delete ,key (,keys ,name))
                              (,keys (,remover ,key ,name))))
             `(equal (set::delete ,key (,keys ,name))
                     (,keys (,remover ,key ,name))))
        :rule-classes
        ((:rewrite :corollary ,(if key-recognizer
                                   `(implies (,key-recognizer ,key)
                                             (equal (set::delete ,key (,keys ,name))
                                                    (,keys (,remover (double-rewrite ,key)
                                                                     ,name))))
                                   `(equal (set::delete ,key (,keys ,name))
                                           (,keys (,remover (double-rewrite ,key)
                                                            ,name))))))
        :theorem lem/table$a::delete-of-keys
        :bindings ,fi-bindings)

      (in-theory
        (disable ,delete-of-keys))

      ;; Accessor
      (defthm-fi ,accessor-unbound
        (implies (not (,boundp ,key ,name))
                 (equal (,accessor ,key ,name)
                        ,(if val-creator
                             `(,val-creator)
                             default-val)))
        :theorem lem/table$a::accessor-unbound
        :bindings ,fi-bindings)

      (defthm-fi ,accessor-of-creator
        (equal (,accessor ,key (,creator))
               ,(if val-creator
                    `(,val-creator)
                    default-val))
        :theorem lem/table$a::accessor-of-creator
        :bindings ,fi-bindings)

      (defthm-fi ,accessor-of-updater
        (equal (,accessor ,key1 (,updater ,key2 ,val ,name))
               (if (,(or key-equiv 'equal) ,key1 ,key2)
                   ,(if val-fixer
                        `(,val-fixer ,val)
                        val)
                   (,accessor ,key1 ,name)))
        :theorem lem/table$a::accessor-of-updater
        :bindings ,fi-bindings)

      (defthm-fi ,accessor-of-remover
        (equal (,accessor ,key1 (,remover ,key2 ,name))
               (if (,(or key-equiv 'equal) ,key1 ,key2)
                   ,(if val-creator
                        `(,val-creator)
                        default-val)
                   (,accessor ,key1 ,name)))
        :theorem lem/table$a::accessor-of-remover
        :bindings ,fi-bindings)

      ;; Updater
      (defthm-fi ,updater-of-accessor
        (implies (,boundp ,key ,name)
                 (equal (,updater ,key (,accessor ,key ,name) ,name)
                        (,fixer ,name)))
        :theorem lem/table$a::updater-of-accessor
        :bindings ,fi-bindings)

      (defthm-fi ,updater-of-updater-same
        (implies (,(or key-equiv 'equal) ,key1 ,key2)
                 (equal (,updater ,key1 ,val1 (,updater ,key2 ,val2 ,name))
                        (,updater ,key1 ,val1 ,name)))
        :theorem lem/table$a::updater-of-updater-same
        :bindings ,fi-bindings)

      (defthm-fi ,updater-of-updater-diff
        (implies (not (,(or key-equiv 'equal) ,key1 ,key2))
                 (equal (,updater ,key1 ,val1 (,updater ,key2 ,val2 ,name))
                        (,updater ,key2 ,val2 (,updater ,key1 ,val1 ,name))))
        :rule-classes
        ((:rewrite :loop-stopper ((,key1 ,key2 ,updater))))
        :theorem lem/table$a::updater-of-updater-diff
        :bindings ,fi-bindings)

      (defthm-fi ,updater-of-remover
        (implies (,(or key-equiv 'equal) ,key1 ,key2)
                 (equal (,updater ,key1 ,val (,remover ,key2 ,name))
                        (,updater ,key1 ,val ,name)))
        :theorem lem/table$a::updater-of-remover
        :bindings ,fi-bindings)

      ;; Boundp
      (defthm-fi ,boundp-rw
        (equal (,boundp ,key ,name)
               (set::in ,(if key-fixer
                             `(,key-fixer ,key)
                             key)
                        (,keys ,name)))
        :theorem lem/table$a::boundp-rw
        :bindings ,fi-bindings)

      (defthm-fi ,in-of-keys
        ,(if key-recognizer
             `(implies (,key-recognizer ,key)
                       (equal (set::in ,key (,keys ,name))
                              (,boundp ,key ,name)))
             `(equal (set::in ,key (,keys ,name))
                     (,boundp ,key ,name)))
        :rule-classes
        ((:rewrite :corollary ,(if key-recognizer
                                   `(implies (,key-recognizer ,key)
                                             (equal (set::in ,key (,keys ,name))
                                                    (,boundp (double-rewrite ,key)
                                                             ,name)))
                                   `(equal (set::in ,key (,keys ,name))
                                           (,boundp (double-rewrite ,key)
                                                    ,name)))))
        :theorem lem/table$a::in-of-keys
        :bindings ,fi-bindings)

      (in-theory
        (disable ,in-of-keys))

      ;; Getp
      (defthm-fi ,getp-rw
        (equal (,getp ,key ,name)
               (mv (,accessor ,key ,name)
                   (,boundp ,key ,name)))
        :theorem lem/table$a::getp-rw
        :bindings ,fi-bindings)

      ;; Remover
      (defthm-fi ,remover-unbound
        (implies (not (,boundp ,key ,name))
                 (equal (,remover ,key ,name)
                        (,fixer ,name)))
        :theorem lem/table$a::remover-unbound
        :bindings ,fi-bindings)

      (defthm-fi ,remover-of-remover-same
        (implies (,(or key-equiv 'equal) ,key1 ,key2)
                 (equal (,remover ,key1 (,remover ,key2 ,name))
                        (,remover ,key1 ,name)))
        :theorem lem/table$a::remover-of-remover-same
        :bindings ,fi-bindings)

      (defthm-fi ,remover-of-remover-diff
        (implies (not (,(or key-equiv 'equal) ,key1 ,key2))
                 (equal (,remover ,key1 (,remover ,key2 ,name))
                        (,remover ,key2 (,remover ,key1 ,name))))
        :rule-classes
        ((:rewrite :loop-stopper ((,key1 ,key2 ,remover))))
        :theorem lem/table$a::remover-of-remover-diff
        :bindings ,fi-bindings)

      (defthm-fi ,remover-of-updater
        (equal (,remover ,key1 (,updater ,key2 ,val ,name))
               (if (,(or key-equiv 'equal) ,key1 ,key2)
                   (,remover ,key1 ,name)
                   (,updater ,key2 ,val (,remover ,key1 ,name))))
        :theorem lem/table$a::remover-of-updater
        :bindings ,fi-bindings)

      ;; Count
      (defthm-fi ,count-rw
        (equal (,count ,name)
               (set::cardinality (,keys ,name)))
        :theorem lem/table$a::count-rw
        :bindings ,fi-bindings)

      (defthm-fi ,cardinality-of-keys
        (equal (set::cardinality (,keys ,name))
               (,count ,name))
        :theorem lem/table$a::cardinality-of-keys
        :bindings ,fi-bindings)

      (in-theory
        (disable ,cardinality-of-keys))

      ;; Clear
      (defthm-fi ,clear-rw
        (equal (,clear ,name)
               (,creator))
        :theorem lem/table$a::clear-rw
        :bindings ,fi-bindings)

      ;; Init
      (defthm-fi ,init-rw
        (equal (,init ,ht-size ,rehash-size ,rehash-threshold ,name)
               (,creator))
        :theorem lem/table$a::init-rw
        :bindings ,fi-bindings)

      ;; Extensionality
      (defthmd ,extensionality
        (implies (and (,recognizer ,name1)
                      (,recognizer ,name2))
                 (equal (equal ,name1 ,name2)
                        (and (,keys-equiv (,keys ,name1) (,keys ,name2))
                             (let ((,key (,table-key ,name1 ,name2)))
                               (,(or val-equiv 'equal)
                                 (,accessor ,key ,name1)
                                 (,accessor ,key ,name2))))))
        :rule-classes
        ((:rewrite :corollary
                   (implies (or (,recognizer ,name1)
                                (,recognizer ,name2))
                            (equal (equal ,name1 ,name2)
                                   (and (,recognizer ,name1)
                                        (,recognizer ,name2)
                                        (equal (,keys (double-rewrite ,name1))
                                               (,keys (double-rewrite ,name2)))
                                        (let ((,key (,table-key ,name1 ,name2)))
                                          (equal (,accessor ,key ,name1)
                                                 (,accessor ,key ,name2))))))))
        :hints
        (("Goal"
          :use ((:instance (:functional-instance lem/table$a::table-extensionality
                                                 ,@fi-bindings)
                           (table1 ,name1)
                           (table2 ,name2))))))

      (defthm-fi ,copy-rw
        (equal (,copy ,name1 ,name2)
               (,fixer ,name2))
        :theorem lem/table$a::copy-rw
        :bindings ,fi-bindings)

      (defthm-fi ,import-ignores-2
        (equal (,import ,export ,name)
               (,import ,export :ignore))
        :rule-classes
        ((:rewrite :corollary (implies (syntaxp (not (equal ,name '':ignore)))
                                       (equal (,import ,export ,name)
                                              (,import ,export :ignore)))))
        :theorem lem/table$a::import-ignores-2
        :bindings ,fi-bindings)

      (defthm-fi ,export-of-import
        (implies (,exportp ,export)
                 (equal (,export (,import ,export ,name))
                        ,export))
        :theorem lem/table$a::export-of-import
        :bindings ,fi-bindings)

      (defthm-fi ,import-of-export
        (equal (,import (,export ,name1) ,name2)
               (,fixer ,name1))
        :theorem lem/table$a::import-of-export
        :bindings ,fi-bindings))))


;;;; `DEFTABLE$A-FN'
(defun deftable$a-fn (form debug)
  (declare (xargs :mode :program
                  :guard (true-listp form)))
  `(with-output
     ,@(and (not debug)
            *constructor-output*)
     (make-event
       (b* (((mv tmp property) (deftable$a/parse-form ',form state))

            (name (access table$a-property property :name))
            (val-stobj-property (cdr (assoc :val-stobj-property tmp)))
            (pkg-witness (access table$a-property property :pkg-witness))

            (begin-label (symbolicate$ pkg-witness name "-BEGIN"))
            (end-label (symbolicate$ pkg-witness name "-END"))
            (theory (access table$a-property property :theory))
            (exportp (access table$a-property property :exportp))
            (exportp-rec (symbolicate$ pkg-witness exportp "-REC")))

         `(progn
            (deflabel ,begin-label)

            ,@(let ((default-val (access table$a-property
                                         property
                                         :default-val))
                    (default-val-val (cdr (assoc :default-val-val tmp))))
                (and (not val-stobj-property)
                     (not (getpropc default-val 'acl2::const))
                     `((defconst ,default-val ,default-val-val))))

            (encapsulate ()

              ,@(deftable$a/key-val-constraints tmp property)

              (local
                (deflabel end-of-prologue))

              (local
                (include-book "projects/atomic-stobjs/lemmas/table/a" :dir :system))

              (local
                (table acl2::theory-invariant-table nil nil :clear))

              (local
                (in-theory
                  (union-theories (current-theory 'acl2::ground-zero)
                                  (set-difference-theories
                                   (current-theory 'end-of-prologue)
                                   (current-theory ',begin-label)))))

              ,@(let ((val-absstobj-info (cdr (assoc :val-absstobj-info tmp))))
                  (and val-absstobj-info
                       `((local
                           (in-theory
                             (enable ,@(strip-cars (cdr val-absstobj-info))))))))

              ,@(let ((val-recognizer (access table$a-property property :val-recognizer)))
                  (and val-recognizer
                       `((local
                           (in-theory
                             (enable (:e ,val-recognizer)))))))

              (local
                (in-theory
                  (e/d (set::tail-count)
                       (,@(let ((key-recognizer (access table$a-property property :key-recognizer))
                                (key-fixer (access table$a-property property :key-fixer))
                                (key-equiv (access table$a-property property :key-equiv)))
                            (and key-recognizer
                                 key-fixer
                                 key-equiv
                                 (list key-recognizer
                                       key-fixer
                                       key-equiv)))
                          ,@(let ((val-recognizer (access table$a-property property :val-recognizer))
                                  (val-fixer (access table$a-property property :val-fixer))
                                  (val-equiv (access table$a-property property :val-equiv)))
                              (and val-recognizer
                                   val-fixer
                                   val-equiv
                                   (list val-recognizer
                                         val-fixer
                                         val-equiv)))))))

              ,@(deftable$a/make-defuns tmp property)

              ,@(deftable$a/make-theorems tmp property))

            (deflabel ,end-label)

            (deftheory-static ,theory
              (union-theories
               (strip-theory
                (set-difference-theories
                 (current-theory ',end-label)
                 (current-theory ',begin-label)))
               '((:e ,exportp-rec)
                 (:e ,exportp))))

            (in-theory
              (union-theories (current-theory ',begin-label)
                              (theory ',theory)))

            (table stobj$a ',name ',property))))))


;;;; `DEFTABLE$A'
(defmacro deftable$a
    (&whole form
       name
     &key
       (key-recognizer 'nil)
       (key-fixer 'nil)
       (key-equiv 'nil)

       (keys-recognizer 'nil)
       (keys-fixer 'nil)
       (keys-equiv 'nil)

       (val-type 'nil)
       (default-val 'nil)
       (val-recognizer 'nil)
       (val-fixer 'nil)
       (val-equiv 'nil)

       (recognizer 'nil)
       (creator 'nil)
       (fixer 'nil)
       (equiv 'nil)
       (accessor 'nil)
       (updater 'nil)
       (boundp 'nil)
       (getp 'nil)
       (remover 'nil)
       (count 'nil)
       (keys 'nil)
       (clear 'nil)
       (init 'nil)
       (copy 'nil)
       (exportp 'nil)
       (export 'nil)
       (import 'nil)

       (pkg-witness 'nil)
       (debug 'nil))

  (declare (xargs :guard t)
           (ignore name
                   key-recognizer key-fixer key-equiv
                   keys-recognizer keys-fixer keys-equiv

                   val-type default-val val-recognizer
                   val-fixer val-equiv

                   recognizer
                   creator
                   fixer
                   equiv
                   accessor
                   updater
                   boundp
                   getp
                   remover
                   count
                   keys
                   clear
                   init
                   copy
                   exportp
                   export
                   import

                   pkg-witness))
  (deftable$a-fn form debug))
