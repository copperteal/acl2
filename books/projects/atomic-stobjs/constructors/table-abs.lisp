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

(include-book "std/util/bstar" :dir :system)
(include-book "std/stobjs/absstobjs" :dir :system)
(include-book "std/osets/top" :dir :system)
(include-book "std/omaps/top" :dir :system)

(include-book "../utilities/top")
(include-book "../lemmas/table/oset-defuns")


;;;; `DEFTABLE$ABS/PARSE-FORM'
(defun deftable$abs/parse-form (form state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (true-listp form)))
  (b* (((list* & name kvl) form)
       ((unless (legal-variablep name))
        (mv-er 2 hard 'deftable$abs
               "Invalid stobj name: ~x0." name))
       ((unless (keyword-value-listp kvl))
        (mv-er 2 hard 'deftable$abs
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
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." recognizer))
       (creator (let ((creator (assoc-keyword :creator kvl)))
                  (if creator
                      (second creator)
                      (symbolicate$ pkg-witness "CREATE-" name))))
       ((unless (legal-variablep creator))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." creator))
       (clear (let ((clear (assoc-keyword :clear kvl)))
                (if clear
                    (second clear)
                    (symbolicate$ pkg-witness name "-CLR"))))
       ((unless (legal-variablep clear))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." clear))
       (fixer (let ((fixer (assoc-keyword :fixer kvl)))
                (if fixer
                    (second fixer)
                    (symbolicate$ pkg-witness name "-FIX"))))
       ((unless (legal-variablep fixer))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." fixer))
       (equiv (let ((equiv (assoc-keyword :equiv kvl)))
                (if equiv
                    (second equiv)
                    (symbolicate$ pkg-witness name "-EQV"))))
       ((unless (legal-variablep equiv))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." equiv))
       (accessor (let ((accessor (assoc-keyword :accessor kvl)))
                   (if accessor
                       (second accessor)
                       (symbolicate$ pkg-witness name "-GET"))))
       ((unless (legal-variablep accessor))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." accessor))
       (updater (let ((updater (assoc-keyword :updater kvl)))
                  (if updater
                      (second updater)
                      (symbolicate$ pkg-witness name "-PUT"))))
       ((unless (legal-variablep updater))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." updater))
       (boundp (let ((boundp (assoc-keyword :boundp kvl)))
                 (if boundp
                     (second boundp)
                     (symbolicate$ pkg-witness name "-BNDP"))))
       ((unless (legal-variablep boundp))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." boundp))
       (getp (let ((getp (assoc-keyword :getp kvl)))
               (if getp
                   (second getp)
                   (symbolicate$ pkg-witness name "-GETP"))))
       ((unless (legal-variablep getp))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." getp))
       (remover (let ((remover (assoc-keyword :remover kvl)))
                  (if remover
                      (second remover)
                      (symbolicate$ pkg-witness name "-REM"))))
       ((unless (legal-variablep remover))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." remover))
       (count (let ((count (assoc-keyword :count kvl)))
                (if count
                    (second count)
                    (symbolicate$ pkg-witness name "-CNT"))))
       ((unless (legal-variablep count))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." count))
       (keys (let ((keys (assoc-keyword :keys kvl)))
               (if keys
                   (second keys)
                   (symbolicate$ pkg-witness name "-KEYS"))))
       ((unless (legal-variablep keys))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." keys))
       (init (let ((init (assoc-keyword :init kvl)))
               (if init
                   (second init)
                   (symbolicate$ pkg-witness name "-INIT"))))
       ((unless (legal-variablep init))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." init))
       (copy (let ((copy (assoc-keyword :copy kvl)))
               (if copy
                   (second copy)
                   (symbolicate$ pkg-witness name "-COPY"))))
       ((unless (legal-variablep copy))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." copy))
       (export (let ((export (assoc-keyword :export kvl)))
                 (if export
                     (second export)
                     (symbolicate$ pkg-witness name "-EXPORT"))))
       ((unless (legal-variablep export))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." export))
       (import (let ((import (assoc-keyword :import kvl)))
                 (if import
                     (second import)
                     (symbolicate$ pkg-witness name "-IMPORT"))))
       ((unless (legal-variablep import))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not a legal variable name." import))

       (debug (let ((debug (assoc-keyword :debug kvl)))
                (and debug
                     (second debug))))
       ((unless (booleanp debug))
        (mv-er 2 hard 'deftable$abs
               "If provided, ~x0 must be boolean." :debug))
       (executable (let ((executable (assoc-keyword :executable kvl)))
                     (and executable
                          (second executable))))
       ((unless (booleanp executable))
        (mv-er 2 hard 'deftable$abs
               "If provided, ~x0 must be boolean." :executable))
       (attachable (let ((attachable (assoc-keyword :attachable kvl)))
                     (and attachable
                          (second attachable))))
       ((unless (booleanp attachable))
        (mv-er 2 hard 'deftable$abs
               "If provided, ~x0 must be boolean." :attachable))

       (logic (let ((logic (assoc-keyword :logic kvl)))
                (if logic
                    (second logic)
                    (symbolicate$ pkg-witness name "$A"))))
       (stobj$a-property (stobj$a-property logic (w state)))
       ((unless (and stobj$a-property
                     (table$a-property-p stobj$a-property)))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not the name of a known logical table interface."
               logic))
       (exec (let ((exec (assoc-keyword :exec kvl)))
               (if exec
                   (second exec)
                   (symbolicate$ pkg-witness name "$C"))))
       (stobj$c-property (stobj$c-property exec (w state)))
       ((unless (and stobj$c-property
                     (table$c-property-p stobj$c-property)))
        (mv-er 2 hard 'deftable$abs
               "~x0 is not the name of a known concrete table."
               exec))

       (val-type (access table$a-property stobj$a-property :val-type))
       (val-stobj-property (and val-type
                                (getpropc val-type 'acl2::stobj)))
       (val-absstobj-info (and val-stobj-property
                               (getpropc val-type 'acl2::absstobj-info)))
       (val-stobj$abs-property (stobj$abs-property val-type (w state)))
       (val$a (access stobj$abs-property val-stobj$abs-property :name$a))
       (val-stobj$a-property (stobj$a-property val$a (w state)))
       (val-recognizer (if val-stobj$abs-property
                           (access stobj$abs-property val-stobj$abs-property :recognizer)
                           (access table$a-property stobj$a-property :val-recognizer)))
       (val-creator (and val-stobj$abs-property
                         (access stobj$abs-property val-stobj$abs-property :creator)))
       (val-fixer (if val-stobj$abs-property
                      (access stobj$abs-property val-stobj$abs-property :fixer)
                      (access table$a-property stobj$a-property :val-fixer)))
       (val-equiv (if val-stobj$abs-property
                      (access stobj$abs-property val-stobj$abs-property :equiv)
                      (access table$a-property stobj$a-property :val-equiv)))
       (val-copy (and val-stobj$abs-property
                      (access stobj$abs-property val-stobj$abs-property :copy)))
       (val-export (and val-stobj$abs-property
                        (access stobj$abs-property val-stobj$abs-property :export)))
       (val-import (and val-stobj$abs-property
                        (access stobj$abs-property val-stobj$abs-property :import)))

       (%name (symbolicate$ pkg-witness "%" name)))

    (mv (list (cons :val-stobj-property val-stobj-property)
              (cons :val-absstobj-info val-absstobj-info)
              (cons :val-stobj$abs-property val-stobj$abs-property)
              (cons :val-stobj$a-property val-stobj$a-property)
              (cons :val-recognizer val-recognizer)
              (cons :val-creator val-creator)
              (cons :val-fixer val-fixer)
              (cons :val-equiv val-equiv)
              (cons :val-copy val-copy)
              (cons :val-export val-export)
              (cons :val-import val-import)
              (cons :executable executable)
              (cons :attachable attachable)
              (cons :debug debug)
              (cons :property$a stobj$a-property)
              (cons :property$c stobj$c-property)
              (cons :%name %name)
              (cons :%recognizer (symbolicate$ pkg-witness %name (make-predicate-suffix %name)))
              (cons :%creator (symbolicate$ pkg-witness "CREATE-" %name))
              (cons :%accessor (symbolicate$ pkg-witness %name "-GET"))
              (cons :%updater (symbolicate$ pkg-witness %name "-PUT"))
              (cons :%boundp (symbolicate$ pkg-witness %name "-BNDP"))
              (cons :%getp (symbolicate$ pkg-witness %name "-GETP"))
              (cons :%remover (symbolicate$ pkg-witness %name "-REM"))
              (cons :%count (symbolicate$ pkg-witness %name "-CNT"))
              (cons :%keys (symbolicate$ pkg-witness %name "-KEYS"))
              (cons :%clear (symbolicate$ pkg-witness %name "-CLR"))
              (cons :%init (symbolicate$ pkg-witness %name "-INIT")))
        (make table$abs-property
              :name name
              :name$a logic
              :name$c exec
              :corr (symbolicate$ pkg-witness name "$CORR")
              :recognizer recognizer
              :creator creator
              :clear clear
              :fixer fixer
              :equiv equiv
              :accessor accessor
              :updater updater
              :boundp boundp
              :getp getp
              :remover remover
              :count count
              :keys keys
              :init init
              :copy copy
              :export export
              :import import

              :theory (symbolicate$ pkg-witness name "-THEORY")
              :pkg-witness pkg-witness))))


;;;; `DEFTABLE$ABS/KEY-VAL-CONSTRAINTS'
(defun deftable$abs/key-val-constraints (tmp property$c property$a property$abs)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (table$c-property-p property$c)
                              (table$a-property-p property$a)
                              (table$abs-property-p property$abs)))
           (ignore property$c property$abs))
  (b* ((key-recognizer$a (access table$a-property property$a :key-recognizer))
       (key-fixer$a (access table$a-property property$a :key-fixer))
       (key-equiv$a (access table$a-property property$a :key-equiv))

       (keys-recognizer$a (access table$a-property property$a :keys-recognizer))
       (keys-fixer$a (access table$a-property property$a :keys-fixer))
       (keys-equiv$a (access table$a-property property$a :keys-equiv))

       (default-val$a (access table$a-property property$a :default-val))
       (val-recognizer$a (access table$a-property property$a :val-recognizer))
       (val-creator$a (access table$a-property property$a :val-creator))
       (val-fixer$a (access table$a-property property$a :val-fixer))
       (val-equiv$a (access table$a-property property$a :val-equiv))
       (val-stobj$a-property (cdr (assoc :val-stobj$a-property tmp)))
       (val-copy$a (access stobj$a-property val-stobj$a-property :copy))
       (val-export-p$a (access stobj$a-property val-stobj$a-property :exportp))
       (val-export$a (access stobj$a-property val-stobj$a-property :export))
       (val-import$a (access stobj$a-property val-stobj$a-property :import)))
    (append
     (and key-recognizer$a
          key-fixer$a
          key-equiv$a
          `((local
              (defthm key-recognizer$a-of-key-fixer$a
                (,key-recognizer$a (,key-fixer$a key))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,key-fixer$a key))))))

            (local
              (defthm key-fixer$a-when-key-recognizer$a
                (implies (,key-recognizer$a key)
                         (equal (,key-fixer$a key)
                                key))))

            (local
              (defthm key-equiv$a-rw
                (equal (,key-equiv$a key1 key2)
                       (equal (,key-fixer$a key1)
                              (,key-fixer$a key2)))))

            (local
              (defequiv ,key-equiv$a))))

     (and keys-recognizer$a
          keys-fixer$a
          keys-equiv$a
          `((local
              (defthm keys-fixer$a-when-keys-recognizer$a
                (equal (,keys-fixer$a keys)
                       (if (,keys-recognizer$a keys)
                           keys
                           ()))))

            (local
              (defthm keys-equiv$a-rw
                (equal (,keys-equiv$a keys1 keys2)
                       (equal (,keys-fixer$a keys1)
                              (,keys-fixer$a keys2)))))

            (local
              (defequiv ,keys-equiv$a))))

     (and keys-recognizer$a
          keys-fixer$a
          keys-equiv$a
          key-recognizer$a
          key-fixer$a
          key-equiv$a
          `((local
              (defthm setp-when-keys-recognizer$a
                (implies (,keys-recognizer$a keys)
                         (set::setp keys))))

            (local
              (defthm key-recognizer$a-of-head-when-keys-recognizer$a
                (implies (and (not (set::emptyp keys))
                              (,keys-recognizer$a keys))
                         (,key-recognizer$a (set::head keys)))))

            (local
              (defthm keys-recognizer$a-of-tail
                (implies (and (not (set::emptyp keys))
                              (,keys-recognizer$a keys))
                         (,keys-recognizer$a (set::tail keys)))))))

     (and val-recognizer$a
          val-fixer$a
          val-equiv$a
          `((local
              (defthm val-recognizer$a-of-default-val$a
                (,val-recognizer$a ,(if val-creator$a
                                        `(,val-creator$a)
                                        default-val$a))
                :rule-classes
                ,(and val-creator$a
                      `((:forward-chaining :trigger-terms ((,val-creator$a)))))))

            (local
              (defthm val-recognizer$a-of-val-fixer$a
                (,val-recognizer$a (,val-fixer$a val))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,val-fixer$a val))))))

            (local
              (defthm val-fixer$a-when-val-recognizer$a
                (implies (,val-recognizer$a val)
                         (equal (,val-fixer$a val)
                                val))))

            (local
              (defthm val-equiv$a-rw
                (equal (,val-equiv$a val1 val2)
                       (equal (,val-fixer$a val1)
                              (,val-fixer$a val2)))))

            (local
              (defequiv ,val-equiv$a))))

     (and val-copy$a
          val-fixer$a
          `((local
              (defthm val-copy$a-rw
                (equal (,val-copy$a val1 val2)
                       (,val-fixer$a val2))))))

     (and val-recognizer$a
          val-fixer$a
          val-equiv$a
          val-export-p$a
          val-export$a
          val-import$a
          `((local
              (defthm val-export-p$a-of-val-export$a
                (,val-export-p$a (,val-export$a val))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,val-export$a val))))))

            (local
              (defcong ,val-equiv$a equal (,val-export$a val) 1))

            (local
              (defthm val-recognizer$a-of-val-import$a
                (,val-recognizer$a (,val-import$a export val))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,val-import$a export val))))))

            (local
              (defcong ,val-equiv$a equal (,val-import$a export val) 2))

            (local
              (defthm val-import$a-ignores-2
                (equal (,val-import$a export val)
                       (,val-import$a export :ignore))
                :rule-classes
                ((:rewrite :corollary (implies (syntaxp (not (equal val '':ignore)))
                                               (equal (,val-import$a export val)
                                                      (,val-import$a export :ignore)))))))

            (local
              (defthm val-export$a-of-val-import$a
                (implies (,val-export-p$a export)
                         (equal (,val-export$a (,val-import$a export val))
                                export))))

            (local
              (defthm val-import$a-of-val-export$a
                (equal (,val-import$a (,val-export$a val1) val2)
                       (,val-fixer$a val1)))))))))


;;;; `DEFTABLE$ABS/MAKE-CORR'
(defun deftable$abs/make-corr (property$c property$a property$abs)
  (declare (xargs :mode :program
                  :guard (and (table$c-property-p property$c)
                              (table$a-property-p property$a)
                              (table$abs-property-p property$abs))))
  (b* ((name$c (access table$c-property property$c :name))
       (recognizer$c (access table$c-property property$c :recognizer))
       (creator$c (access table$c-property property$c :creator))
       (keys$c (access table$c-property property$c :keys))
       (accessor$c (access table$c-property property$c :accessor))
       (updater$c (access table$c-property property$c :updater))
       (remover$c (access table$c-property property$c :remover))

       (name$a (access table$a-property property$a :name))
       (recognizer$a (access table$a-property property$a :recognizer))
       (creator$a (access table$a-property property$a :creator))
       (keys$a (access table$a-property property$a :keys))
       (accessor$a (access table$a-property property$a :accessor))
       (updater$a (access table$a-property property$a :updater))
       (remover$a (access table$a-property property$a :remover))
       (key-recognizer$a (access table$a-property property$a :key-recognizer))
       (val-recognizer$a (access table$a-property property$a :val-recognizer))

       (pkg-witness (access table$abs-property property$abs :pkg-witness))
       (corr (access table$abs-property property$abs :corr))
       (corr-contents (symbolicate$ pkg-witness corr "-CONTENTS"))
       (corr-wit (symbolicate$ pkg-witness corr "-WIT"))
       (corr-contents-necc (symbolicate$ pkg-witness corr-contents "-NECC"))

       (key (symbolicate$ pkg-witness "KEY"))
       (val (symbolicate$ pkg-witness "VAL")))

    `((defun-sk ,corr-contents (,name$c ,name$a)
        (declare (xargs :stobjs ,name$c
                        :guard (,recognizer$a ,name$a)))
        (forall ,key
          ,(if key-recognizer$a
               `(if (,key-recognizer$a ,key)
                    (non-exec (equal (,accessor$c ,key ,name$c)
                                     (,accessor$a ,key ,name$a)))
                    t)
               `(non-exec (equal (,accessor$c ,key ,name$c)
                                 (,accessor$a ,key ,name$a)))))
        :skolem-name ,corr-wit)

      (local
        (in-theory
          (disable ,corr-contents
                   ,corr-contents-necc)))

      (local
        (defun find-match$corr-contents (lval clause)
          (declare (xargs :guard (pseudo-term-listp clause)))
          (b* (((when (atom clause))
                (mv t nil))
               (term (car clause))
               ((unless (and (consp term)
                             (symbolp (car term))
                             (eq (car term) 'not)))
                (find-match$corr-contents lval (cdr clause)))
               (subterm (cadr term))
               ((when (and (consp subterm)
                           (symbolp (car subterm))
                           (eq (car subterm) ',corr-contents)
                           (equal (cadr subterm) lval)))
                (mv nil (caddr subterm))))
            (find-match$corr-contents lval (cdr clause)))))

      (local
        (defun find-match$corr (lval mfc state)
          (declare (xargs :stobjs state)
                   (ignore state))
          (b* ((clause (mfc-clause mfc))
               ((mv erp rval)
                (find-match$corr-contents lval clause))
               ((when erp)
                nil))
            `((,',name$a . ,rval)))))

      (local
        (defthm corr-contents-free
          (implies ,(if key-recognizer$a
                        `(and (,key-recognizer$a ,key)
                              (,corr-contents ,name$c ,name$a))
                        `(,corr-contents ,name$c ,name$a))
                   (equal (,accessor$c ,key ,name$c)
                          (,accessor$a ,key ,name$a)))
          :rule-classes
          ((:rewrite :corollary (implies (and ,@(and key-recognizer$a
                                                     `((,key-recognizer$a ,key)))
                                              (bind-free (find-match$corr ,name$c mfc state)
                                                         (,name$a))
                                              (,corr-contents ,name$c ,name$a))
                                         (equal (,accessor$c ,key ,name$c)
                                                (,accessor$a (double-rewrite ,key)
                                                             (double-rewrite ,name$a))))))
          :hints
          (("Goal"
            :use ,corr-contents-necc))))

      (defun-nx ,corr (,name$c ,name$a)
        (declare (xargs :stobjs ,name$c
                        :guard (,recognizer$a ,name$a)))
        (and (,recognizer$c ,name$c)
             (,recognizer$a ,name$a)
             (equal (,keys$c ,name$c)
                    (,keys$a ,name$a))
             (,corr-contents ,name$c ,name$a)))

      (local
        (defthm creator{correspondence}-lemma
          (,corr-contents (,creator$c)
                          (,creator$a))
          :hints
          (("Goal"
            :expand ((,corr-contents (,creator$c)
                                     (,creator$a)))))))

      (local
        (defthm updater{correspondence}-lemma
          (implies (and (,recognizer$c ,name$c)
                        (,recognizer$a ,name$a)
                        (equal (,keys$c ,name$c)
                               (,keys$a ,name$a))
                        (,corr-contents ,name$c ,name$a)
                        ,@(and key-recognizer$a
                               `((,key-recognizer$a ,key)))
                        ,@(and val-recognizer$a
                               `((,val-recognizer$a ,val))))
                   (,corr-contents (,updater$c ,key ,val ,name$c)
                                   (,updater$a ,key ,val ,name$a)))
          :hints
          (("Goal"
            :expand ((,corr-contents (,updater$c ,key ,val ,name$c)
                                     (,updater$a ,key ,val ,name$a)))))))

      (local
        (defthm remover{correspondence}-lemma
          (implies (and (,recognizer$c ,name$c)
                        (,recognizer$a ,name$a)
                        (equal (,keys$c ,name$c)
                               (,keys$a ,name$a))
                        (,corr-contents ,name$c ,name$a)
                        ,@(and key-recognizer$a
                               `((,key-recognizer$a ,key))))
                   (,corr-contents (,remover$c ,key ,name$c)
                                   (,remover$a ,key ,name$a)))
          :hints
          (("Goal"
            :expand ((,corr-contents (,remover$c ,key ,name$c)
                                     (,remover$a ,key ,name$a))))))))))


;;;; `DEFTABLE$ABS/MAKE-DEFABSSTOBJ-FORM'
(defun deftable$abs/make-defabsstobj-form (tmp property$c property$a property$abs)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (table$c-property-p property$c)
                              (table$a-property-p property$a)
                              (table$abs-property-p property$abs))))
  (b* ((name$c (access table$c-property property$c :name))
       (recognizer$c (access table$c-property property$c :recognizer))
       (creator$c (access table$c-property property$c :creator))
       (accessor$c (access table$c-property property$c :accessor))
       (updater$c (access table$c-property property$c :updater))
       (boundp$c (access table$c-property property$c :boundp))
       (getp$c (access table$c-property property$c :getp))
       (remover$c (access table$c-property property$c :remover))
       (count$c (access table$c-property property$c :count))
       (keys$c (access table$c-property property$c :keys))
       (clear$c (access table$c-property property$c :clear))
       (init$c (access table$c-property property$c :init))

       (recognizer$a (access table$a-property property$a :recognizer))
       (creator$a (access table$a-property property$a :creator))
       (accessor$a (access table$a-property property$a :accessor))
       (updater$a (access table$a-property property$a :updater))
       (boundp$a (access table$a-property property$a :boundp))
       (getp$a (access table$a-property property$a :getp))
       (remover$a (access table$a-property property$a :remover))
       (count$a (access table$a-property property$a :count))
       (keys$a (access table$a-property property$a :keys))
       (clear$a (access table$a-property property$a :clear))
       (init$a (access table$a-property property$a :init))

       (name (access table$abs-property property$abs :name))
       (corr (access table$abs-property property$abs :corr))
       (recognizer (access table$abs-property property$abs :recognizer))
       (creator (access table$abs-property property$abs :creator))
       (accessor (access table$abs-property property$abs :accessor))
       (updater (access table$abs-property property$abs :updater))
       (boundp (access table$abs-property property$abs :boundp))
       (getp (access table$abs-property property$abs :getp))
       (remover (access table$abs-property property$abs :remover))
       (count (access table$abs-property property$abs :count))
       (keys (access table$abs-property property$abs :keys))
       (clear (access table$abs-property property$abs :clear))
       (init (access table$abs-property property$abs :init))

       (%name (cdr (assoc :%name tmp)))
       (%recognizer (cdr (assoc :%recognizer tmp)))
       (%creator (cdr (assoc :%creator tmp)))
       (%accessor (cdr (assoc :%accessor tmp)))
       (%updater (cdr (assoc :%updater tmp)))
       (%boundp (cdr (assoc :%boundp tmp)))
       (%getp (cdr (assoc :%getp tmp)))
       (%remover (cdr (assoc :%remover tmp)))
       (%count (cdr (assoc :%count tmp)))
       (%keys (cdr (assoc :%keys tmp)))
       (%clear (cdr (assoc :%clear tmp)))
       (%init (cdr (assoc :%init tmp)))
       (executable (cdr (assoc :executable tmp)))
       (attachable (cdr (assoc :attachable tmp)))
       (val-stobj-property (cdr (assoc :val-stobj-property tmp))))

    `((defabsstobj-events ,name
        :foundation ,name$c
        :recognizer (,recognizer :logic ,recognizer$a
                                 :exec ,recognizer$c)
        :creator (,creator :logic ,creator$a
                           :exec ,creator$c)
        :corr-fn ,corr
        :non-executable ,(not executable)
        :attachable ,attachable
        :exports ((,accessor :logic ,accessor$a
                             :exec ,accessor$c
                             ,@(and val-stobj-property
                                    `(:updater ,updater)))
                  (,updater :logic ,updater$a
                            :exec ,updater$c)
                  (,boundp :logic ,boundp$a
                           :exec ,boundp$c)
                  (,getp :logic ,getp$a
                         :exec ,getp$c)
                  (,remover :logic ,remover$a
                            :exec ,remover$c)
                  (,count :logic ,count$a
                          :exec ,count$c)
                  (,keys :logic ,keys$a
                         :exec ,keys$c)
                  (,clear :logic ,clear$a
                          :exec ,clear$c)
                  (,init :logic ,init$a
                         :exec ,init$c)))

      (defabsstobj ,%name
        :foundation ,name$c
        :recognizer (,%recognizer :logic ,recognizer$a
                                  :exec ,recognizer$c)
        :creator (,%creator :logic ,creator$a
                            :exec ,creator$c)
        :corr-fn ,corr
        :congruent-to ,name
        :non-executable t
        :exports ((,%accessor :logic ,accessor$a
                              :exec ,accessor$c
                              ,@(and val-stobj-property
                                     `(:updater ,%updater)))
                  (,%updater :logic ,updater$a
                             :exec ,updater$c)
                  (,%boundp :logic ,boundp$a
                            :exec ,boundp$c)
                  (,%getp :logic ,getp$a
                          :exec ,getp$c)
                  (,%remover :logic ,remover$a
                             :exec ,remover$c)
                  (,%count :logic ,count$a
                           :exec ,count$c)
                  (,%keys :logic ,keys$a
                          :exec ,keys$c)
                  (,%clear :logic ,clear$a
                           :exec ,clear$c)
                  (,%init :logic ,init$a
                          :exec ,init$c))))))


;;;; `DEFTABLE$ABS/MAKE-DEFUNS'
(defun deftable$abs/make-defuns (tmp property$c property$a property$abs)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (table$c-property-p property$c)
                              (table$a-property-p property$a)
                              (table$abs-property-p property$abs)))
           (ignore property$c))
  (b* ((pkg-witness (access table$abs-property property$abs :pkg-witness))
       (name (access table$abs-property property$abs :name))
       (name1 (symbolicate$ pkg-witness name 1))
       (name2 (symbolicate$ pkg-witness name 2))
       (recognizer (access table$abs-property property$abs :recognizer))
       (accessor (access table$abs-property property$abs :accessor))
       (updater (access table$abs-property property$abs :updater))
       (count (access table$abs-property property$abs :count))
       (keys (access table$abs-property property$abs :keys))
       (init (access table$abs-property property$abs :init))

       (clear (access table$abs-property property$abs :clear))
       (fixer (access table$abs-property property$abs :fixer))
       (equiv (access table$abs-property property$abs :equiv))
       (equiv-rec (symbolicate$ pkg-witness equiv "-REC"))
       (copy (access table$abs-property property$abs :copy))
       (copy-rec (symbolicate$ pkg-witness copy "-REC"))
       (export (access table$abs-property property$abs :export))
       (export-acc (symbolicate$ pkg-witness export "-ACC"))
       (import (access table$abs-property property$abs :import))
       (import-rec (symbolicate$ pkg-witness import "-REC"))

       (%name (cdr (assoc :%name tmp)))

       (pkg-witness$a (access table$a-property property$a :pkg-witness))
       (name$a (access table$a-property property$a :name))
       (name$a1 (symbolicate$ pkg-witness$a name$a 1))
       (name$a2 (symbolicate$ pkg-witness$a name$a 2))
       (fixer$a (access table$a-property property$a :fixer))
       (equiv$a (access table$a-property property$a :equiv))
       (equiv-rec$a (symbolicate$ pkg-witness$a equiv$a "-REC"))
       (keys$a (access table$a-property property$a :keys))
       (copy$a (access table$a-property property$a :copy))
       (copy-rec$a (symbolicate$ pkg-witness$a copy$a "-REC"))
       (exportp$a (access table$a-property property$a :exportp))
       (exportp-rec$a (symbolicate$ pkg-witness$a exportp$a "-REC"))
       (export$a (access table$a-property property$a :export))
       (export-acc$a (symbolicate$ pkg-witness$a export$a "-ACC"))
       (import$a (access table$a-property property$a :import))
       (import-rec$a (symbolicate$ pkg-witness$a import$a "-REC"))

       (keys-recognizer$a (access table$a-property property$a :keys-recognizer))

       (val-stobj-property (cdr (assoc :val-stobj-property tmp)))
       (val-fixer (cdr (assoc :val-fixer tmp)))
       (val-equiv (cdr (assoc :val-equiv tmp)))
       (val-copy (cdr (assoc :val-copy tmp)))
       (val-export (cdr (assoc :val-export tmp)))
       (val-import (cdr (assoc :val-import tmp)))

       (import$a-ignores-2 (symbolicate$ pkg-witness$a import$a "-IGNORES-2"))
       (val-fixer$a (access table$a-property property$a :val-fixer))

       (fixer-rw (symbolicate$ pkg-witness fixer "-RW"))
       (equiv-rec-rw (symbolicate$ pkg-witness equiv-rec "-RW"))
       (equiv-rw (symbolicate$ pkg-witness equiv "-RW"))
       (copy-rec-rw (symbolicate$ pkg-witness copy-rec "-RW"))
       (copy-rw (symbolicate$ pkg-witness copy "-RW"))
       (copy$a-rw (symbolicate$ pkg-witness$a copy$a "-RW"))
       (export-acc-rw (symbolicate$ pkg-witness export-acc "-RW"))
       (export-rw (symbolicate$ pkg-witness export "-RW"))
       (import-rec-rw (symbolicate$ pkg-witness import-rec "-RW"))
       (import-rw (symbolicate$ pkg-witness import "-RW"))

       (key (symbolicate$ pkg-witness "KEY"))
       (val (symbolicate$ pkg-witness "VAL"))
       (val1 (symbolicate$ pkg-witness val 1))
       (val2 (symbolicate$ pkg-witness val 2))
       (x (symbolicate$ pkg-witness "X"))
       (map (symbolicate$ pkg-witness "MAP"))
       (acc (symbolicate$ pkg-witness "ACC")))

    `((defun-inline ,fixer (,name)
        (declare (xargs :stobjs ,name
                        :type-prescription :none))
        (mbe :logic (if (,recognizer ,name)
                        ,name
                        (,clear ,name))
             :exec ,name))

      (defthm ,fixer-rw
        (equal (,fixer ,name)
               (,fixer$a ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,fixer ,name)
                                     (,fixer$a (double-rewrite ,name))))))

      (local
        (in-theory
          (disable ,fixer)))

      (defun-inline ,equiv-rec (,keys ,%name ,name)
        (declare (xargs :stobjs (,%name ,name)
                        :guard (,keys-recognizer$a ,keys)
                        :verify-guards nil
                        :type-prescription :none))
        (if (mbe :logic (or (set::emptyp ,keys)
                            (not (,keys-recognizer$a ,keys)))
                 :exec (set::emptyp ,keys))
            t
            (let ((,key (set::head ,keys)))
              (and (,(if val-stobj-property
                         val-equiv
                         'equal)
                     (,accessor ,key ,%name)
                     (,accessor ,key ,name))
                   (,equiv-rec (set::tail ,keys) ,%name ,name)))))

      (defthm ,equiv-rec-rw
        (equal (,equiv-rec ,keys ,name1 ,name2)
               (,equiv-rec$a ,keys ,name1 ,name2))
        :hints
        (("Goal"
          :in-theory (enable ,equiv-rec$a))))

      (verify-guards ,(symbolicate$ pkg-witness equiv-rec "$INLINE")
        :hints
        (("Goal"
          :use ((:instance (:functional-instance (:guard-theorem ,equiv-rec$a)
                                                 (,equiv-rec$a ,equiv-rec))
                           (,keys$a ,keys)
                           (,name$a1 ,%name)
                           (,name$a2 ,name))))))

      (local
        (in-theory
          (disable ,equiv-rec)))

      (defun ,equiv (,%name ,name)
        (declare (xargs :stobjs (,%name ,name)
                        :type-prescription :none))
        (and (equal (,keys ,%name) (,keys ,name))
             (,equiv-rec (,keys ,%name) ,%name ,name)))

      (defthm ,equiv-rw
        (equal (,equiv ,name1 ,name2)
               (,equiv$a ,name1 ,name2))
        :rule-classes
        ((:rewrite :corollary (equal (,equiv ,name1 ,name2)
                                     (,equiv$a (double-rewrite ,name1)
                                               (double-rewrite ,name2)))))
        :hints
        (("Goal"
          :in-theory (enable ,equiv$a))))

      (local
        (in-theory
          (disable ,equiv)))

      (defun-inline ,copy-rec (,keys ,%name ,name)
        (declare (xargs :stobjs (,%name ,name)
                        :guard (,keys-recognizer$a ,keys)
                        :type-prescription :none))
        (if (mbe :logic (or (set::emptyp ,keys)
                            (not (,keys-recognizer$a ,keys)))
                 :exec (set::emptyp ,keys))
            (,fixer ,%name)
            (let* ((,key (set::head ,keys))
                   ,@(and val-copy
                          `((,val1 (,accessor ,key ,%name))))
                   (,val2 (,accessor ,key ,name))
                   (,val1 ,(cond
                             (val-copy
                              `(,val-copy ,val1 ,val2))
                             (val-fixer
                              `(mbe :logic (,val-fixer ,val2)
                                    :exec ,val2))
                             (t
                              val2)))
                   (,%name (,updater ,key ,val1 ,%name)))
              (,copy-rec (set::tail ,keys) ,%name ,name))))

      (defthm ,copy-rec-rw
        (implies (and (,keys-recognizer$a ,keys)
                      (set::subset ,keys (,keys$a ,name2))
                      (,recognizer ,name1))
                 (equal (,copy-rec ,keys ,name1 ,name2)
                        (,copy-rec$a ,keys ,name1 ,name2)))
        :rule-classes
        ((:rewrite :corollary (implies (and (,keys-recognizer$a ,keys)
                                            (set::subset ,keys (,keys$a (double-rewrite ,name2)))
                                            (,recognizer ,name1))
                                       (equal (,copy-rec ,keys ,name1 ,name2)
                                              (,copy-rec$a (double-rewrite ,keys)
                                                           (double-rewrite ,name1)
                                                           (double-rewrite ,name2))))))
        :hints
        (("Goal"
          :induct (,copy-rec ,keys ,name1 ,name2)
          :in-theory (enable ,copy-rec$a))
         ("Subgoal *1/2"
          :in-theory (enable set::subset
                             ,copy-rec$a)
          :expand ((,copy-rec$a ,keys ,name1 ,name2)))))

      (local
        (in-theory
          (disable ,copy-rec)))

      (defun ,copy (,%name ,name)
        (declare (xargs :stobjs (,%name ,name)
                        :type-prescription :none))
        (let* ((,keys (,keys ,name))
               (,count (,count ,name))
               (,%name (,init ,count nil nil ,%name)))
          (,copy-rec ,keys ,%name ,name)))

      (defthm ,copy-rw
        (equal (,copy ,%name ,name)
               (,copy$a ,%name ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,copy ,%name ,name)
                                     (,copy$a (double-rewrite ,%name)
                                              (double-rewrite ,name)))))
        :hints
        (("Goal"
          :in-theory (e/d (,copy$a)
                          (,copy$a-rw)))))

      (local
        (in-theory
          (disable ,copy)))

      (defun-inline ,export-acc (,keys ,acc ,name)
        (declare (xargs :stobjs ,name
                        :guard (and (,keys-recognizer$a ,keys)
                                    (,exportp-rec$a ,acc))
                        :verify-guards nil
                        :type-prescription :none))
        (if (mbe :logic (or (set::emptyp ,keys)
                            (not (,keys-recognizer$a ,keys)))
                 :exec (set::emptyp ,keys))
            (mbe :logic (omap::mfix ,acc)
                 :exec ,acc)
            (let* ((,key (set::head ,keys))
                   (,val (,accessor ,key ,name))
                   (,x ,(cond
                          (val-export
                           `(,val-export ,val))
                          (val-fixer
                           `(mbe :logic (,val-fixer ,val)
                                 :exec ,val))
                          (t
                           val))))
              (,export-acc (set::tail ,keys)
                           (omap::update ,key ,x ,acc)
                           ,name))))

      (defthm ,export-acc-rw
        (equal (,export-acc ,keys ,acc ,name)
               (,export-acc$a ,keys ,acc ,name))
        :hints
        (("Goal"
          :in-theory (enable ,export-acc$a))))

      (verify-guards ,(symbolicate$ pkg-witness export-acc "$INLINE")
        :hints
        (("Goal"
          :in-theory (enable ,exportp-rec$a)
          :use ((:instance (:functional-instance (:guard-theorem ,export-acc$a)
                                                 (,export-acc$a ,export-acc))
                           (,keys$a ,keys)
                           (,name$a ,name))))))

      (local
        (in-theory
          (disable ,export-acc)))

      (defun ,export (,name)
        (declare (xargs :stobjs ,name
                        :type-prescription :none))
        (cons ',name$a
              (,export-acc (,keys ,name)
                           ()
                           ,name)))

      (defthm ,export-rw
        (equal (,export ,name)
               (,export$a ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,export ,name)
                                     (,export$a (double-rewrite ,name)))))
        :hints
        (("Goal"
          :in-theory (enable ,export$a))))

      (local
        (in-theory
          (disable ,export)))

      (defun-inline ,import-rec (,map ,keys ,name)
        (declare (xargs :stobjs ,name
                        :guard (and (,exportp-rec$a ,map)
                                    (,keys-recognizer$a ,keys)
                                    (set::subset ,keys (omap::keys ,map)))
                        :verify-guards nil
                        :type-prescription :none))
        (if (mbe :logic (or (set::emptyp ,keys)
                            (not (,keys-recognizer$a ,keys)))
                 :exec (set::emptyp ,keys))
            (,fixer ,name)
            (let* ((,key (set::head ,keys))
                   ,@(and val-import
                          `((,val (,accessor ,key ,name))))
                   (,val ,(cond
                            (val-import
                             `(,val-import (omap::lookup ,key ,map) ,val))
                            (val-fixer
                             `(mbe :logic (,val-fixer (omap::lookup ,key ,map))
                                   :exec (omap::lookup ,key ,map)))
                            (t
                             `(omap::lookup ,key ,map))))
                   (,name (,updater ,key ,val ,name)))
              (,import-rec ,map (set::tail ,keys) ,name))))

      (defthm ,import-rec-rw
        (implies (and (,exportp-rec$a ,map)
                      (,keys-recognizer$a ,keys)
                      (,recognizer ,name))
                 (equal (,import-rec ,map ,keys ,name)
                        (,import-rec$a ,map ,keys ,name)))
        :hints
        (("Goal"
          :in-theory (enable ,import-rec$a
                             ,exportp-rec$a))))

      (verify-guards ,(symbolicate$ pkg-witness import-rec "$INLINE")
        :hints
        (("Goal"
          :in-theory (enable omap::lookup
                             ,@(and val-fixer$a
                                    `(val-fixer$a-when-val-recognizer$a)))
          :use ((:instance (:functional-instance (:guard-theorem ,import-rec$a)
                                                 (,import-rec$a ,import-rec))
                           (,map ,map)
                           (,keys$a ,keys)
                           (,name$a ,name))
                ,@(and val-fixer$a
                       `((:instance ,(symbolicate$ pkg-witness$a "ASSOC-WHEN-" exportp-rec$a)
                                    (x ,map)
                                    (key (set::head ,keys)))))))))

      (local
        (in-theory
          (disable ,import-rec)))

      (defun ,import (,x ,name)
        (declare (xargs :stobjs ,name
                        :guard (,exportp$a ,x)
                        :verify-guards nil
                        :type-prescription :none))
        (if (mbt (,exportp$a ,x))
            (let* ((,map (cdr ,x))
                   (,keys (omap::keys ,map))
                   (,name (,init (set::cardinality ,keys) nil nil ,name)))
              (,import-rec ,map ,keys ,name))
            (,clear ,name)))

      (defthm ,import-rw
        (equal (,import ,x ,name)
               (,import$a ,x ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,import ,x ,name)
                                     (,import$a ,x (double-rewrite ,name)))))
        :hints
        (("Goal"
          :in-theory (e/d (,import$a
                           ,exportp$a)
                          (,import$a-ignores-2)))))

      (verify-guards ,import
        :hints
        (("Goal"
          :in-theory (enable ,exportp$a))))

      (local
        (in-theory
          (disable ,import))))))


;;;; `DEFTABLE$ABS-FN'
(defun deftable$abs-fn (form debug)
  (declare (xargs :mode :program
                  :guard (true-listp form)))
  `(with-output
     ,@(and (not debug)
            *constructor-output*)
     (make-event
       (b* (((mv tmp property$abs) (deftable$abs/parse-form ',form state))
            (property$a (cdr (assoc :property$a tmp)))
            (property$c (cdr (assoc :property$c tmp)))

            (name (access table$abs-property property$abs :name))
            (pkg-witness (access table$abs-property property$abs :pkg-witness))

            (begin-label (symbolicate$ pkg-witness name "-BEGIN"))
            (end-label (symbolicate$ pkg-witness name "-END"))
            (theory (access table$abs-property property$abs :theory)))

         `(progn
            (deflabel ,begin-label)

            (encapsulate ()

              ,@(deftable$abs/key-val-constraints tmp property$c property$a property$abs)

              (local
                (deflabel end-of-prologue))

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

              (local
                (in-theory
                  (enable ,(access table$a-property property$a :theory)
                          ,(access table$c-property property$c :theory))))

              (local
                (in-theory
                  (e/d (set::tail-count
                        set::subset-reflexive
                        omap::mfix-when-mapp)
                       (,@(let ((key-recognizer (access table$a-property property$a :key-recognizer))
                                (key-fixer (access table$a-property property$a :key-fixer))
                                (key-equiv (access table$a-property property$a :key-equiv)))
                            (and key-recognizer
                                 key-fixer
                                 key-equiv
                                 (list key-recognizer
                                       key-fixer
                                       key-equiv)))
                          ,@(let ((val-recognizer (access table$a-property property$a :val-recognizer))
                                  (val-fixer (access table$a-property property$a :val-fixer))
                                  (val-equiv (access table$a-property property$a :val-equiv)))
                              (and val-recognizer
                                   val-fixer
                                   val-equiv
                                   (list val-recognizer
                                         val-fixer
                                         val-equiv)))))))

              ,@(deftable$abs/make-corr property$c property$a property$abs)

              ,@(deftable$abs/make-defabsstobj-form tmp property$c property$a property$abs)

              ,@(deftable$abs/make-defuns tmp property$c property$a property$abs))

            (deflabel ,end-label)

            (deftheory-static ,theory
              (strip-theory
               (set-difference-theories
                (current-theory ',end-label)
                (current-theory ',begin-label))))

            (in-theory
              (union-theories (current-theory ',begin-label)
                              (theory ',theory)))

            (table stobj$abs ',name ',property$abs))))))


;;;; `DEFTABLE$ABS'
(defmacro deftable$abs
    (&whole form
       name
     &key
       (logic 'nil)
       (exec 'nil)

       (recognizer 'nil)
       (creator 'nil)
       (clear 'nil)
       (fixer 'nil)
       (equiv 'nil)
       (accessor 'nil)
       (updater 'nil)
       (boundp 'nil)
       (getp 'nil)
       (remover 'nil)
       (count 'nil)
       (keys 'nil)
       (init 'nil)
       (copy 'nil)
       (export 'nil)
       (import 'nil)

       (executable 'nil)
       (attachable 'nil)

       (pkg-witness 'nil)
       (debug 'nil))

  (declare (xargs :guard t)
           (ignore name
                   logic
                   exec

                   recognizer
                   creator
                   clear
                   fixer
                   equiv
                   accessor
                   updater
                   boundp
                   getp
                   remover
                   count
                   keys
                   init
                   copy
                   export
                   import

                   executable
                   attachable

                   pkg-witness))
  (deftable$abs-fn form debug))
