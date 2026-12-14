;;; Copyright 2025 J. David Taylor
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

(include-book "std/osets/top" :dir :system)

(include-book "../utilities/top")


;;;; `DEFTABLE$CORR'
(defmacro deftable$corr (table
                         &key
                           (logic 'nil)
                           (exec 'nil)
                           (copyable 't)

                           (pkg-witness 'nil pkg-witness-supplied-p)
                           (pkg-witness$a 'nil pkg-witness$a-supplied-p)
                           (pkg-witness$c 'nil pkg-witness$c-supplied-p)
                           (debug 'nil))
  (declare (xargs :guard (and (symbolp table)
                              (symbolp logic)
                              (symbolp exec)
                              (booleanp copyable)
                              ;; (pkg-witness-p pkg-witness)
                              ;; (pkg-witness-p pkg-witness$a)
                              ;; (pkg-witness-p pkg-witness$c)
                              (booleanp debug))))

  `(with-output
     ,@(and (not debug)
            *constructor-output*)

     (make-event
       (let* ((table ',table)
              (logic ',logic)
              (exec ',exec)
              (pkg-witness (pkg-witness-fix (if ',pkg-witness-supplied-p
                                                ',pkg-witness
                                                (current-package state))))
              (pkg-witness$a (pkg-witness-fix (if ',pkg-witness$a-supplied-p
                                                  ',pkg-witness$a
                                                  pkg-witness)))
              (pkg-witness$c (pkg-witness-fix (if ',pkg-witness$c-supplied-p
                                                  ',pkg-witness$c
                                                  pkg-witness)))

              (copyable ',copyable)
              (table$corr (symbolicate$ pkg-witness table "$CORR"))
              (table$corr-keys (symbolicate$ pkg-witness table$corr "-KEYS"))
              (table$corr-vals (symbolicate$ pkg-witness table$corr "-VALS"))

              (table$a (or logic
                           (symbolicate$ pkg-witness$a table "$A")))
              (table$c (or exec
                           (symbolicate$ pkg-witness$c table "$C")))

              (stobj$c-property (stobj$c-property table$c (w state)))
              (recognizer$c (access table$c-property stobj$c-property :recognizer))
              (accessor$c (access table$c-property stobj$c-property :accessor))
              (boundp$c  (access table$c-property stobj$c-property :boundp))
              (count$c (access table$c-property stobj$c-property :count))
              (keys$c (and copyable
                           (access table$c-property stobj$c-property :keys)))

              (stobj$a-property (stobj$a-property table$a (w state)))
              (recognizer$a (access table$a-property stobj$a-property :recognizer))
              (key-recognizer (access table$a-property stobj$a-property :key-recognizer))
              (accessor$a (access table$a-property stobj$a-property :accessor))
              (boundp$a (access table$a-property stobj$a-property :boundp))
              (count$a (access table$a-property stobj$a-property :count))
              (keys$a (and copyable
                           (first (access table$a-property stobj$a-property :keys)))))

         `(progn
            (defun-sk ,table$corr-keys (,table$c ,table$a)
              (declare (xargs :stobjs ,table$c
                              :guard t
                              :verify-guards nil))
              (forall k
                ,(let ((identity `(equal (,boundp$c k ,table$c)
                                         (,boundp$a k ,table$a))))
                   (if key-recognizer
                       `(implies (,key-recognizer k)
                                 ,identity)
                       identity)))
              :rewrite :direct)

            (defun-sk ,table$corr-vals (,table$c ,table$a)
              (declare (xargs :stobjs ,table$c
                              :guard t
                              :verify-guards nil))
              (forall k
                ,(let ((identity `(equal (,accessor$c k ,table$c)
                                         (,accessor$a k ,table$a))))
                   (if key-recognizer
                       `(implies (,key-recognizer k)
                                 ,identity)
                       identity)))
              :rewrite :direct)

            (defun-nx ,table$corr (,table$c ,table$a)
              (declare (xargs :stobjs ,table$c
                              :guard (,recognizer$a ,table$a)
                              :verify-guards nil))
              (and (,recognizer$c ,table$c)
                   (,recognizer$a ,table$a)
                   ,@(and ,copyable
                          `((equal (,keys$c ,table$c)
                                   (,keys$a ,table$a))))
                   (= (,count$c ,table$c)
                      (,count$a ,table$a))
                   (,table$corr-keys ,table$c ,table$a)
                   (,table$corr-vals ,table$c ,table$a)))

            (table corr ',table ',(list table$corr-keys
                                        table$corr-vals
                                        table$corr)))))))


;;;; `DEFTABLE$ABS'
(defmacro deftable$abs
    (table
     &key
       (logic 'nil)
       (exec 'nil)
       (copyable 't)

       (recognizer 'nil)
       (creator 'nil)
       (fixer 'nil)
       (accessor 'nil)
       (updater 'nil)
       (boundp 'nil)
       (getp 'nil)
       (remover 'nil)
       (count 'nil)
       (clear 'nil)
       (init 'nil)
       (keys 'nil)
       (keys-set 'nil)

       (executable 'nil)

       (pkg-witness 'nil pkg-witness-supplied-p)
       (pkg-witness$a 'nil pkg-witness$a-supplied-p)
       (pkg-witness$c 'nil pkg-witness$c-supplied-p)
       (debug 'nil))

  (declare (xargs :guard (and (symbolp table)
                              (symbolp logic)
                              (symbolp exec)
                              (booleanp copyable)
                              (symbol-listp (list recognizer
                                                  creator
                                                  fixer
                                                  accessor
                                                  updater
                                                  boundp
                                                  getp
                                                  remover
                                                  count
                                                  clear
                                                  init
                                                  keys
                                                  keys-set))
                              (or copyable
                                  (and (not keys)
                                       (not keys-set)))
                              (booleanp executable)
                              ;; (pkg-witness-p pkg-witness)
                              ;; (pkg-witness-p pkg-witness$a)
                              ;; (pkg-witness-p pkg-witness$c)
                              (booleanp debug))))

  `(with-output
     ,@(and (not debug)
            *constructor-output*)

     (make-event
       (let* ((table ',table)
              (logic ',logic)
              (exec ',exec)
              (copyable ',copyable)
              (recognizer ',recognizer)
              (creator ',creator)
              (fixer ',fixer)
              (accessor ',accessor)
              (updater ',updater)
              (boundp ',boundp)
              (getp ',getp)
              (remover ',remover)
              (count ',count)
              (clear ',clear)
              (init ',init)
              (keys ',keys)
              (keys-set ',keys-set)
              (executable ',executable)
              (pkg-witness (pkg-witness-fix (if ',pkg-witness-supplied-p
                                                ',pkg-witness
                                                (current-package state))))
              (pkg-witness$a (pkg-witness-fix (if ',pkg-witness$a-supplied-p
                                                  ',pkg-witness$a
                                                  pkg-witness)))
              (pkg-witness$c (pkg-witness-fix (if ',pkg-witness$c-supplied-p
                                                  ',pkg-witness$c
                                                  pkg-witness)))

              ;; Interface Symbols
              (table$a (or logic
                           (symbolicate$ pkg-witness$a table "$A")))
              (table$c (or exec
                           (symbolicate$ pkg-witness$c table "$C")))
              (recognizer (or recognizer
                              (symbolicate$ pkg-witness table (make-predicate-suffix table))))
              (creator (or creator
                           (symbolicate$ pkg-witness "CREATE-" table)))
              (fixer (or fixer
                         (symbolicate$ pkg-witness table "-FIX")))
              (accessor (or accessor
                            (symbolicate$ pkg-witness table "-GET")))
              (updater (or updater
                           (symbolicate$ pkg-witness table "-PUT")))
              (boundp (or boundp
                          (symbolicate$ pkg-witness table "-BNDP")))
              (getp (or getp
                        (symbolicate$ pkg-witness table "-GETP")))
              (remover (or remover
                           (symbolicate$ pkg-witness table "-REM")))
              (count (or count
                         (symbolicate$ pkg-witness table "-CNT")))
              (clear (or clear
                         (symbolicate$ pkg-witness table "-CLR")))
              (init (or init
                        (symbolicate$ pkg-witness table "-INIT")))
              (keys (or keys
                        (symbolicate$ pkg-witness table "-KEYS")))
              (keys-set (or keys-set
                            (symbolicate$ pkg-witness table "-KEYS-SET")))

              (world (w state))
              (table$corr-list (cdr (assoc table (table-alist 'corr world))))
              (table$corr-keys (first table$corr-list))
              (table$corr-vals (second table$corr-list))
              (table$corr (third table$corr-list))

              ;; `TABLE$A'
              (stobj$a-property (stobj$a-property table$a world))
              (recognizer$a (access table$a-property stobj$a-property :recognizer))
              (creator$a (access table$a-property stobj$a-property :creator))
              (fixer$a (access table$a-property stobj$a-property :fixer))
              (accessor$a (access table$a-property stobj$a-property :accessor))
              (updater$a (access table$a-property stobj$a-property :updater))
              (boundp$a (access table$a-property stobj$a-property :boundp))
              (getp$a (access table$a-property stobj$a-property :getp))
              (remover$a (access table$a-property stobj$a-property :remover))
              (count$a (access table$a-property stobj$a-property :count))
              (clear$a (access table$a-property stobj$a-property :clear))
              (init$a (access table$a-property stobj$a-property :init))
              (keys$a (and copyable
                           (first (access table$a-property stobj$a-property :keys))))
              (keys-set$a (and copyable
                               (second (access table$a-property stobj$a-property :keys))))
              (keys$ap (and copyable
                            (third (access table$a-property stobj$a-property :keys))))

              (key-recognizer (access table$a-property stobj$a-property :key-recognizer))
              (val (access table$a-property stobj$a-property :val))
              (val-stobj-property (getpropc val 'acl2::stobj))
              (val-recognizer (if val-stobj-property
                                  (caadr val-stobj-property)
                                  (access table$a-property stobj$a-property :val-recognizer)))
              (test (access table$a-property stobj$a-property :test))

              ;; `TABLE$C'
              (stobj$c-property (stobj$c-property table$c (w state)))
              (recognizer$c (access table$c-property stobj$c-property :recognizer))
              (creator$c (access table$c-property stobj$c-property :creator))
              (fixer$c (access table$c-property stobj$c-property :fixer))
              (fixer$c$inline (or (cdr (assoc fixer$c (table-alist 'acl2::macro-aliases-table world)))
                                  fixer$c))
              (accessor$c (access table$c-property stobj$c-property :accessor))
              (updater$c (access table$c-property stobj$c-property :updater))
              (boundp$c (access table$c-property stobj$c-property :boundp))
              (getp$c (access table$c-property stobj$c-property :getp))
              (remover$c (access table$c-property stobj$c-property :remover))
              (count$c (access table$c-property stobj$c-property :count))
              (clear$c (access table$c-property stobj$c-property :clear))
              (init$c (access table$c-property stobj$c-property :init))
              (keys$c (and copyable
                           (access table$c-property stobj$c-property :keys)))
              (keys-set$c (and copyable
                               (access table$c-property stobj$c-property :keys-set)))

              ;; Theorem Names
              (creator{correspondence} (symbolicate$ pkg-witness creator "{CORRESPONDENCE}"))
              (creator{preserved} (symbolicate$ pkg-witness creator "{PRESERVED}"))
              (fixer{correspondence} (symbolicate$ pkg-witness fixer "{CORRESPONDENCE}"))
              (fixer{preserved} (symbolicate$ pkg-witness fixer "{PRESERVED}"))
              (accessor{correspondence} (symbolicate$ pkg-witness accessor "{CORRESPONDENCE}"))
              (accessor{guard-thm} (symbolicate$ pkg-witness accessor "{GUARD-THM}"))
              (updater{correspondence} (symbolicate$ pkg-witness updater "{CORRESPONDENCE}"))
              (updater{guard-thm} (symbolicate$ pkg-witness updater "{GUARD-THM}"))
              (updater{preserved} (symbolicate$ pkg-witness updater "{PRESERVED}"))
              (boundp{correspondence} (symbolicate$ pkg-witness boundp "{CORRESPONDENCE}"))
              (boundp{guard-thm} (symbolicate$ pkg-witness boundp "{GUARD-THM}"))
              (getp{correspondence} (symbolicate$ pkg-witness getp "{CORRESPONDENCE}"))
              (getp{guard-thm} (symbolicate$ pkg-witness getp "{GUARD-THM}"))
              (remover{correspondence} (symbolicate$ pkg-witness remover "{CORRESPONDENCE}"))
              (remover{guard-thm} (symbolicate$ pkg-witness remover "{GUARD-THM}"))
              (remover{preserved} (symbolicate$ pkg-witness remover "{PRESERVED}"))
              (count{correspondence} (symbolicate$ pkg-witness count "{CORRESPONDENCE}"))
              (clear{correspondence} (symbolicate$ pkg-witness clear "{CORRESPONDENCE}"))
              (clear{preserved} (symbolicate$ pkg-witness clear "{PRESERVED}"))
              (init{correspondence} (symbolicate$ pkg-witness init "{CORRESPONDENCE}"))
              (init{guard-thm} (symbolicate$ pkg-witness init "{GUARD-THM}"))
              (init{preserved} (symbolicate$ pkg-witness init "{PRESERVED}"))
              (keys{correspondence} (symbolicate$ pkg-witness keys "{CORRESPONDENCE}"))
              (keys-set{correspondence} (symbolicate$ pkg-witness keys-set "{CORRESPONDENCE}"))
              (keys-set{preserved} (symbolicate$ pkg-witness keys-set "{PRESERVED}"))

              ;; Exports
              (exports `((,fixer :logic ,fixer$a
                                 :exec ,fixer$c$inline)
                         (,accessor :logic ,accessor$a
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
                         (,clear :logic ,clear$a
                                 :exec ,clear$c
                                 ,@(and ',copyable
                                        `(:protect t)))
                         (,init :logic ,init$a
                                :exec ,init$c
                                ,@(and ',copyable
                                       `(:protect t)))
                         ,@(and ,copyable
                                `((,keys :logic ,keys$a
                                         :exec ,keys$c)
                                  (,keys-set :logic ,keys-set$a
                                             :exec ,keys-set$c)))))

              ;; Miscellaneous
              (updater$c-guard
               (cdr (untranslate (getpropc updater$c 'acl2::guard) nil world)))
              (updater$c-guard (if val-stobj-property
                                   (cddr updater$c-guard)
                                   (cdr updater$c-guard)))

              (aggressive$a (symbolicate$ pkg-witness$a table$a "-AGGRESSIVE"))
              (accessor$c-key (car (getpropc accessor$c 'acl2::formals)))
              (updater$c-key (car (getpropc updater$c 'acl2::formals)))
              (updater$c-val (cadr (getpropc updater$c 'acl2::formals)))
              (boundp$c-key (car (getpropc boundp$c 'acl2::formals)))
              (getp$c-key (car (getpropc getp$c 'acl2::formals)))
              (remover$c-key (car (getpropc remover$c 'acl2::formals)))
              (keys-set$c-set (and keys-set$c
                                   (car (getpropc keys-set$c 'acl2::formals)))))

         `(encapsulate ()

            (local
              (progn
                (defthm ,creator{correspondence}
                  (,table$corr (,creator$c) (,creator$a))
                  :rule-classes ())

                (defthm ,creator{preserved}
                  (,recognizer$a (,creator$a))
                  :rule-classes ())

                (defthm ,fixer{correspondence}
                  (implies (and (,table$corr ,table$c ,table)
                                (,recognizer$a ,table))
                           (,table$corr (,fixer$c ,table$c)
                                        (,fixer$a ,table)))
                  :rule-classes ())

                (defthm ,fixer{preserved}
                  (implies (,recognizer$a ,table)
                           (,recognizer$a (,fixer$a ,table)))
                  :rule-classes ())

                (defthm ,accessor{correspondence}
                  (implies (and (,table$corr ,table$c ,table)
                                ,@(and key-recognizer
                                       `((,key-recognizer ,accessor$c-key)))
                                (,recognizer$a ,table))
                           (equal (,accessor$c ,accessor$c-key ,table$c)
                                  (,accessor$a ,accessor$c-key ,table)))
                  :rule-classes ()
                  :hints
                  (("Goal"
                    :in-theory (disable ,table$corr-vals))))

                ,@(and (or (eq test 'eq)
                           (eq test 'eql))
                       `((defthm ,accessor{guard-thm}
                           (implies (and (,table$corr ,table$c ,table)
                                         ,@(and key-recognizer
                                                `((,key-recognizer ,accessor$c-key)))
                                         (,recognizer$a ,table))
                                    ,(if (eq test 'eq)
                                         `(symbolp ,accessor$c-key)
                                         `(eqlablep ,accessor$c-key)))
                           :rule-classes ())))

                (defthm ,updater{correspondence}
                  (implies (and (,table$corr ,table$c ,table)
                                ,@(and key-recognizer
                                       `((,key-recognizer ,updater$c-key)))
                                ,@(and val-recognizer
                                       `((,val-recognizer ,updater$c-val)))
                                (,recognizer$a ,table))
                           (,table$corr (,updater$c ,updater$c-key ,updater$c-val ,table$c)
                                        (,updater$a ,updater$c-key ,updater$c-val ,table)))
                  :rule-classes ()
                  :hints
                  (("Goal"
                    :in-theory (e/d (,aggressive$a)
                                    (,table$corr-keys
                                     ,table$corr-vals))
                    :expand ((,table$corr-keys (,updater$c ,updater$c-key ,updater$c-val ,table$c)
                                               (,updater$a ,updater$c-key ,updater$c-val ,table))
                             (,table$corr-vals (,updater$c ,updater$c-key ,updater$c-val ,table$c)
                                               (,updater$a ,updater$c-key ,updater$c-val ,table))))))

                ,@(and updater$c-guard
                       `((defthm ,updater{guard-thm}
                           (implies (and (,table$corr ,table$c ,table)
                                         ,@(and key-recognizer
                                                `((,key-recognizer ,accessor$c-key)))
                                         ,@(and val-recognizer
                                                `((,val-recognizer ,updater$c-val)))
                                         (,recognizer$a ,table))
                                    ,(if (null (cdr updater$c-guard))
                                         (car updater$c-guard)
                                         (cons 'and updater$c-guard)))
                           :rule-classes ())))

                (defthm ,updater{preserved}
                  (implies (and ,@(and key-recognizer
                                       `((,key-recognizer ,accessor$c-key)))
                                ,@(and val-recognizer
                                       `((,val-recognizer ,updater$c-val)))
                                (,recognizer$a ,table))
                           (,recognizer$a (,updater$a ,accessor$c-key ,updater$c-val ,table)))
                  :rule-classes ())

                (defthm ,boundp{correspondence}
                  (implies (and (,table$corr ,table$c ,table)
                                ,@(and key-recognizer
                                       `((,key-recognizer ,boundp$c-key)))
                                (,recognizer$a ,table))
                           (equal (,boundp$c ,boundp$c-key ,table$c)
                                  (,boundp$a ,boundp$c-key ,table)))
                  :rule-classes ()
                  :hints
                  (("Goal"
                    :in-theory (disable ,table$corr-keys))))

                ,@(and (or (eq test 'eq)
                           (eq test 'eql))
                       `((defthm ,boundp{guard-thm}
                           (implies (and (,table$corr ,table$c ,table)
                                         ,@(and key-recognizer
                                                `((,key-recognizer ,boundp$c-key)))
                                         (,recognizer$a ,table))
                                    ,(if (eq test 'eq)
                                         `(symbolp ,boundp$c-key)
                                         `(eqlablep ,boundp$c-key)))
                           :rule-classes ())))

                (defthm ,getp{correspondence}
                  (implies (and (,table$corr ,table$c ,table)
                                ,@(and key-recognizer
                                       `((,key-recognizer ,getp$c-key)))
                                (,recognizer$a ,table))
                           (let ((lhs (,getp$c ,getp$c-key ,table$c))
                                 (rhs (,getp$a ,getp$c-key ,table)))
                             (and (equal (mv-nth 0 lhs) (mv-nth 0 rhs))
                                  (equal (mv-nth 1 lhs) (mv-nth 1 rhs)))))
                  :rule-classes ()
                  :hints
                  (("Goal"
                    :in-theory (disable ,table$corr-keys
                                        ,table$corr-vals))))

                ,@(and (or (eq test 'eq)
                           (eq test 'eql))
                       `((defthm ,getp{guard-thm}
                           (implies (and (,table$corr ,table$c ,table)
                                         ,@(and key-recognizer
                                                `((,key-recognizer ,getp$c-key)))
                                         (,recognizer$a ,table))
                                    ,(if (eq test 'eq)
                                         `(symbolp ,getp$c-key)
                                         `(eqlablep ,getp$c-key)))
                           :rule-classes ())))

                (defthm ,remover{correspondence}
                  (implies (and (,table$corr ,table$c ,table)
                                ,@(and key-recognizer
                                       `((,key-recognizer ,remover$c-key)))
                                (,recognizer$a ,table))
                           (,table$corr (,remover$c ,remover$c-key ,table$c)
                                        (,remover$a ,remover$c-key ,table)))
                  :rule-classes ()
                  :hints
                  (("Goal"
                    :in-theory (e/d (,aggressive$a)
                                    (,table$corr-keys
                                     ,table$corr-vals))
                    :expand ((,table$corr-keys (,remover$c ,remover$c-key ,table$c)
                                               (,remover$a ,remover$c-key ,table))
                             (,table$corr-vals (,remover$c ,remover$c-key ,table$c)
                                               (,remover$a ,remover$c-key ,table))))))

                ,@(and (or (eq test 'eq)
                           (eq test 'eql))
                       `((defthm ,remover{guard-thm}
                           (implies (and (,table$corr ,table$c ,table)
                                         ,@(and key-recognizer
                                                `((,key-recognizer ,remover$c-key)))
                                         (,recognizer$a ,table))
                                    ,(if (eq test 'eq)
                                         `(symbolp ,remover$c-key)
                                         `(eqlablep ,remover$c-key)))
                           :rule-classes ())))

                (defthm ,remover{preserved}
                  (implies (and ,@(and key-recognizer
                                       `((,key-recognizer ,remover$c-key)))
                                (,recognizer$a ,table))
                           (,recognizer$a (,remover$a ,remover$c-key ,table)))
                  :rule-classes ())

                (defthm ,count{correspondence}
                  (implies (and (,table$corr ,table$c ,table)
                                (,recognizer$a ,table))
                           (equal (,count$c ,table$c)
                                  (,count$a ,table)))
                  :rule-classes ())

                (defthm ,clear{correspondence}
                  (implies (and (,table$corr ,table$c ,table)
                                (,recognizer$a ,table))
                           (,table$corr (,clear$c ,table$c)
                                        (,clear$a ,table)))
                  :rule-classes ())

                (defthm ,clear{preserved}
                  (implies (,recognizer$a ,table)
                           (,recognizer$a (,clear$a ,table)))
                  :rule-classes ())

                (defthm ,init{correspondence}
                  (implies (and (,table$corr ,table$c ,table)
                                (,recognizer$a ,table)
                                (or (natp ht-size)
                                    (not ht-size))
                                (or (and (rationalp rehash-size)
                                         (<= 1 rehash-size))
                                    (not rehash-size))
                                (or (and (rationalp rehash-threshold)
                                         (<= 0 rehash-threshold)
                                         (<= rehash-threshold 1))
                                    (not rehash-threshold)))
                           (,table$corr (,init$c ht-size
                                                 rehash-size
                                                 rehash-threshold
                                                 ,table$c)
                                        (,init$a ht-size
                                                 rehash-size
                                                 rehash-threshold
                                                 ,table)))
                  :rule-classes ())

                (defthm ,init{guard-thm}
                  (implies (and (,table$corr ,table$c ,table)
                                (,recognizer$a ,table)
                                (or (natp ht-size)
                                    (not ht-size))
                                (or (and (rationalp rehash-size)
                                         (<= 1 rehash-size))
                                    (not rehash-size))
                                (or (and (rationalp rehash-threshold)
                                         (<= 0 rehash-threshold)
                                         (<= rehash-threshold 1))
                                    (not rehash-threshold)))
                           (and (or (natp ht-size) (not ht-size))
                                (or (and (rationalp rehash-size)
                                         (<= 1 rehash-size))
                                    (not rehash-size))
                                (or (and (rationalp rehash-threshold)
                                         (<= 0 rehash-threshold)
                                         (<= rehash-threshold 1))
                                    (not rehash-threshold))))
                  :rule-classes ())

                (defthm ,init{preserved}
                  (implies (and (,recognizer$a ,table)
                                (or (natp ht-size)
                                    (not ht-size))
                                (or (and (rationalp rehash-size)
                                         (<= 1 rehash-size))
                                    (not rehash-size))
                                (or (and (rationalp rehash-threshold)
                                         (<= 0 rehash-threshold)
                                         (<= rehash-threshold 1))
                                    (not rehash-threshold)))
                           (,recognizer$a (,init$a ht-size
                                                   rehash-size
                                                   rehash-threshold
                                                   ,table)))
                  :rule-classes ())

                ,@(and copyable
                       `((defthm ,keys{correspondence}
                           (implies (and (,table$corr ,table$c,table)
                                         (,recognizer$a ,table))
                                    (equal (,keys$c ,table$c)
                                           (,keys$a ,table)))
                           :rule-classes ())

                         (defthm ,keys-set{correspondence}
                           (implies (and (,table$corr ,table$c,table)
                                         (,keys$ap ,keys-set$c-set)
                                         (,recognizer$a ,table))
                                    (,table$corr (,keys-set$c ,keys-set$c-set ,table$c)
                                                 (,keys-set$a ,keys-set$c-set ,table)))
                           :rule-classes ()
                           :hints
                           (("Goal"
                             :in-theory (e/d (,aggressive$a)
                                             (,table$corr-keys
                                              ,table$corr-vals))
                             :expand ((,table$corr-keys (,keys-set$c ,keys-set$c-set ,table$c)
                                                        (,keys-set$a ,keys-set$c-set ,table))
                                      (,table$corr-vals (,keys-set$c ,keys-set$c-set ,table$c)
                                                        (,keys-set$a ,keys-set$c-set ,table))))))

                         (defthm ,keys-set{preserved}
                           (implies (and (,keys$ap v)
                                         (,recognizer$a ,table))
                                    (,recognizer$a (,keys-set$a v ,table)))
                           :rule-classes ())))))

            (defabsstobj ,table
              :foundation ,table$c
              :recognizer (,recognizer :logic ,recognizer$a
                                       :exec ,recognizer$c)
              :creator (,creator :logic ,creator$a
                                 :exec ,creator$c)
              :corr-fn ,table$corr
              :non-executable ,(not executable)
              :exports ,exports)

            (table stobj$a ',table ',stobj$a-property))))))
