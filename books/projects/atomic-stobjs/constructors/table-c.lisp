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
(include-book "../lemmas/table/c")
|#

(include-book "std/util/bstar" :dir :system)
(include-book "projects/type-spec/top" :dir :system)
(include-book "std/osets/top" :dir :system)

(include-book "../utilities/top")


;;;; `DEFTABLE$C/PARSE-FORM'
(defun deftable$c/parse-form (form state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (true-listp form)))
  (b* (((list* & name test kvl) form)
       ((unless (legal-variablep name))
        (mv-er 2 hard 'deftable$c
               "Invalid stobj name: ~x0." name))
       ((unless (keyword-value-listp kvl))
        (mv-er 2 hard 'deftable$c
               "Invalid form: ~x0." form))

       (pkg-witness (let ((suppliedp (assoc-keyword :pkg-witness kvl)))
                      (pkg-witness-fix (if suppliedp
                                           (second suppliedp)
                                           (current-package state)))))

       ((unless (member test '#.*table-tests* :test 'eq))
        (mv-er 2 hard 'deftable$c
               "Invalid stobj table test: ~x0." test))

       (contents (let ((contents (assoc-keyword :contents kvl)))
                   (if contents
                       (second contents)
                       (symbolicate$ pkg-witness name "-CONTENTS"))))
       ((unless (legal-variablep contents))
        (mv-er 2 hard 'deftable$c
               "~x0 is not a legal variable name." contents))
       (contents-recognizer (let ((contents-recognizer (assoc-keyword :contents-recognizer kvl)))
                              (if contents-recognizer
                                  (second contents-recognizer)
                                  (symbolicate$ pkg-witness contents (make-predicate-suffix contents)))))
       ((unless (legal-variablep contents-recognizer))
        (mv-er 2 hard 'deftable$c
               "~x0 is not a legal variable name." contents-recognizer))
       (recognizer (let ((recognizer (assoc-keyword :recognizer kvl)))
                     (if recognizer
                         (second recognizer)
                         (symbolicate$ pkg-witness name (make-predicate-suffix name)))))
       ((unless (legal-variablep recognizer))
        (mv-er 2 hard 'deftable$c
               "~x0 is not a legal variable name." recognizer))
       (creator (let ((creator (assoc-keyword :creator kvl)))
                  (if creator
                      (second creator)
                      (symbolicate$ pkg-witness "CREATE-" name))))
       ((unless (legal-variablep creator))
        (mv-er 2 hard 'deftable$c
               "~x0 is not a legal variable name." creator))
       (accessor (let ((accessor (assoc-keyword :accessor kvl)))
                   (if accessor
                       (second accessor)
                       (symbolicate$ pkg-witness name "-GET"))))
       ((unless (legal-variablep accessor))
        (mv-er 2 hard 'deftable$c
               "~x0 is not a legal variable name." accessor))
       (updater (let ((updater (assoc-keyword :updater kvl)))
                  (if updater
                      (second updater)
                      (symbolicate$ pkg-witness name "-PUT"))))
       ((unless (legal-variablep updater))
        (mv-er 2 hard 'deftable$c
               "~x0 is not a legal variable name." updater))
       (boundp (let ((boundp (assoc-keyword :boundp kvl)))
                 (if boundp
                     (second boundp)
                     (symbolicate$ pkg-witness name "-BNDP"))))
       ((unless (legal-variablep boundp))
        (mv-er 2 hard 'deftable$c
               "~x0 is not a legal variable name." boundp))
       (getp (let ((getp (assoc-keyword :getp kvl)))
               (if getp
                   (second getp)
                   (symbolicate$ pkg-witness name "-GETP"))))
       ((unless (legal-variablep getp))
        (mv-er 2 hard 'deftable$c
               "~x0 is not a legal variable name." getp))
       (remover (let ((remover (assoc-keyword :remover kvl)))
                  (if remover
                      (second remover)
                      (symbolicate$ pkg-witness name "-REM"))))
       ((unless (legal-variablep remover))
        (mv-er 2 hard 'deftable$c
               "~x0 is not a legal variable name." remover))
       (count (let ((count (assoc-keyword :count kvl)))
                (if count
                    (second count)
                    (symbolicate$ pkg-witness name "-CNT"))))
       ((unless (legal-variablep count))
        (mv-er 2 hard 'deftable$c
               "~x0 is not a legal variable name." count))
       (keys (let ((keys (assoc-keyword :keys kvl)))
               (if keys
                   (second keys)
                   (symbolicate$ pkg-witness name "-KEYS"))))
       ((unless (legal-variablep keys))
        (mv-er 2 hard 'deftable$c
               "~x0 is not a legal variable name." keys))
       (clear (let ((clear (assoc-keyword :clear kvl)))
                (if clear
                    (second clear)
                    (symbolicate$ pkg-witness name "-CLR"))))
       ((unless (legal-variablep clear))
        (mv-er 2 hard 'deftable$c
               "~x0 is not a legal variable name." clear))
       (init (let ((init (assoc-keyword :init kvl)))
               (if init
                   (second init)
                   (symbolicate$ pkg-witness name "-INIT"))))
       ((unless (legal-variablep init))
        (mv-er 2 hard 'deftable$c
               "~x0 is not a legal variable name." init))

       (debug (let ((debug (assoc-keyword :debug kvl)))
                (and debug
                     (second debug))))
       ((unless (booleanp debug))
        (mv-er 2 hard 'deftable$c
               "If provided, ~x0 must be boolean." :debug))
       (size (let ((size (assoc-keyword :size kvl)))
               (and size
                    (second size))))
       ((unless (or (null size)
                    (natp size)))
        (mv-er 2 hard 'deftable$c
               "If provided, ~x0 must be NIL or satisfy NATP." :size))
       (inline (let ((inline (assoc-keyword :inline kvl)))
                 (if inline
                     (second inline)
                     t)))
       ((unless (booleanp inline))
        (mv-er 2 hard 'deftable$c
               "If provided, ~x0 must be boolean." :inline))
       (memoizable (let ((memoizable (assoc-keyword :memoizable kvl)))
                     (and memoizable
                          (second memoizable))))
       ((unless (booleanp memoizable))
        (mv-er 2 hard 'deftable$c
               "If provided, ~x0 must be boolean." :memoizable))
       (executable (let ((executable (assoc-keyword :executable kvl)))
                     (and executable
                          (second executable))))
       ((unless (booleanp executable))
        (mv-er 2 hard 'deftable$c
               "If provided, ~x0 must be boolean." :executable))

       (element-type (let ((element-type (assoc-keyword :element-type kvl)))
                       (if element-type
                           (second element-type)
                           t)))
       (element-stobj-property (and (symbolp element-type)
                                    (getpropc element-type 'acl2::stobj)))
       ((unless (or (acl2-type-spec-p element-type)
                    element-stobj-property))
        (mv-er 2 hard 'deftable$c
               "~x0 must be a stobj name or type-spec: ~x1."
               :element-type element-type))
       (default-value (let ((default-value (assoc-keyword :default-value kvl)))
                        (and default-value
                             (second default-value))))
       ((unless (if (acl2-type-spec-p element-type)
                    (or (typep$ default-value element-type)
                        (and (legal-constantp default-value)
                             (let ((qval (getpropc default-value 'acl2::const)))
                               (typep$ (unquote qval) element-type))))
                    (and element-stobj-property
                         (null default-value))))
        (mv-er 2 hard 'deftable$c
               "Bad ~x0: ~x1.  If ~x0 is provided, ~x2 must be a type-spec and ~
               ~x0 must satisfy it.  Here, ~x2 is ~x3."
               :default-value default-value
               :element-type element-type))
       ((mv default-value default-value-val)
        (if (acl2-type-spec-p element-type)
            (cond ; See comment in `DEFINE-VECTOR$C/PARSE-FORM'
              ((legal-constantp default-value)
               (mv default-value
                   (getpropc default-value 'acl2::const)))
              ((typep$ default-value element-type)
               (mv (symbolicate$ pkg-witness "*" name "-DEFAULT-VALUE*")
                   (kwote default-value)))
              (t
               (mv-er 2 hard 'deftable$c
                      "GUARD VIOLATION: ~x0" :default-value)))
            (mv nil nil)))
       (element-absstobj-info (and element-stobj-property
                                   (getpropc element-type 'acl2::absstobj-info)))
       (element-stobj$a-property (and element-stobj-property
                                      (stobj$a-property element-type (w state))))
       (element-recognizer$a (access stobj$a-property element-stobj$a-property :recognizer))
       (element-creator$a (access stobj$a-property element-stobj$a-property :creator)))

    (mv (list (cons :size size)
              (cons :default-value-val default-value-val)
              (cons :element-stobj-property element-stobj-property)
              (cons :element-absstobj-info element-absstobj-info)
              (cons :element-stobj$a-property element-stobj$a-property)
              (cons :element-recognizer$a element-recognizer$a)
              (cons :element-creator$a element-creator$a)
              (cons :inline inline)
              (cons :executable executable)
              (cons :debug debug))
        (make table$c-property
              :name name
              :test test
              :recognizer recognizer
              :creator creator
              :accessor accessor
              :updater updater
              :boundp boundp
              :getp getp
              :remover remover
              :count count
              :keys keys
              :clear clear
              :init init
              :contents contents
              :contents-recognizer contents-recognizer
              :element-type element-type
              :default-value default-value
              :memoizable memoizable
              :theory (symbolicate$ pkg-witness name "-THEORY")
              :pkg-witness pkg-witness))))


;;;; `DEFTABLE$C/MAKE-DEFSTOBJ-DOUBLETS'
(defun deftable$c/make-defstobj-doublets (property)
  (declare (xargs :mode :program
                  :guard (table$c-property-p property)))
  (b* ((pkg-witness (access table$c-property property :pkg-witness))
       (table (access table$c-property property :name))
       (doublets ())
       (contents (access table$c-property property :contents))
       (contents-recognizer (access table$c-property property :contents-recognizer))
       (contents-recognizer-stobj-default (symbolicate$ pkg-witness contents "P"))
       (doublets (if (eq contents-recognizer-stobj-default contents-recognizer)
                     doublets
                     (cons (list contents-recognizer-stobj-default
                                 contents-recognizer)
                           doublets)))
       (recognizer (access table$c-property property :recognizer))
       (recognizer-stobj-default (symbolicate$ pkg-witness table "P"))
       (doublets (if (eq recognizer-stobj-default recognizer)
                     doublets
                     (cons (list recognizer-stobj-default
                                 recognizer)
                           doublets)))
       (creator (access table$c-property property :creator))
       (creator-stobj-default (symbolicate$ pkg-witness "CREATE-" table))
       (doublets (if (eq creator-stobj-default creator)
                     doublets
                     (cons (list creator-stobj-default
                                 creator)
                           doublets)))
       (accessor (access table$c-property property :accessor))
       (accessor-stobj-default (symbolicate$ pkg-witness contents "-GET"))
       (doublets (if (eq accessor-stobj-default accessor)
                     doublets
                     (cons (list accessor-stobj-default
                                 accessor)
                           doublets)))
       (updater (access table$c-property property :updater))
       (updater-stobj-default (symbolicate$ pkg-witness contents "-PUT"))
       (doublets (if (eq updater-stobj-default updater)
                     doublets
                     (cons (list updater-stobj-default
                                 updater)
                           doublets)))
       (boundp (access table$c-property property :boundp))
       (boundp-stobj-default (symbolicate$ pkg-witness contents "-BOUNDP"))
       (doublets (if (eq boundp-stobj-default boundp)
                     doublets
                     (cons (list boundp-stobj-default
                                 boundp)
                           doublets)))
       (getp (access table$c-property property :getp))
       (getp-stobj-default (symbolicate$ pkg-witness contents "-GET?"))
       (doublets (if (eq getp-stobj-default getp)
                     doublets
                     (cons (list getp-stobj-default
                                 getp)
                           doublets)))
       (remover (access table$c-property property :remover))
       (remover-stobj-default (symbolicate$ pkg-witness contents "-REM"))
       (doublets (if (eq remover-stobj-default remover)
                     doublets
                     (cons (list remover-stobj-default
                                 remover)
                           doublets)))
       (count (access table$c-property property :count))
       (count-stobj-default (symbolicate$ pkg-witness contents "-COUNT"))
       (doublets (if (eq count-stobj-default count)
                     doublets
                     (cons (list count-stobj-default
                                 count)
                           doublets)))
       (keys (access table$c-property property :keys))
       (keys-stobj-default (symbolicate$ pkg-witness contents "-KEYS"))
       (doublets (if (eq keys-stobj-default keys)
                     doublets
                     (cons (list keys-stobj-default
                                 keys)
                           doublets)))
       (clear (access table$c-property property :clear))
       (clear-stobj-default (symbolicate$ pkg-witness contents "-CLEAR"))
       (doublets (if (eq clear-stobj-default clear)
                     doublets
                     (cons (list clear-stobj-default
                                 clear)
                           doublets)))
       (init (access table$c-property property :init))
       (init-stobj-default (symbolicate$ pkg-witness contents "-INIT"))
       (doublets (if (eq init-stobj-default init)
                     doublets
                     (cons (list init-stobj-default
                                 init)
                           doublets))))
    doublets))


;;;; `DEFTABLE$C/MAKE-DEFSTOBJ-FORM'
(defun deftable$c/make-defstobj-form (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (table$c-property-p property))))
  (b* ((contents (access table$c-property property :contents))
       (element-type (access table$c-property property :element-type))
       (test (access table$c-property property :test))
       (size (cdr (assoc :size tmp)))
       (element-stobj-property (cdr (assoc :element-stobj-property tmp)))
       (default-value-val (cdr (assoc :default-value-val tmp)))
       (doublets (deftable$c/make-defstobj-doublets property))
       (inline (cdr (assoc :inline tmp)))
       (memoizable (access table$c-property property :memoizable))
       (executable (cdr (assoc :executable tmp))))

    `(defstobj ,(access table$c-property property :name)
       (,contents :type (acl2::hash-table ,test ,size ,element-type)
                  ,@(and (not element-stobj-property)
                         `(:initially ,(unquote default-value-val))))
       :renaming ,doublets
       :inline ,inline
       :non-memoizable ,(not memoizable)
       :non-executable ,(not executable))))


;;;; `DEFTABLE$C/MAKE-FI-BINDINGS'
(defun deftable$c/make-fi-bindings (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (table$c-property-p property))))
  (b* ((element-recognizer$a (cdr (assoc :element-recognizer$a tmp)))
       (element-creator$a (cdr (assoc :element-creator$a tmp)))
       (test (access table$c-property property :test))
       (element-type (access table$c-property property :element-type))
       (default-value (access table$c-property property :default-value))
       (contents-recognizer (access table$c-property property :contents-recognizer))
       (recognizer (access table$c-property property :recognizer))
       (creator (access table$c-property property :creator))
       (accessor (access table$c-property property :accessor))
       (updater (access table$c-property property :updater))
       (boundp (access table$c-property property :boundp))
       (getp (access table$c-property property :getp))
       (remover (access table$c-property property :remover))
       (count (access table$c-property property :count))
       (keys (access table$c-property property :keys))
       (clear (access table$c-property property :clear))
       (init (access table$c-property property :init)))

    `((lem/table$c::key-guard ,(case test
                                 (eq
                                  'symbolp)
                                 (eql
                                  'eqlablep)
                                 (t
                                  `(lambda (key)
                                     t))))
      (lem/table$c::element-recognizer ,(or element-recognizer$a
                                            `(lambda (value)
                                               ,(typep$expansion 'value element-type))))
      (lem/table$c::default-value ,(or element-creator$a
                                       `(lambda ()
                                          ,default-value)))
      (lem/table$c::contents-recognizer ,contents-recognizer)
      (lem/table$c::recognizer ,recognizer)
      (lem/table$c::creator ,creator)
      (lem/table$c::accessor ,accessor)
      (lem/table$c::updater ,updater)
      (lem/table$c::boundp ,boundp)
      (lem/table$c::getp ,getp)
      (lem/table$c::remover ,remover)
      (lem/table$c::count ,count)
      (lem/table$c::keys ,keys)
      (lem/table$c::clear ,clear)
      (lem/table$c::init ,init))))


;;;; `DEFTABLE$C/MAKE-THEOREMS'
(defun deftable$c/make-theorems (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (table$c-property-p property))))
  (b* ((table (access table$c-property property :name))
       (recognizer (access table$c-property property :recognizer))
       (creator (access table$c-property property :creator))
       (accessor (access table$c-property property :accessor))
       (updater (access table$c-property property :updater))
       (boundp (access table$c-property property :boundp))
       (getp (access table$c-property property :getp))
       (remover (access table$c-property property :remover))
       (count (access table$c-property property :count))
       (keys (access table$c-property property :keys))
       (clear (access table$c-property property :clear))
       (init (access table$c-property property :init))
       (element-type (access table$c-property property :element-type))
       (default-value (access table$c-property property :default-value))
       (pkg-witness (access table$c-property property :pkg-witness))

       (element-recognizer$a (cdr (assoc :element-recognizer$a tmp)))
       (element-creator$a (cdr (assoc :element-creator$a tmp)))
       (fi-bindings (deftable$c/make-fi-bindings tmp property))

       ;; Theorem Names
       (recognizer-of-creator (symbolicate$ pkg-witness recognizer "-OF-" creator))
       (recognizer-of-updater (symbolicate$ pkg-witness recognizer "-OF-" updater))
       (recognizer-of-remover (symbolicate$ pkg-witness recognizer "-OF-" remover))

       (keys-of-creator (symbolicate$ pkg-witness keys "-OF-" creator))
       (keys-of-updater (symbolicate$ pkg-witness keys "-OF-" updater))
       (keys-of-remover (symbolicate$ pkg-witness keys "-OF-" remover))

       (accessor-of-creator (symbolicate$ pkg-witness accessor "-OF-" creator))
       (accessor-of-updater (symbolicate$ pkg-witness accessor "-OF-" updater))
       (accessor-of-remover (symbolicate$ pkg-witness accessor "-OF-" remover))

       (boundp-rw (symbolicate$ pkg-witness boundp "-RW"))
       (getp-rw (symbolicate$ pkg-witness getp "-RW"))
       (count-rw (symbolicate$ pkg-witness count "-RW"))
       (clear-rw (symbolicate$ pkg-witness clear "-RW"))
       (init-rw (symbolicate$ pkg-witness init "-RW")))
    `((set-ignore-ok t)

      (local
        (defthm-fi key-guard-fi
          t
          :rule-classes ()
          :theorem lem/table$c::default-value-constraint
          :bindings ,fi-bindings))

      (local
        (defthm-fi contents-recognizer-fi
          t
          :rule-classes ()
          :theorem lem/table$c::contents-recognizer
          :bindings ,fi-bindings))

      (local
        (defthm-fi recognizer-fi
          t
          :rule-classes ()
          :theorem lem/table$c::recognizer
          :bindings ,fi-bindings))

      (local
        (defthm-fi creator-fi
          t
          :rule-classes ()
          :theorem lem/table$c::creator
          :bindings ,fi-bindings))

      (local
        (defthm-fi accessor-fi
          t
          :rule-classes ()
          :theorem lem/table$c::accessor
          :bindings ,fi-bindings))


      (local
        (defthm-fi updater-fi
          t
          :rule-classes ()
          :theorem lem/table$c::updater
          :bindings ,fi-bindings))

      (local
        (defthm-fi boundp-fi
          t
          :rule-classes ()
          :theorem lem/table$c::boundp
          :bindings ,fi-bindings))

      (local
        (defthm-fi getp-fi
          t
          :rule-classes ()
          :theorem lem/table$c::getp
          :bindings ,fi-bindings))

      (local
        (defthm-fi remover-fi
          t
          :rule-classes ()
          :theorem lem/table$c::remover
          :bindings ,fi-bindings))

      (local
        (defthm-fi count-fi
          t
          :rule-classes ()
          :theorem lem/table$c::count
          :bindings ,fi-bindings))

      (local
        (defthm-fi keys-fi
          t
          :rule-classes ()
          :theorem lem/table$c::keys
          :bindings ,fi-bindings))

      (local
        (defthm-fi clear-fi
          t
          :rule-classes ()
          :theorem lem/table$c::clear
          :bindings ,fi-bindings))

      (local
        (defthm-fi init-fi
          t
          :rule-classes ()
          :theorem lem/table$c::init
          :bindings ,fi-bindings))

      (local
        (in-theory
          (current-theory 'acl2::ground-zero)))

      (defthm-fi ,recognizer-of-creator
        (,recognizer (,creator))
        :theorem lem/table$c::recognizer-of-creator
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-updater
        (implies ,(if (eq element-type t)
                      `(,recognizer ,table)
                      `(and (,recognizer ,table)
                            ,(if element-recognizer$a
                                 `(,element-recognizer$a value)
                                 (typep$expansion 'value element-type))))
                 (,recognizer (,updater key value ,table)))
        :theorem lem/table$c::recognizer-of-updater
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-remover
        (implies (,recognizer ,table)
                 (,recognizer (,remover key ,table)))
        :theorem lem/table$c::recognizer-of-remover
        :bindings ,fi-bindings)

      (defthm-fi ,keys-of-creator
        (equal (,keys (,creator))
               nil)
        :theorem lem/table$c::keys-of-creator
        :bindings ,fi-bindings)

      (defthm-fi ,keys-of-updater
        (equal (,keys (,updater key value ,table))
               (set::insert key (,keys ,table)))
        :theorem lem/table$c::keys-of-updater
        :bindings ,fi-bindings)

      (defthm-fi ,keys-of-remover
        (equal (,keys (,remover key ,table))
               (set::delete key (,keys ,table)))
        :theorem lem/table$c::keys-of-remover
        :bindings ,fi-bindings)

      (defthm-fi ,accessor-of-creator
        (equal (,accessor key (,creator))
               ,(if element-creator$a
                    `(,element-creator$a)
                    default-value))
        :theorem lem/table$c::accessor-of-creator
        :bindings ,fi-bindings)

      (defthm-fi ,accessor-of-updater
        (equal (,accessor key1 (,updater key2 value ,table))
               (if (equal key1 key2)
                   value
                   (,accessor key1 ,table)))
        :theorem lem/table$c::accessor-of-updater
        :bindings ,fi-bindings)

      (defthm-fi ,accessor-of-remover
        (equal (,accessor key1 (,remover key2 ,table))
               (if (equal key1 key2)
                   ,(if element-creator$a
                        `(,element-creator$a)
                        default-value)
                   (,accessor key1 ,table)))
        :theorem lem/table$c::accessor-of-remover
        :bindings ,fi-bindings)

      (defthm-fi ,boundp-rw
        (equal (,boundp key ,table)
               (set::in key (,keys ,table)))
        :theorem lem/table$c::boundp-rw
        :bindings ,fi-bindings)

      (defthm-fi ,getp-rw
        (mv-let (v0 v1)
                (,getp key ,table)
          (and (equal v0 (,accessor key ,table))
               (equal v1 (,boundp key ,table))))
        :theorem lem/table$c::getp-rw
        :bindings ,fi-bindings)

      (defthm-fi ,count-rw
        (equal (,count ,table)
               (set::cardinality (,keys ,table)))
        :theorem lem/table$c::count-rw
        :bindings ,fi-bindings)

      (defthm-fi ,clear-rw
        (implies (,recognizer ,table)
                 (equal (,clear ,table)
                        (,creator)))
        :theorem lem/table$c::clear-rw
        :bindings ,fi-bindings)

      (defthm-fi ,init-rw
        (implies (,recognizer ,table)
                 (equal (,init ht-size rehash-size rehash-threshold ,table)
                        (,creator)))
        :theorem lem/table$c::init-rw
        :bindings ,fi-bindings))))


;;;; `DEFTABLE$C-FN'
(defun deftable$c-fn (form debug)
  (declare (xargs :mode :program
                  :guard (true-listp form)))
  `(with-output
     ,@(and (not debug)
            *constructor-output*)
     (make-event
       (b* (((mv tmp property) (deftable$c/parse-form ',form state))

            (name (access table$c-property property :name))
            (element-stobj-property (cdr (assoc :element-stobj-property tmp)))
            (pkg-witness (access table$c-property property :pkg-witness))

            (begin-label (symbolicate$ pkg-witness name "-BEGIN"))
            (end-label (symbolicate$ pkg-witness name "-END"))
            (theory (access table$c-property property :theory))

            (defstobj-form (deftable$c/make-defstobj-form tmp property)))

         `(progn
            (deflabel ,begin-label)

            ,@(let ((default-value (access table$c-property
                                           property
                                           :default-value))
                    (default-value-val (cdr (assoc :default-value-val tmp))))
                (and (not element-stobj-property)
                     (not (getpropc default-value 'acl2::const))
                     `((defconst ,default-value ,default-value-val))))

            ,defstobj-form

            (encapsulate ()

              ,@(and element-stobj-property
                     (let ((element-recognizer$a (cdr (assoc :element-recognizer$a tmp)))
                           (element-creator$a (cdr (assoc :element-creator$a tmp))))
                       `((local
                           (defthm element-constraints
                             (,element-recognizer$a (,element-creator$a)))))))

              (local
                (deflabel end-of-prologue))

              (local
                (include-book "projects/atomic-stobjs/lemmas/table/c" :dir :system))

              (local
                (table acl2::theory-invariant-table nil nil :clear))

              (local
                (in-theory
                  (union-theories (current-theory 'acl2::ground-zero)
                                  (set-difference-theories
                                   (universal-theory 'end-of-prologue)
                                   (universal-theory ',begin-label)))))

              ,@(let ((element-absstobj-info (cdr (assoc :element-absstobj-info tmp))))
                  (and element-absstobj-info
                       `((local
                           (in-theory
                             (enable ,@(strip-cars (cdr element-absstobj-info))))))))

              (local
                (in-theory
                  (e/d (type-spec::theory)
                       ())))

              ,@(deftable$c/make-theorems tmp property))

            (deflabel ,end-label)

            (deftheory-static ,theory
              (strip-theory
               (set-difference-theories
                (current-theory ',end-label)
                (current-theory ',begin-label))))

            (in-theory
              (union-theories (current-theory ',begin-label)
                              (theory ',theory)))

            (table stobj$c ',name ',property))))))


;;;; `DEFTABLE$C'
(defmacro deftable$c
    (&whole form
       name test
     &key
       (size 'nil)
       (element-type 't)
       (default-value 'nil)

       (inline 't)
       (memoizable 'nil)
       (executable 'nil)

       (contents 'nil)
       (contents-recognizer 'nil)
       (recognizer 'nil)
       (creator 'nil)
       (accessor 'nil)
       (updater 'nil)
       (boundp 'nil)
       (getp 'nil)
       (remover 'nil)
       (count 'nil)
       (keys 'nil)
       (clear 'nil)
       (init 'nil)

       (pkg-witness 'nil)
       (debug 'nil))
  (declare (xargs :guard t)
           (ignore name test
                   size element-type
                   default-value

                   inline memoizable executable

                   contents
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
                   init

                   pkg-witness))
  (deftable$c-fn form debug))
