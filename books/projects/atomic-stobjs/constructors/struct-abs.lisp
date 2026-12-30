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


;;;; Prologue
(in-package "ATOMIC-STOBJS")
(set-verify-guards-eagerness 2)

(include-book "std/util/bstar" :dir :system)
(include-book "std/stobjs/absstobjs" :dir :system)

(include-book "../utilities/top")


;;;; Constants
(defconst *defstruct$abs/field-keywords*
  '(:accessor :updater))

(defconst *defstruct$abs/body-keywords*
  '(:logic :exec
    :recognizer :creator :clear :fixer :equiv
    :view :copy :export :import
    :executable :attachable :pkg-witness :debug))


;;;; `DEFSTRUCT$ABS/PARSE-FIELD-DESCRIPTOR'
(defun defstruct$abs/parse-field-descriptor (form name pkg-witness state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (consp form)
                              (legal-variablep name)
                              (pkg-witness-p pkg-witness)))
           (ignore state))
  (b* (((cons field-name kvl) form)
       ((unless (legal-variablep field-name))
        (mv-er 3 hard 'defstruct$abs
               "Invalid field name: ~x0." field-name))
       ((unless (and (keyword-value-listp kvl)
                     (subsetp (evens kvl) *defstruct$abs/field-keywords* :test 'eq)))
        (mv-er 3 hard 'defstruct$abs
               "Invalid field descriptor: ~x0.~%~
                The valid field keywords are ~x1"
               form *defstruct$abs/field-keywords*))

       (accessor (let ((accessor (assoc-keyword :accessor kvl)))
                   (if accessor
                       (second accessor)
                       (symbolicate$ pkg-witness name "-" field-name))))
       ((unless (legal-variablep accessor))
        (mv-er 3 hard 'defstruct$abs
               "~x0 is not a legal variable name." accessor))
       (updater (let ((updater (assoc-keyword :updater kvl)))
                  (if updater
                      (second updater)
                      (symbolicate$ pkg-witness name "-" field-name "-SET"))))
       ((unless (legal-variablep updater))
        (mv-er 3 hard 'defstruct$abs
               "~x0 is not a legal variable name." updater)))
    (mv field-name accessor updater)))


;;;; `DEFSTRUCT$ABS/PARSE-FIELD-DESCRIPTORS-ACC'
(defun defstruct$abs/parse-field-descriptors-acc
    ;; NOTE: This function returns its values reversed relative to FDS.
    (fds name pkg-witness state
     field-names accessors updaters)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (alistp fds)
                              (legal-variablep name)
                              (pkg-witness-p pkg-witness)
                              (true-listp field-names)
                              (true-listp accessors)
                              (true-listp updaters))))
  (b* (((when (or (endp fds)
                  (atom (car fds))))
        (mv field-names accessors updaters))
       ((mv field-name accessor updater)
        (defstruct$abs/parse-field-descriptor (car fds) name pkg-witness state)))
    (defstruct$abs/parse-field-descriptors-acc
        (cdr fds) name pkg-witness state
        (cons field-name field-names)
        (cons accessor accessors)
        (cons updater updaters))))


;;;; `DEFSTRUCT$ABS/PARSE-FIELD-DESCRIPTORS'
(defun defstruct$abs/parse-field-descriptors (fds name pkg-witness state)
  ;; NOTE: This function returns its values reversed relative to FDS.
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (alistp fds)
                              (legal-variablep name)
                              (pkg-witness-p pkg-witness))))
  (defstruct$abs/parse-field-descriptors-acc
      fds name pkg-witness state
      () () ()))


;;;; `DEFSTRUCT$ABS/SPLIT-BODY-ACC'
(defun defstruct$abs/split-body-acc (body kvl fds)
  ;; NOTE: This function returns its values reversed relative to BODY.
  (declare (xargs :mode :program
                  :guard (and (true-listp body)
                              (keyword-value-listp kvl)
                              (alistp fds))))
  (cond
    ((endp body)
     (mv kvl fds))
    ((atom (car body))
     (defstruct$abs/split-body-acc
         (cddr body) (list* (first body) (second body) kvl) fds))
    (t
     (defstruct$abs/split-body-acc
         (cdr body) kvl (cons (car body) fds)))))


;;;; `DEFSTRUCT$ABS/SPLIT-BODY'
(defun defstruct$abs/split-body (body)
  ;; NOTE: This function returns its values reversed relative to BODY.
  (declare (xargs :mode :program
                  :guard (true-listp body)))
  (defstruct$abs/split-body-acc body () ()))


;;;; `DEFSTRUCT$ABS/PARSE-FORM'
(defun defstruct$abs/parse-form (form state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (true-listp form)))
  (b* ((world (w state))
       ((list* & name body) form)
       ((unless (legal-variablep name))
        (mv-er 2 hard 'defstruct$abs
               "Invalid stobj name: ~x0." name))
       ((mv kvl fds) (defstruct$abs/split-body body))
       ((unless (and (keyword-value-listp kvl)
                     (subsetp (evens kvl) *defstruct$abs/body-keywords* :test 'eq)))
        (mv-er 2 hard 'defstruct$abs
               "Invalid form: ~x0.~%~
                The valid body keywords are ~x1"
               form *defstruct$abs/body-keywords*))

       (pkg-witness (let ((suppliedp (assoc-keyword :pkg-witness kvl)))
                      (pkg-witness-fix (if suppliedp
                                           (second suppliedp)
                                           (current-package state)))))

       (recognizer (let ((recognizer (assoc-keyword :recognizer kvl)))
                     (if recognizer
                         (second recognizer)
                         (symbolicate$ pkg-witness name (make-predicate-suffix name)))))
       ((unless (legal-variablep recognizer))
        (mv-er 2 hard 'defstruct$abs
               "~x0 is not a legal variable name." recognizer))
       (creator (let ((creator (assoc-keyword :creator kvl)))
                  (if creator
                      (second creator)
                      (symbolicate$ pkg-witness "CREATE-" name))))
       ((unless (legal-variablep creator))
        (mv-er 2 hard 'defstruct$abs
               "~x0 is not a legal variable name." creator))
       (clear (let ((clear (assoc-keyword :clear kvl)))
                (if clear
                    (second clear)
                    (symbolicate$ pkg-witness name "-CLR"))))
       ((unless (legal-variablep clear))
        (mv-er 2 hard 'defstruct$abs
               "~x0 is not a legal variable name." clear))
       (fixer (let ((fixer (assoc-keyword :fixer kvl)))
                (if fixer
                    (second fixer)
                    (symbolicate$ pkg-witness name "-FIX"))))
       ((unless (legal-variablep fixer))
        (mv-er 2 hard 'defstruct$abs
               "~x0 is not a legal variable name." fixer))
       (equiv (let ((equiv (assoc-keyword :equiv kvl)))
                (if equiv
                    (second equiv)
                    (symbolicate$ pkg-witness name "-EQV"))))
       ((unless (legal-variablep equiv))
        (mv-er 2 hard 'defstruct$abs
               "~x0 is not a legal variable name." equiv))
       (view (let ((view (assoc-keyword :view kvl)))
               (if view
                   (second view)
                   (symbolicate$ pkg-witness name "-VIEW"))))
       ((unless (legal-variablep view))
        (mv-er 2 hard 'defstruct$abs
               "~x0 is not a legal variable name." view))
       (copy (let ((copy (assoc-keyword :copy kvl)))
               (if copy
                   (second copy)
                   (symbolicate$ pkg-witness name "-COPY"))))
       ((unless (legal-variablep copy))
        (mv-er 2 hard 'defstruct$abs
               "~x0 is not a legal variable name." copy))
       (export (let ((export (assoc-keyword :export kvl)))
                 (if export
                     (second export)
                     (symbolicate$ pkg-witness name "-EXPORT"))))
       ((unless (legal-variablep export))
        (mv-er 2 hard 'defstruct$abs
               "~x0 is not a legal variable name." export))
       (import (let ((import (assoc-keyword :import kvl)))
                 (if import
                     (second import)
                     (symbolicate$ pkg-witness name "-IMPORT"))))
       ((unless (legal-variablep import))
        (mv-er 2 hard 'defstruct$abs
               "~x0 is not a legal variable name." import))

       (debug (let ((debug (assoc-keyword :debug kvl)))
                (and debug
                     (second debug))))
       ((unless (booleanp debug))
        (mv-er 2 hard 'defstruct$abs
               "If provided, ~x0 must be boolean." :debug))
       (executable (let ((executable (assoc-keyword :executable kvl)))
                     (and executable
                          (second executable))))
       ((unless (booleanp executable))
        (mv-er 2 hard 'defstruct$abs
               "If provided, ~x0 must be boolean." :executable))
       (attachable (let ((attachable (assoc-keyword :attachable kvl)))
                     (and attachable
                          (second attachable))))
       ((unless (booleanp attachable))
        (mv-er 2 hard 'defstruct$abs
               "If provided, ~x0 must be boolean." :attachable))

       (logic (let ((logic (assoc-keyword :logic kvl)))
                (if logic
                    (second logic)
                    (symbolicate$ pkg-witness name "$A"))))
       (stobj$a-property (stobj$a-property logic world))
       ((unless (and stobj$a-property
                     (struct$a-property-p stobj$a-property)))
        (mv-er 2 hard 'defstruct$abs
               "~x0 is not the name of a known logical struct interface."
               logic))
       (exec (let ((exec (assoc-keyword :exec kvl)))
               (if exec
                   (second exec)
                   (symbolicate$ pkg-witness name "$C"))))
       (stobj$c-property (stobj$c-property exec world))
       ((unless (and stobj$c-property
                     (struct$c-property-p stobj$c-property)))
        (mv-er 2 hard 'defstruct$abs
               "~x0 is not the name of a known concrete struct."
               exec))

       ((mv fields accessors updaters)
        (defstruct$abs/parse-field-descriptors fds name pkg-witness state))

       (field-types (access struct$a-property stobj$a-property :field-types))
       (field-stobj-properties (loop$ :for field-type :in field-types
                                     :collect (getprop field-type 'acl2::stobj
                                                       nil 'acl2::current-acl2-world
                                                       world)))
       (field-absstobj-infos (loop$ :for field-type :in field-types
                                   :as field-stobj-property :in field-stobj-properties
                                   :when field-stobj-property
                                   :collect (getprop field-type 'acl2::absstobj-info
                                                     nil 'acl2::current-acl2-world
                                                     world)))
       (field-stobj$abs-properties (loop$ :for field-type :in field-types
                                         :collect (stobj$abs-property field-type world)))
       (fields$a (loop$ :for field-stobj$abs-property :in field-stobj$abs-properties
                       :collect (access stobj$abs-property field-stobj$abs-property :name$a)))
       (field-stobj$a-properties (loop$ :for field$a :in fields$a
                                       :collect (stobj$a-property field$a world)))
       (recognizers (loop$ :for field-stobj$abs-property :in field-stobj$abs-properties
                          :as recognizer :in (access struct$a-property stobj$a-property :recognizers)
                          :collect (if field-stobj$abs-property
                                       (access stobj$abs-property field-stobj$abs-property :recognizer)
                                       recognizer)))
       (creators (loop$ :for field-stobj$abs-property :in field-stobj$abs-properties
                       :collect (and field-stobj$abs-property
                                     (access stobj$abs-property field-stobj$abs-property :creator))))
       (fixers (loop$ :for field-stobj$abs-property :in field-stobj$abs-properties
                     :as fixer :in (access struct$a-property stobj$a-property :fixers)
                     :collect (if field-stobj$abs-property
                                  (access stobj$abs-property field-stobj$abs-property :fixer)
                                  fixer)))
       (equivs (loop$ :for field-stobj$abs-property :in field-stobj$abs-properties
                     :as equiv :in (access struct$a-property stobj$a-property :equivs)
                     :collect (if field-stobj$abs-property
                                  (access stobj$abs-property field-stobj$abs-property :equiv)
                                  equiv)))
       (field-copiers (loop$ :for field-stobj$abs-property :in field-stobj$abs-properties
                            :collect (and field-stobj$abs-property
                                          (access stobj$abs-property field-stobj$abs-property :copy))))
       (field-export-recognizers (loop$ :for field-stobj$a-property :in field-stobj$a-properties
                                       :collect (and field-stobj$a-property
                                                     (access stobj$a-property field-stobj$a-property :exportp))))
       (field-exports (loop$ :for field-stobj$abs-property :in field-stobj$abs-properties
                            :collect (and field-stobj$abs-property
                                          (access stobj$abs-property field-stobj$abs-property :export))))
       (field-imports (loop$ :for field-stobj$abs-property :in field-stobj$abs-properties
                            :collect (and field-stobj$abs-property
                                          (access stobj$abs-property field-stobj$abs-property :import))))

       (%name (symbolicate$ pkg-witness "%" name)))

    (mv (list (cons :field-stobj-properties field-stobj-properties)
              (cons :field-absstobj-infos field-absstobj-infos)
              (cons :field-stobj$abs-properties field-stobj$abs-properties)
              (cons :field-stobj$a-properties field-stobj$a-properties)
              (cons :field-export-recognizers field-export-recognizers)
              (cons :fields fields)
              (cons :recognizers recognizers)
              (cons :creators creators)
              (cons :fixers fixers)
              (cons :equivs equivs)
              (cons :field-copiers field-copiers)
              (cons :field-exports field-exports)
              (cons :field-imports field-imports)
              (cons :executable executable)
              (cons :attachable attachable)
              (cons :debug debug)
              (cons :property$a stobj$a-property)
              (cons :property$c stobj$c-property)
              (cons :%name %name)
              (cons :%recognizer (symbolicate$ pkg-witness %name (make-predicate-suffix %name)))
              (cons :%creator (symbolicate$ pkg-witness "CREATE-" %name))
              (cons :%accessors (loop$ :for field :in fields
                                      :collect (symbolicate$ pkg-witness %name "-" field)))
              (cons :%updaters (loop$ :for field :in fields
                                     :collect (symbolicate$ pkg-witness %name "-" field "-SET"))))
        (make struct$abs-property
              :name name
              :name$a logic
              :name$c exec
              :corr (symbolicate$ pkg-witness name "$CORR")
              :recognizer recognizer
              :creator creator
              :clear clear
              :fixer fixer
              :equiv equiv
              :accessors accessors
              :updaters updaters
              :view view
              :copy copy
              :export export
              :import import

              :theory (symbolicate$ pkg-witness name "-THEORY")
              :pkg-witness pkg-witness))))


;;;; `DEFSTRUCT$ABS/FIELD-CONSTRAINTS'
(defun defstruct$abs/field-constraints (tmp property$c property$a property$abs)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (struct$c-property-p property$c)
                              (struct$a-property-p property$a)
                              (struct$abs-property-p property$abs)))
           (ignore property$c property$abs))
  (b* ((recognizers (access struct$a-property property$a :recognizers))
       (creators (access struct$a-property property$a :creators))
       (fixers (access struct$a-property property$a :fixers))
       (equivs (access struct$a-property property$a :equivs))
       (initial-values (access struct$a-property property$a :initial-values))
       (field-export-recognizers (cdr (assoc :field-export-recognizers tmp)))
       (fields (cdr (assoc :fields tmp)))
       (len-fields (len fields))
       (field-copiers (cdr (assoc :field-copiers tmp)))
       (exports (cdr (assoc :field-exports tmp)))
       (imports (cdr (assoc :field-imports tmp))))
    (append
     (loop$ :for recognizer :in recognizers
           :as creator :in creators
           :as initial-value :in initial-values
           :as fixer :in fixers
           :as equiv :in equivs
           :as i :from 0 :to (1- len-fields)
           :when (and recognizer
                      fixer
                      equiv)
           :append `((local
                       (defthm ,(symbolicate$ "ATOMIC-STOBJS" recognizer "-OF-INITIAL-VALUE-" i)
                         (,recognizer ,(if creator
                                           `(,creator)
                                           initial-value))
                         :rule-classes
                         ,(and creator
                               `((:forward-chaining :trigger-terms ((,creator)))))))

                     (local
                       (defthm ,(symbolicate$ "ATOMIC-STOBJS" recognizer "-OF-" fixer "-" i)
                         (,recognizer (,fixer field))
                         :rule-classes
                         ((:forward-chaining :trigger-terms ((,fixer field))))))

                     (local
                       (defthm ,(symbolicate$ "ATOMIC-STOBJS" fixer "-WHEN-" recognizer "-" i)
                         (implies (,recognizer field)
                                  (equal (,fixer field)
                                         field))))

                     (local
                       (defthm ,(symbolicate$ "ATOMIC-STOBJS" equiv "-RW-" i)
                         (equal (,equiv field1 field2)
                                (equal (,fixer field1)
                                       (,fixer field2)))))

                     (local
                       (defequiv ,equiv))

                     (local
                       (defthm ,(symbolicate$ "ATOMIC-STOBJS" fixer "-MOD-" equiv "-" i)
                         (,equiv (,fixer field) (double-rewrite field))))))

     (loop$ :for copy :in field-copiers
           :as fixer :in fixers
           :as i :from 0 :to (1- len-fields)
           :when (and copy
                      fixer)
           :collect `(local
                       (defthm ,(symbolicate$ "ATOMIC-STOBJS" copy "-RW-" i)
                         (equal (,copy field1 field2)
                                (,fixer field2)))))

     (loop$ :for recognizer :in recognizers
           :as fixer :in fixers
           :as equiv :in equivs
           :as exportp :in field-export-recognizers
           :as export :in exports
           :as import :in imports
           :as i :from 0 :to (1- len-fields)
           :when (and recognizer
                      fixer
                      equiv
                      exportp
                      export
                      import)
           :append `((local
                       (defthm ,(symbolicate$ "ATOMIC-STOBJS" exportp "-OF-" export "-" i)
                         (,exportp (,export field))
                         :rule-classes
                         ((:forward-chaining :trigger-terms ((,export field))))))

                     (local
                       (defcong ,equiv equal (,export field) 1))

                     (local
                       (defthm ,(symbolicate$ "ATOMIC-STOBJS" recognizer "-OF-" import "-" i)
                         (,recognizer (,import export field))
                         :rule-classes
                         ((:forward-chaining :trigger-terms ((,import export field))))))

                     (local
                       (defcong ,equiv equal (,import export field) 2))

                     (local
                       (defthm ,(symbolicate$ "ATOMIC-STOBJS" import "-IGNORES-2-" i)
                         (equal (,import export field)
                                (,import export :ignore))
                         :rule-classes
                         ((:rewrite :corollary (implies (syntaxp (not (equal field '':ignore)))
                                                        (equal (,import export field)
                                                               (,import export :ignore)))))))

                     (local
                       (defthm ,(symbolicate$ "ATOMIC-STOBJS" export "-OF-" import "-" i)
                         (implies (,exportp export)
                                  (equal (,export (,import export field))
                                         export))))

                     (local
                       (defthm ,(symbolicate$ "ATOMIC-STOBJS" import "-OF-" export "-" i)
                         (equal (,import (,export field1) field2)
                                (,fixer field1)))))))))


;;;; `DEFSTRUCT$ABS/MAKE-CORR'
(defun defstruct$abs/make-corr (property$c property$a property$abs)
  (declare (xargs :mode :program
                  :guard (and (struct$c-property-p property$c)
                              (struct$a-property-p property$a)
                              (struct$abs-property-p property$abs))))
  (b* ((name$c (access struct$c-property property$c :name))
       (recognizer$c (access struct$c-property property$c :recognizer))
       (accessors$c (access struct$c-property property$c :accessors))

       (name$a (access struct$a-property property$a :name))
       (recognizer$a (access struct$a-property property$a :recognizer))
       (accessors$a (access struct$a-property property$a :accessors))

       (corr (access struct$abs-property property$abs :corr)))

    `((defun-nx ,corr (,name$c ,name$a)
        (declare (xargs :stobjs ,name$c
                        :guard (,recognizer$a ,name$a)))
        (and (,recognizer$c ,name$c)
             (,recognizer$a ,name$a)
             ,@(loop$ :for accessor$c :in accessors$c
                     :as accessor$a :in accessors$a
                     :collect `(non-exec (equal (,accessor$c ,name$c)
                                                (,accessor$a ,name$a))))
             t)))))


;;;; `DEFSTRUCT$ABS/MAKE-DEFABSSTOBJ-FORM'
(defun defstruct$abs/make-defabsstobj-form (tmp property$c property$a property$abs)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (struct$c-property-p property$c)
                              (struct$a-property-p property$a)
                              (struct$abs-property-p property$abs))))
  (b* ((name$c (access struct$c-property property$c :name))
       (recognizer$c (access struct$c-property property$c :recognizer))
       (creator$c (access struct$c-property property$c :creator))
       (accessors$c (access struct$c-property property$c :accessors))
       (updaters$c (access struct$c-property property$c :updaters))

       (recognizer$a (access struct$a-property property$a :recognizer))
       (creator$a (access struct$a-property property$a :creator))
       (accessors$a (access struct$a-property property$a :accessors))
       (updaters$a (access struct$a-property property$a :updaters))

       (name (access struct$abs-property property$abs :name))
       (corr (access struct$abs-property property$abs :corr))
       (recognizer (access struct$abs-property property$abs :recognizer))
       (creator (access struct$abs-property property$abs :creator))
       (accessors (access struct$abs-property property$abs :accessors))
       (updaters (access struct$abs-property property$abs :updaters))

       (%name (cdr (assoc :%name tmp)))
       (%recognizer (cdr (assoc :%recognizer tmp)))
       (%creator (cdr (assoc :%creator tmp)))
       (%accessors (cdr (assoc :%accessors tmp)))
       (%updaters (cdr (assoc :%updaters tmp)))
       (executable (cdr (assoc :executable tmp)))
       (attachable (cdr (assoc :attachable tmp)))
       (field-stobj-properties (cdr (assoc :field-stobj-properties tmp))))

    `((defabsstobj-events ,name
        :foundation ,name$c
        :recognizer (,recognizer :logic ,recognizer$a
                                 :exec ,recognizer$c)
        :creator (,creator :logic ,creator$a
                           :exec ,creator$c)
        :corr-fn ,corr
        :non-executable ,(not executable)
        :attachable ,attachable
        :exports (,@(loop$ :for accessor :in accessors
                          :as accessor$c :in accessors$c
                          :as accessor$a :in accessors$a
                          :as stobj-property :in field-stobj-properties
                          :as updater :in updaters
                          :collect `(,accessor :logic ,accessor$a
                                               :exec ,accessor$c
                                               ,@(and stobj-property
                                                      `(:updater ,updater))))
                    ,@(loop$ :for updater :in updaters
                            :as updater$c :in updaters$c
                            :as updater$a :in updaters$a
                            :collect `(,updater :logic ,updater$a
                                                :exec ,updater$c))))

      (defabsstobj ,%name
        :foundation ,name$c
        :recognizer (,%recognizer :logic ,recognizer$a
                                  :exec ,recognizer$c)
        :creator (,%creator :logic ,creator$a
                            :exec ,creator$c)
        :corr-fn ,corr
        :congruent-to ,name
        :non-executable t
        :exports (,@(loop$ :for %accessor :in %accessors
                          :as accessor$c :in accessors$c
                          :as accessor$a :in accessors$a
                          :as stobj-property :in field-stobj-properties
                          :as %updater :in %updaters
                          :collect `(,%accessor :logic ,accessor$a
                                                :exec ,accessor$c
                                                ,@(and stobj-property
                                                       `(:updater ,%updater))))
                    ,@(loop$ :for %updater :in %updaters
                            :as updater$c :in updaters$c
                            :as updater$a :in updaters$a
                            :collect `(,%updater :logic ,updater$a
                                                 :exec ,updater$c)))))))


;;;; `DEFSTRUCT$ABS/MAKE-DEFUNS'
(defun defstruct$abs/make-defuns (tmp property$c property$a property$abs)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (struct$c-property-p property$c)
                              (struct$a-property-p property$a)
                              (struct$abs-property-p property$abs)))
           (ignore property$c))
  (b* ((pkg-witness (access struct$abs-property property$abs :pkg-witness))
       (name (access struct$abs-property property$abs :name))
       (name1 (symbolicate$ pkg-witness name 1))
       (name2 (symbolicate$ pkg-witness name 2))
       (recognizer (access struct$abs-property property$abs :recognizer))
       (accessors (access struct$abs-property property$abs :accessors))
       (updaters (access struct$abs-property property$abs :updaters))

       (clear (access struct$abs-property property$abs :clear))
       (fixer (access struct$abs-property property$abs :fixer))
       (equiv (access struct$abs-property property$abs :equiv))
       (copy (access struct$abs-property property$abs :copy))
       (export (access struct$abs-property property$abs :export))
       (import (access struct$abs-property property$abs :import))

       (%name (cdr (assoc :%name tmp)))

       (name$a (access struct$a-property property$a :name))
       (pkg-witness$a (access struct$a-property property$a :pkg-witness))
       (creator$a (access struct$a-property property$a :creator))
       (fixer$a (access struct$a-property property$a :fixer))
       (equiv$a (access struct$a-property property$a :equiv))
       (copy$a (access struct$a-property property$a :copy))
       (exportp$a (access struct$a-property property$a :exportp))
       (export$a (access struct$a-property property$a :export))
       (import$a (access struct$a-property property$a :import))

       (fields (cdr (assoc :fields tmp)))
       (len-fields (len fields))
       (fixers (cdr (assoc :fixers tmp)))
       (equivs (cdr (assoc :equivs tmp)))
       ;; (field-copiers (cdr (assoc :field-copiers tmp)))
       (exports (cdr (assoc :field-exports tmp)))
       ;; (field-imports (cdr (assoc :field-imports tmp)))

       (import$a-ignores-2 (symbolicate$ pkg-witness$a import$a "-IGNORES-2"))

       (clear-rw (symbolicate$ pkg-witness clear "-RW"))
       (fixer-rw (symbolicate$ pkg-witness fixer "-RW"))
       (equiv-rw (symbolicate$ pkg-witness equiv "-RW"))
       (copy-rw (symbolicate$ pkg-witness copy "-RW"))
       (copy$a-rw (symbolicate$ pkg-witness$a copy$a "-RW"))
       (export-rw (symbolicate$ pkg-witness export "-RW"))
       (import-rw (symbolicate$ pkg-witness import "-RW"))

       (field (symbolicate$ pkg-witness "FIELD"))
       (field1 (symbolicate$ pkg-witness field 1))
       (field2 (symbolicate$ pkg-witness field 2))
       (x (symbolicate$ pkg-witness "X")))

    `((defun-inline ,clear (,name)
        (declare (xargs :stobjs ,name
                        :type-prescription :none))
        (with-local-stobj ,%name
          (mv-let (,%name ,name)
                  (swap-stobjs ,%name ,name)
            ,name)))

      (defthm ,clear-rw
        (equal (,clear ,name)
               (,creator$a)))

      (local
        (in-theory
          (disable (:d ,clear)
                   (:e ,clear))))

      (defun-inline ,fixer (,name)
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

      (defun ,equiv (,%name ,name)
        (declare (xargs :stobjs (,%name ,name)
                        :type-prescription :none))
        (and ,@(loop$ :for accessor :in accessors
                     :as equiv :in equivs
                     :collect `(,(or equiv 'equal)
                                 (,accessor ,%name)
                                 (,accessor ,name)))
             t))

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

      (defun ,copy (,%name ,name)
        (declare (xargs :stobjs (,%name ,name)
                        :type-prescription :none)
                 ,@(and (zp len-fields)
                        `((ignorable ,name))))
        ,(loop$ :with body := `(,fixer ,%name)
               :with fields := (reverse fields)
               :with fixers := (reverse fixers)
               :with accessors := (reverse accessors)
               :with updaters := (reverse updaters)
               :do
               (progn
                 (cond
                   ((endp fields)
                    (return body))
                   (t
                    (setq body (let ((accessor (car accessors))
                                     (updater (car updaters))
                                     (fixer (car fixers)))
                                 `(let* ((,field2 (,accessor ,name))
                                         (,field1 ,(if fixer
                                                       `(mbe :logic (,fixer ,field2)
                                                             :exec ,field2)
                                                       field2))
                                         (,%name (,updater ,field1 ,%name)))
                                    ,body)))))
                 (setq fields (cdr fields))
                 (setq fixers (cdr fixers))
                 (setq accessors (cdr accessors))
                 (setq updaters (cdr updaters)))))

      (defthm ,copy-rw
        (equal (,copy ,%name ,name)
               (,copy$a ,%name ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,copy ,%name ,name)
                                     (,copy$a (double-rewrite ,%name)
                                              (double-rewrite ,name)))))
        :hints
        (("Goal"
          :in-theory (e/d (,copy$a
                           ,(symbolicate$ pkg-witness$a name$a "-EXTENSIONALITY"))
                          (,copy$a-rw)))))

      (local
        (in-theory
          (disable ,copy)))

      (defun ,export (,name)
        (declare (xargs :stobjs ,name
                        :type-prescription :none))
        (list ',name$a
              ,@(loop$ :for field :in fields
                      :as accessor :in accessors
                      :as export :in exports
                      :collect `(let ((,field (,accessor ,name)))
                                  ,(if export
                                       `(,export ,field)
                                       field)))))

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

      (defun ,import (,x ,name)
        (declare (xargs :stobjs ,name
                        :guard (,exportp$a ,x)
                        :verify-guards nil
                        :type-prescription :none))
        (if (mbt (,exportp$a ,x))
            (let ((,x (cdr ,x)))
              ,@(and (zp len-fields)
                     `((declare (ignore ,x))))
              ,(loop$ :with i := (1- len-fields)
                     :with body := `(,fixer ,name)
                     :with fields := (reverse fields)
                     :with updaters := (reverse updaters)
                     :do
                     (progn
                       (cond
                         ((endp fields)
                          (return body))
                         (t
                          (setq body `(let* ((,(car fields) (nth ,i ,x))
                                             (,name (,(car updaters) ,(car fields) ,name)))
                                        ,body))))
                       (setq fields (cdr fields))
                       (setq updaters (cdr updaters))
                       (setq i (1- i)))))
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


;;;; `DEFSTRUCT$ABS-FN'
(defun defstruct$abs-fn (form debug)
  (declare (xargs :mode :program
                  :guard (true-listp form)))
  `(with-output
     ,@(and (not debug)
            *constructor-output*)
     (make-event
       (b* (((mv tmp property$abs) (defstruct$abs/parse-form ',form state))
            (property$a (cdr (assoc :property$a tmp)))
            (property$c (cdr (assoc :property$c tmp)))

            (name (access struct$abs-property property$abs :name))
            (pkg-witness (access struct$abs-property property$abs :pkg-witness))

            (begin-label (symbolicate$ pkg-witness name "-BEGIN"))
            (end-label (symbolicate$ pkg-witness name "-END"))
            (theory (access struct$abs-property property$abs :theory)))

         `(progn
            (deflabel ,begin-label)

            (encapsulate ()

              ,@(defstruct$abs/field-constraints tmp property$c property$a property$abs)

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

              ,@(let ((field-absstobj-infos (cdr (assoc :field-absstobj-infos tmp))))
                  (loop$ :for field-absstobj-info :in field-absstobj-infos
                        :when field-absstobj-info
                        :collect `(local
                                    (in-theory
                                      (enable ,@(strip-cars (cdr field-absstobj-info)))))))

              (local
                (in-theory
                  (enable ,(access struct$a-property property$a :theory)
                          ,(access struct$c-property property$c :theory))))

              (local
                (in-theory
                  (e/d ,(let* ((fields (cdr (assoc :fields tmp)))
                               (len-fields (len fields))
                               (recognizers (cdr (assoc :recognizers tmp)))
                               (creators (cdr (assoc :creators tmp)))
                               (fixers (cdr (assoc :fixers tmp)))
                               (equivs (cdr (assoc :equivs tmp))))
                          (append
                           (loop$ :for i :from 0 :to (1- len-fields)
                                 :as recognizer :in recognizers
                                 :as creator :in creators
                                 :when creator
                                 :collect (symbolicate$ "ATOMIC-STOBJS"
                                                        recognizer "-OF-INITIAL-VALUE-" i))
                           (loop$ :for i :from 0 to (1- len-fields)
                                 :as recognizer :in recognizers
                                 :as fixer :in fixers
                                 :when fixer
                                 :collect (symbolicate$ "ATOMIC-STOBJS"
                                                        recognizer "-OF-" fixer "-" i))
                           (loop$ :for i :from 0 to (1- len-fields)
                                 :as recognizer :in recognizers
                                 :as fixer :in fixers
                                 :when fixer
                                 :collect (symbolicate$ "ATOMIC-STOBJS" fixer
                                                        "-WHEN-" recognizer "-" i))
                           (loop$ :for i :from 0 to (1- len-fields)
                                 :as fixer :in fixers
                                 :as equiv :in equivs
                                 :when equiv
                                 :collect (symbolicate$ "ATOMIC-STOBJS" fixer
                                                        "-MOD-" equiv "-" i))))
                       (,@(let ((recognizers (access struct$a-property property$a :recognizers))
                                (fixers (access struct$a-property property$a :fixers))
                                (equivs (access struct$a-property property$a :equivs)))
                            (loop$ :for recognizer :in recognizers
                                  :as fixer :in fixers
                                  :as equiv :in equivs
                                  :when (and recognizer
                                             fixer
                                             equiv)
                                  :append (list recognizer
                                                fixer
                                                equiv)))))))

              ,@(defstruct$abs/make-corr property$c property$a property$abs)

              ,@(defstruct$abs/make-defabsstobj-form tmp property$c property$a property$abs)

              ,@(defstruct$abs/make-defuns tmp property$c property$a property$abs))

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


;;;; `DEFSTRUCT$ABS'
(defmacro defstruct$abs
    (&whole form
       name
     &body body)
  (declare (xargs :guard t)
           (ignore name))
  (b* (((mv kvl &)
        (defstruct$abs/split-body body))
       (debug (let ((debug (assoc-keyword :debug kvl)))
                (and debug
                     (second debug)))))
    (defstruct$abs-fn form debug)))
