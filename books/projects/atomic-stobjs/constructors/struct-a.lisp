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
(include-book "../lemmas/struct/a")
|#

(include-book "std/util/bstar" :dir :system)

(include-book "../utilities/top")
(include-book "../lemmas/struct/list-defuns")


;;;; Constants
(defconst *defstruct$a/field-keywords*
  '(:field-type :initial-value
    :recognizer :fixer :equiv :accessor :updater))

(defconst *defstruct$a/body-keywords*
  '(:recognizer :creator :fixer :equiv :view
    :copy :exportp :export :import
    :pkg-witness :debug))


;;;; `DEFSTRUCT$A/PARSE-FIELD-DESCRIPTOR'
(defun defstruct$a/parse-field-descriptor (form name pkg-witness state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (consp form)
                              (legal-variablep name)
                              (pkg-witness-p pkg-witness))))
  (b* (((cons field-name kvl) form)
       ((unless (legal-variablep field-name))
        (mv-er 17 hard 'defstruct$a
               "Invalid field name: ~x0." field-name))
       ((unless (and (keyword-value-listp kvl)
                     (subsetp (evens kvl) *defstruct$a/field-keywords* :test 'eq)))
        (mv-er 17 hard 'defstruct$a
               "Invalid field descriptor: ~x0.~%~
                The valid field keywords are ~x1"
               form *defstruct$a/field-keywords*))

       (field-type (let ((field-type (assoc-keyword :field-type kvl)))
                     (and field-type
                          (second field-type))))
; `FIELD-TYPE' must be a stobj name or `NIL'.  We want to extend to FTY types
; eventually.
       (stobj-property (and field-type
                            (getpropc field-type 'acl2::stobj)))
       ((unless (or (null field-type)
                    stobj-property))
        (mv-er 17 hard 'defstruct$a
               "~x0 must be a stobj name or NIL: ~x1."
               :field-type field-type))
       (initial-value (let ((initial-value (assoc-keyword :initial-value kvl)))
                        (and initial-value
                             (second initial-value))))
       ((unless (cond
                  (stobj-property
                   (null initial-value))
                  ((legal-constantp initial-value)
                   (getpropc initial-value 'acl2::const))
                  (t
                   t)))
        (mv-er 17 hard 'defstruct$a
               "Bad ~x0: ~x1.  If ~x0 is provided, ~x2 must be a NIL and ~
               ~x0 must satisfy it.  Here, ~x2 is ~x3."
               :initial-value initial-value
               :field-type field-type))
       ((mv initial-value initial-value-val)
        (cond
          (stobj-property
           (mv nil nil))
          ((legal-constantp initial-value)
           (mv initial-value
               (getpropc initial-value 'acl2::const)))
          (t
           (mv (symbolicate$ pkg-witness "*" name "-" field-name "-INITIAL-VALUE*")
               (kwote initial-value)))))
       (absstobj-info (and stobj-property
                           (getpropc field-type 'acl2::absstobj-info)))
       (stobj$a-property (and stobj-property
                              (stobj$a-property field-type (w state))))

       ;; We may want to cause an error if FIELD-TYPE is given and at least one of
       ;; RECOGNIZER, FIXER, or EQUIV is given.
       (recognizer (let ((recognizer (assoc-keyword :recognizer kvl)))
                     (cond
                       (stobj$a-property
                        (access stobj$a-property
                                stobj$a-property
                                :recognizer))
                       (recognizer
                        (second recognizer))
                       (t
                        'nil))))
       ((unless (or (null recognizer)
                    (legal-variablep recognizer)))
        (mv-er 17 hard 'defstruct$a
               "~x0 is not a legal variable name." recognizer))
       (creator (and stobj$a-property
                     (access stobj$a-property
                             stobj$a-property
                             :creator)))
       ((unless (or (null creator)
                    (legal-variablep creator)))
        (mv-er 17 hard 'defstruct$a
               "~x0 is not a legal variable name." creator))
       (fixer (let ((fixer (assoc-keyword :fixer kvl)))
                (cond
                  (stobj$a-property
                   (access stobj$a-property
                           stobj$a-property
                           :fixer))
                  (fixer
                   (second fixer))
                  (t
                   'nil))))
       ((unless (or (null fixer)
                    (legal-variablep fixer)))
        (mv-er 17 hard 'defstruct$a
               "~x0 is not a legal variable name." fixer))
       (equiv (let ((equiv (assoc-keyword :equiv kvl)))
                (cond
                  (stobj$a-property
                   (access stobj$a-property
                           stobj$a-property
                           :equiv))
                  (equiv
                   (second equiv))
                  (t
                   'nil))))
       ((unless (or (null equiv)
                    (legal-variablep equiv)))
        (mv-er 17 hard 'defstruct$a
               "~x0 is not a legal variable name." equiv))
       (copy (and stobj$a-property
                  (access stobj$a-property stobj$a-property :copy)))
       (exportp (and stobj$a-property
                     (access stobj$a-property stobj$a-property :exportp)))
       (export (and stobj$a-property
                    (access stobj$a-property stobj$a-property :export)))
       (import (and stobj$a-property
                    (access stobj$a-property stobj$a-property :import)))

       (accessor (let ((accessor (assoc-keyword :accessor kvl)))
                   (if accessor
                       (second accessor)
                       (symbolicate$ pkg-witness name "-" field-name))))
       ((unless (legal-variablep accessor))
        (mv-er 17 hard 'defstruct$a
               "~x0 is not a legal variable name." accessor))
       (updater (let ((updater (assoc-keyword :updater kvl)))
                  (if updater
                      (second updater)
                      (symbolicate$ pkg-witness name "-" field-name "-SET"))))
       ((unless (legal-variablep updater))
        (mv-er 17 hard 'defstruct$a
               "~x0 is not a legal variable name." updater))

       (stobj$a-property (and stobj-property
                              (stobj$a-property field-type (w state)))))
    (mv field-name field-type
        initial-value initial-value-val
        recognizer creator fixer equiv accessor updater
        copy exportp export import
        stobj-property absstobj-info stobj$a-property)))


;;;; `DEFSTRUCT$A/PARSE-FIELD-DESCRIPTORS-ACC'
(defun defstruct$a/parse-field-descriptors-acc
    ;; NOTE: This function returns its values reversed relative to FDS.
    (fds name pkg-witness state
     field-names field-types
     initial-values initial-value-vals
     recognizers creators fixers equivs accessors updaters
     field-copiers field-export-recognizers field-exports field-imports
     field-stobj-properties field-absstobj-infos field-stobj$a-properties)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (alistp fds)
                              (legal-variablep name)
                              (pkg-witness-p pkg-witness)
                              (true-listp field-names)
                              (true-listp field-types)
                              (true-listp initial-values)
                              (true-listp initial-value-vals)
                              (true-listp recognizers)
                              (true-listp creators)
                              (true-listp fixers)
                              (true-listp equivs)
                              (true-listp accessors)
                              (true-listp updaters)
                              (true-listp field-copiers)
                              (true-listp field-export-recognizers)
                              (true-listp field-exports)
                              (true-listp field-imports)
                              (true-listp field-stobj-properties)
                              (true-listp field-absstobj-infos)
                              (true-listp field-stobj$a-properties))))
  (b* (((when (or (endp fds)
                  (atom (car fds))))
        (mv field-names field-types
            initial-values initial-value-vals
            recognizers creators fixers equivs accessors updaters
            field-copiers field-export-recognizers field-exports field-imports
            field-stobj-properties field-absstobj-infos field-stobj$a-properties))
       ((mv field-name field-type
            initial-value initial-value-val
            recognizer creator fixer equiv accessor updater
            field-copier field-export-recognizer field-export field-import
            field-stobj-property field-absstobj-info field-stobj$a-property)
        (defstruct$a/parse-field-descriptor (car fds) name pkg-witness state)))
    (defstruct$a/parse-field-descriptors-acc
        (cdr fds) name pkg-witness state
        (cons field-name field-names)
        (cons field-type field-types)
        (cons initial-value initial-values)
        (cons initial-value-val initial-value-vals)
        (cons recognizer recognizers)
        (cons creator creators)
        (cons fixer fixers)
        (cons equiv equivs)
        (cons accessor accessors)
        (cons updater updaters)
        (cons field-copier field-copiers)
        (cons field-export-recognizer field-export-recognizers)
        (cons field-export field-exports)
        (cons field-import field-imports)
        (cons field-stobj-property field-stobj-properties)
        (cons field-absstobj-info field-absstobj-infos)
        (cons field-stobj$a-property field-stobj$a-properties))))


;;;; `DEFSTRUCT$A/PARSE-FIELD-DESCRIPTORS'
(defun defstruct$a/parse-field-descriptors (fds name pkg-witness state)
  ;; NOTE: This function returns its values reversed relative to FDS.
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (alistp fds)
                              (legal-variablep name)
                              (pkg-witness-p pkg-witness))))
  (defstruct$a/parse-field-descriptors-acc
      fds name pkg-witness state
      () () () ()
      () () () () ()
      () () () ()
      () () () ()))


;;;; `DEFSTRUCT$A/SPLIT-BODY-ACC'
(defun defstruct$a/split-body-acc (body kvl fds)
  ;; NOTE: This function returns its values reversed relative to BODY.
  (declare (xargs :mode :program
                  :guard (and (true-listp body)
                              (keyword-value-listp kvl)
                              (alistp fds))))
  (cond
    ((endp body)
     (mv kvl fds))
    ((atom (car body))
     (defstruct$a/split-body-acc
         (cddr body) (list* (first body) (second body) kvl) fds))
    (t
     (defstruct$a/split-body-acc
         (cdr body) kvl (cons (car body) fds)))))


;;;; `DEFSTRUCT$A/SPLIT-BODY'
(defun defstruct$a/split-body (body)
  ;; NOTE: This function returns its values reversed relative to BODY.
  (declare (xargs :mode :program
                  :guard (true-listp body)))
  (defstruct$a/split-body-acc body () ()))


;;;; `DEFSTRUCT$A/PARSE-FORM'
(defun defstruct$a/parse-form (form state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (true-listp form)))
  (b* (((list* & name body) form)
       ((unless (legal-variablep name))
        (mv-er 2 hard 'defstruct$a
               "Invalid stobj name: ~x0." name))
       ((mv kvl fds) (defstruct$a/split-body body))
       ((unless (and (keyword-value-listp kvl)
                     (subsetp (evens kvl) *defstruct$a/body-keywords* :test 'eq)))
        (mv-er 2 hard 'defstruct$a
               "Invalid form: ~x0.~%~
                The valid body keywords are ~x1"
               form *defstruct$a/body-keywords*))

       (pkg-witness (let ((suppliedp (assoc-keyword :pkg-witness kvl)))
                      (pkg-witness-fix (if suppliedp
                                           (second suppliedp)
                                           (current-package state)))))

       (recognizer (let ((recognizer (assoc-keyword :recognizer kvl)))
                     (if recognizer
                         (second recognizer)
                         (symbolicate$ pkg-witness name (make-predicate-suffix name)))))
       ((unless (legal-variablep recognizer))
        (mv-er 2 hard 'defstruct$a
               "~x0 is not a legal variable name." recognizer))
       (creator (let ((creator (assoc-keyword :creator kvl)))
                  (if creator
                      (second creator)
                      (symbolicate$ pkg-witness "CREATE-" name))))
       ((unless (legal-variablep creator))
        (mv-er 2 hard 'defstruct$a
               "~x0 is not a legal variable name." creator))
       (fixer (let ((fixer (assoc-keyword :fixer kvl)))
                (if fixer
                    (second fixer)
                    (symbolicate$ pkg-witness name "-FIX"))))
       ((unless (legal-variablep fixer))
        (mv-er 2 hard 'defstruct$a
               "~x0 is not a legal variable name." fixer))
       (equiv (let ((equiv (assoc-keyword :equiv kvl)))
                (if equiv
                    (second equiv)
                    (symbolicate$ pkg-witness name "-EQV"))))
       ((unless (legal-variablep equiv))
        (mv-er 2 hard 'defstruct$a
               "~x0 is not a legal variable name." equiv))
       (view (let ((view (assoc-keyword :view kvl)))
               (if view
                   (second view)
                   (symbolicate$ pkg-witness name "-VIEW"))))
       ((unless (legal-variablep view))
        (mv-er 2 hard 'defstruct$a
               "~x0 is not a legal variable name." view))
       (copy (let ((copy (assoc-keyword :copy kvl)))
               (if copy
                   (second copy)
                   (symbolicate$ pkg-witness name "-COPY"))))
       ((unless (legal-variablep copy))
        (mv-er 2 hard 'defstruct$a
               "~x0 is not a legal variable name." copy))
       (export (let ((export (assoc-keyword :export kvl)))
                 (if export
                     (second export)
                     (symbolicate$ pkg-witness name "-EXPORT"))))
       ((unless (legal-variablep export))
        (mv-er 2 hard 'defstruct$a
               "~x0 is not a legal variable name." export))
       (exportp (let ((exportp (assoc-keyword :exportp kvl)))
                  (if exportp
                      (second exportp)
                      (symbolicate$ pkg-witness export (make-predicate-suffix export)))))
       ((unless (legal-variablep exportp))
        (mv-er 2 hard 'defstruct$a
               "~x0 is not a legal variable name." exportp))
       (import (let ((import (assoc-keyword :import kvl)))
                 (if import
                     (second import)
                     (symbolicate$ pkg-witness name "-IMPORT"))))
       ((unless (legal-variablep import))
        (mv-er 2 hard 'defstruct$a
               "~x0 is not a legal variable name." import))

       (debug (let ((debug (assoc-keyword :debug kvl)))
                (and debug
                     (second debug))))
       ((unless (booleanp debug))
        (mv-er 2 hard 'defstruct$a
               "If provided, ~x0 must be boolean." :debug))

       ((mv fields field-types
            initial-values initial-value-vals
            recognizers creators fixers equivs accessors updaters
            field-copiers field-export-recognizers field-exports field-imports
            field-stobj-properties field-absstobj-infos field-stobj$a-properties)
        (defstruct$a/parse-field-descriptors fds name pkg-witness state)))

    (mv (list (cons :fields fields)
              (cons :initial-value-vals initial-value-vals)
              (cons :field-stobj-properties field-stobj-properties)
              (cons :field-absstobj-infos field-absstobj-infos)
              (cons :field-stobj$a-properties field-stobj$a-properties)
              (cons :field-copiers field-copiers)
              (cons :field-export-recognizers field-export-recognizers)
              (cons :field-exports field-exports)
              (cons :field-imports field-imports)
              (cons :debug debug))
        (make struct$a-property
              :name name
              :recognizer recognizer
              :creator creator
              :fixer fixer
              :equiv equiv
              :accessors accessors
              :updaters updaters
              :view view
              :copy copy
              :exportp exportp
              :export export
              :import import

              :field-types field-types
              :initial-values initial-values
              :recognizers recognizers
              :creators creators
              :fixers fixers
              :equivs equivs

              :theory (symbolicate$ pkg-witness name "-THEORY")
              :pkg-witness pkg-witness))))


;;;; `DEFSTRUCT$A/FIELD-CONSTRAINTS'
(defun defstruct$a/field-constraints (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (struct$a-property-p property))))
  (b* ((recognizers (access struct$a-property property :recognizers))
       (creators (access struct$a-property property :creators))
       (fixers (access struct$a-property property :fixers))
       (equivs (access struct$a-property property :equivs))
       (fields (cdr (assoc :fields tmp)))
       (len-fields (len fields))
       (initial-value-vals (cdr (assoc :initial-value-vals tmp)))
       (field-copiers (cdr (assoc :field-copiers tmp)))
       (field-export-recognizers (cdr (assoc :field-export-recognizers tmp)))
       (exports (cdr (assoc :exports tmp)))
       (imports (cdr (assoc :imports tmp))))
    (append
     (loop$ :for recognizer :in recognizers
           :as creator :in creators
           :as initial-value-val :in initial-value-vals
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
                                           initial-value-val))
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


;;;; `DEFSTRUCT$A/MAKE-FI-BINDINGS'
(defun defstruct$a/make-fi-bindings (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (struct$a-property-p property))))
  (b* ((pkg-witness (access struct$a-property property :pkg-witness))
       (name (access struct$a-property property :name))
       (recognizer (access struct$a-property property :recognizer))
       (recognizer-rec (symbolicate$ pkg-witness recognizer "-REC"))
       (creator (access struct$a-property property :creator))
       (creator-rec (symbolicate$ pkg-witness creator "-REC"))
       (fixer (access struct$a-property property :fixer))
       (equiv (access struct$a-property property :equiv))
       (equiv-rec (symbolicate$ pkg-witness equiv "-REC"))
       (accessors (access struct$a-property property :accessors))
       (updaters (access struct$a-property property :updaters))
       (view (access struct$a-property property :view))
       (view-wrapper-rec (symbolicate$ pkg-witness view "-WRAPPER-REC"))
       (copy (access struct$a-property property :copy))
       (copy-rec (symbolicate$ pkg-witness copy "-REC"))
       (exportp (access struct$a-property property :exportp))
       (exportp-rec (symbolicate$ pkg-witness exportp "-REC"))
       (export (access struct$a-property property :export))
       (export-rec (symbolicate$ pkg-witness export "-REC"))
       (import (access struct$a-property property :import))
       (import-rec (symbolicate$ pkg-witness import "-REC"))

       (fields (cdr (assoc :fields tmp)))
       (len-fields (len fields))
       (initial-values (access struct$a-property property :initial-values))
       (recognizers (access struct$a-property property :recognizers))
       (creators (access struct$a-property property :creators))
       (fixers (access struct$a-property property :fixers))
       (equivs (access struct$a-property property :equivs))
       (field-copiers (cdr (assoc :field-copiers tmp)))
       (field-export-recognizers (cdr (assoc :field-export-recognizers tmp)))
       (exports (cdr (assoc :field-exports tmp)))
       (imports (cdr (assoc :field-imports tmp)))

       (i (symbolicate$ pkg-witness "I"))
       (x (symbolicate$ pkg-witness "X"))
       (y (symbolicate$ pkg-witness "Y"))
       (field (symbolicate$ pkg-witness "FIELD")))

    `((lem/struct$a::name (lambda ()
                            ',name))
      (lem/struct$a::n (lambda ()
                         ,len-fields))
      (lem/struct$a::initial-value (lambda (,i)
                                     (case ,i
                                       ,@(loop$ :for i
                                               :from 0
                                               :to (1- len-fields)
                                               :as initial-value :in initial-values
                                               :as creator :in creators
                                               :collect `(,i
                                                          ,(if creator
                                                               `(,creator)
                                                               initial-value))))))
      (lem/struct$a::field-recognizer (lambda (,i ,x)
                                        (case ,i
                                          ,@(loop$ :for i
                                                  :from 0
                                                  :to (1- len-fields)
                                                  :as recognizer :in recognizers
                                                  :collect `(,i
                                                             ,(if recognizer
                                                                  `(,recognizer ,x)
                                                                  't)))
                                          (t t))))
      (lem/struct$a::field-fixer (lambda (,i ,x)
                                   (case ,i
                                     ,@(loop$ :for i
                                             :from 0
                                             :to (1- len-fields)
                                             :as fixer :in fixers
                                             :collect `(,i
                                                        ,(if fixer
                                                             `(,fixer ,x)
                                                             x)))
                                     (t ,x))))
      (lem/struct$a::field-equiv (lambda (,i ,x ,y)
                                   (case ,i
                                     ,@(loop$ :for i
                                             :from 0
                                             :to (1- len-fields)
                                             :as equiv :in equivs
                                             :collect `(,i
                                                        (,(or equiv 'equal) ,x ,y)))
                                     (t (equal ,x ,y)))))
      (lem/struct$a::field-copy (lambda (,i ,x ,y)
                                  (case ,i
                                    ,@(loop$ :for i
                                            :from 0
                                            :to (1- len-fields)
                                            :as fixer :in fixers
                                            :as copy :in field-copiers
                                            :collect `(,i
                                                       ,(cond
                                                          (copy
                                                           `(,copy ,x ,y))
                                                          (fixer
                                                           `(,fixer ,y))
                                                          (t
                                                           y)))))))
      (lem/struct$a::field-export-p (lambda (,i ,x)
                                      (case ,i
                                        ,@(loop$ :for i
                                                :from 0
                                                :to (1- len-fields)
                                                :as recognizer :in recognizers
                                                :as exportp :in field-export-recognizers
                                                :collect `(,i
                                                           ,(cond
                                                              (exportp
                                                               `(,exportp ,x))
                                                              (recognizer
                                                               `(,recognizer ,x))
                                                              (t
                                                               't))))
                                        (t t))))
      (lem/struct$a::field-export (lambda (,i ,x)
                                    (case ,i
                                      ,@(loop$ :for i
                                              :from 0
                                              :to (1- len-fields)
                                              :as fixer :in fixers
                                              :as export :in exports
                                              :collect `(,i
                                                         ,(cond
                                                            (export
                                                             `(,export ,x))
                                                            (fixer
                                                             `(,fixer ,x))
                                                            (t
                                                             x))))
                                      (t t))))
      (lem/struct$a::field-import (lambda (,i ,x ,field)
                                    (case ,i
                                      ,@(loop$ :for i
                                              :from 0
                                              :to (1- len-fields)
                                              :as fixer :in fixers
                                              :as import :in imports
                                              :collect `(,i
                                                         ,(cond
                                                            (import
                                                             `(,import ,x ,field))
                                                            (fixer
                                                             `(,fixer ,x))
                                                            (t
                                                             x))))
                                      (t t))))

      (lem/struct$a::recognizer-rec ,recognizer-rec)
      (lem/struct$a::recognizer ,recognizer)
      (lem/struct$a::creator-rec ,creator-rec)
      (lem/struct$a::creator ,creator)
      (lem/struct$a::fixer ,fixer)
      (lem/struct$a::accessor (lambda (,i ,x)
                                (case ,i
                                  ,@(loop$ :for i
                                          :from 0
                                          :to (1- len-fields)
                                          :as accessor :in accessors
                                          :collect `(,i
                                                     (,accessor ,x)))
                                  (t (let ((,x (,fixer ,x)))
                                       (nth ,i ,x))))))
      (lem/struct$a::updater (lambda (,i ,field ,x)
                               (case ,i
                                 ,@(loop$ :for i
                                         :from 0
                                         :to (1- len-fields)
                                         :as updater :in updaters
                                         :collect `(,i
                                                    (,updater ,field ,x)))
                                 (t (let ((,x (,fixer ,x)))
                                      (update-nth ,i ,field ,x))))))
      (lem/struct$a::view-wrapper-rec ,view-wrapper-rec)
      (lem/struct$a::view-wrapper (lambda (fields)
                                    (,view ,@(loop$ :for i
                                                   :from 0
                                                   :to (1- len-fields)
                                                   :collect `(nth ,i fields)))))
      (lem/struct$a::equiv-rec ,equiv-rec)
      (lem/struct$a::equiv ,equiv)
      (lem/struct$a::copy-rec ,copy-rec)
      (lem/struct$a::copy ,copy)
      (lem/struct$a::exportp-rec ,exportp-rec)
      (lem/struct$a::exportp ,exportp)
      (lem/struct$a::export-rec ,export-rec)
      (lem/struct$a::export ,export)
      (lem/struct$a::import-rec ,import-rec)
      (lem/struct$a::import ,import))))


;;;; `DEFSTRUCT$A/MAKE-DEFUNS'
(defun defstruct$a/make-defuns (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (struct$a-property-p property))))
  (b* ((pkg-witness (access struct$a-property property :pkg-witness))
       (name (access struct$a-property property :name))
       (name1 (symbolicate$ pkg-witness name 1))
       (name2 (symbolicate$ pkg-witness name 2))
       (recognizer (access struct$a-property property :recognizer))
       (recognizer-rec (symbolicate$ pkg-witness recognizer "-REC"))
       (creator (access struct$a-property property :creator))
       (creator-rec (symbolicate$ pkg-witness creator "-REC"))
       (fixer (access struct$a-property property :fixer))
       (equiv (access struct$a-property property :equiv))
       (equiv-rec (symbolicate$ pkg-witness equiv "-REC"))
       (view (access struct$a-property property :view))
       (view-wrapper-rec (symbolicate$ pkg-witness view "-WRAPPER-REC"))
       (accessors (access struct$a-property property :accessors))
       (updaters (access struct$a-property property :updaters))
       (copy (access struct$a-property property :copy))
       (copy-rec (symbolicate$ pkg-witness copy "-REC"))
       (exportp (access struct$a-property property :exportp))
       (exportp-rec (symbolicate$ pkg-witness exportp "-REC"))
       (export (access struct$a-property property :export))
       (export-rec (symbolicate$ pkg-witness export "-REC"))
       (import (access struct$a-property property :import))
       (import-rec (symbolicate$ pkg-witness import "-REC"))

       (initial-values (access struct$a-property property :initial-values))
       (recognizers (access struct$a-property property :recognizers))
       (creators (access struct$a-property property :creators))
       (fixers (access struct$a-property property :fixers))
       (fields (cdr (assoc :fields tmp)))
       (len-fields (len fields))
       ;; (field-copiers (cdr (assoc :field-copiers tmp)))
       (field-export-recognizers (cdr (assoc :field-export-recognizers tmp)))
       (field-exports (cdr (assoc :field-exports tmp)))
       ;; (field-imports (cdr (assoc :field-imports tmp)))
       (fi-bindings (defstruct$a/make-fi-bindings tmp property))

       (field (symbolicate$ pkg-witness "FIELD"))
       (field1 (symbolicate$ pkg-witness field 1))
       (field2 (symbolicate$ pkg-witness field 2))
       (l (symbolicate$ pkg-witness "L"))
       (i (symbolicate$ pkg-witness "I"))
       (n (symbolicate$ pkg-witness "N"))
       (x (symbolicate$ pkg-witness "X"))
       (y (symbolicate$ pkg-witness "Y")))

    `((local
        (defun ,recognizer-rec (,i ,n ,name)
          (declare (xargs :guard (and (natp ,i)
                                      (natp ,n)
                                      (equal (+ ,i ,n) ,len-fields))
                          :verify-guards nil
                          :type-prescription :none
                          :measure (acl2-count ,n))
                   (ignorable ,name))
          (if (or (zp ,n)
                  (not (natp ,i))
                  (not (equal (+ ,i ,n) ,len-fields)))
              t
              (and ,(b* ((pair (assoc 'lem/struct$a::field-recognizer fi-bindings))
                         (lform (second pair))
                         (lform (append (take 2 lform)
                                        `((declare (ignorable ,i ,x)))
                                        (nthcdr 2 lform))))
                      `(,lform ,i (nth-wog ,i ,name)))
                   (,recognizer-rec (1+ ,i) (1- ,n) ,name)))))

      (defun ,recognizer (,name)
        (declare (xargs :guard t
                        :verify-guards nil
                        :type-prescription :none))
        (and (equal (rest-n ,len-fields ,name) ',name)
             ,@(loop$ :for i :from 0 :to (1- len-fields)
                     :as recognizer :in recognizers
                     :when recognizer
                     :collect `(,recognizer (nth-wog ,i ,name)))
             t))

      (local
        (defun ,creator-rec (,i ,n)
          (declare (xargs :guard (and (natp ,i)
                                      (natp ,n)
                                      (equal (+ ,i ,n) ,len-fields))
                          :verify-guards nil
                          :type-prescription :none
                          :measure (acl2-count ,n)))
          (if (or (zp ,n)
                  (not (natp ,i))
                  (not (equal (+ ,i ,n) ,len-fields)))
              ',name
              (cons ,(b* ((pair (assoc 'lem/struct$a::initial-value fi-bindings))
                          (lform (second pair))
                          (lform (append (take 2 lform)
                                         `((declare (ignorable ,i)))
                                         (nthcdr 2 lform))))
                       `(,lform ,i))
                    (,creator-rec (1+ ,i) (1- ,n))))))

      (local
        (in-theory
          (disable (:e ,creator-rec))))

      (defun ,creator ()
        (declare (xargs :guard t
                        :verify-guards nil
                        :type-prescription :none))
        (list* ,@(loop$ :for initial-value :in initial-values
                       :as creator :in creators
                       :collect (if creator
                                    `(,creator)
                                    initial-value))
               ',name))

      (local
        (in-theory
          (disable (:e ,creator))))

      (defun ,fixer (,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none))
        (if (,recognizer ,name)
            ,name
            (,creator)))

      ,@(loop$ :for i :from 0 :to (1- len-fields)
              :as accessor :in accessors
              :as field-fixer :in fixers
              :collect `(defun ,accessor (,name)
                          (declare (xargs :guard (,recognizer ,name)
                                          :verify-guards nil
                                          :type-prescription :none))
                          (let ((,name (,fixer ,name)))
                            ,(if field-fixer
                                 `(,field-fixer (nth-wog ,i ,name))
                                 `(nth-wog ,i ,name)))))

      ,@(loop$ :for i :from 0 :to (1- len-fields)
              :as updater :in updaters
              :as field :in fields
              :as field-recognizer :in recognizers
              :as field-fixer :in fixers
              :collect `(defun ,updater (,field ,name)
                          (declare (xargs :guard ,(if field-recognizer
                                                      `(and (,field-recognizer ,field)
                                                            (,recognizer ,name))
                                                      `(,recognizer ,name))
                                          :verify-guards nil
                                          :type-prescription :none))
                          (let (,@(and field-fixer
                                       `((,field (,field-fixer ,field))))
                                (,name (,fixer ,name)))
                            (,fixer (update-nth-wog ,i ,field ,name)))))

      (local
        (defun ,view-wrapper-rec (,i ,n fields)
          (declare (xargs :guard (and (natp ,i)
                                      (natp ,n)
                                      (equal (+ ,i ,n) ,len-fields)
                                      (,recognizer-rec ,i ,n fields))
                          :verify-guards nil
                          :type-prescription :none
                          :measure (acl2-count ,n)))
          (if (or (zp ,n)
                  (not (natp ,i))
                  (not (equal (+ ,i ,n) ,len-fields)))
              ',name
              (cons ,(b* ((pair (assoc 'lem/struct$a::field-fixer fi-bindings))
                          (lform (second pair))
                          (lform (append (take 2 lform)
                                         `((declare (ignorable ,i ,x)))
                                         (nthcdr 2 lform))))
                       `(,lform ,i (nth-wog ,i fields)))
                    (,view-wrapper-rec (1+ ,i) (1- ,n) fields)))))

      (defun ,view (,@fields)
        (declare (xargs :guard (and ,@(loop$ :for recognizer :in recognizers
                                            :as field :in fields
                                            :when recognizer
                                            :collect `(,recognizer ,field)))
                        :verify-guards nil
                        :type-prescription :none))
        (let (,@(loop$ :for field :in fields
                      :as fixer :in fixers
                      :when fixer
                      :collect `(,field (,fixer ,field))))
          (list* ,@fields ',name)))

      (local
        (defun ,equiv-rec (,i ,n ,name1 ,name2)
          (declare (xargs :guard (and (natp ,i)
                                      (natp ,n)
                                      (equal (+ ,i ,n) ,len-fields)
                                      (,recognizer ,name1)
                                      (,recognizer ,name2))
                          :verify-guards nil
                          :type-prescription :none
                          :measure (acl2-count ,n)))
          (if (or (zp ,n)
                  (not (natp ,i))
                  (not (equal (+ ,i ,n) ,len-fields)))
              t
              (and ,(b* ((pair (assoc 'lem/struct$a::accessor fi-bindings))
                         (lform (second pair))
                         (lform (append (take 2 lform)
                                        `((declare (ignorable ,i ,x)))
                                        (nthcdr 2 lform))))
                      `(equal (,lform ,i ,name1)
                              (,lform ,i ,name2)))
                   (,equiv-rec (1+ ,i) (1- ,n) ,name1 ,name2)))))

      (defun ,equiv (,name1 ,name2)
        (declare (xargs :guard (and (,recognizer ,name1)
                                    (,recognizer ,name2))
                        :verify-guards nil
                        :type-prescription :none)
                 ,@(and (zp len-fields)
                        `((ignorable ,name1 ,name2))))
        (and ,@(loop$ :for accessor :in accessors
                     :collect `(equal (,accessor ,name1)
                                      (,accessor ,name2)))
             t))

      (local
        (defun ,copy-rec (,i ,n ,name1 ,name2)
          (declare (xargs :guard (and (natp ,i)
                                      (natp ,n)
                                      (equal (+ ,i ,n) ,len-fields)
                                      (,recognizer ,name1)
                                      (,recognizer ,name2))
                          :verify-guards nil
                          :type-prescription :none
                          :measure (acl2-count ,n)))
          (if (or (zp ,n)
                  (not (natp ,i))
                  (not (equal (+ ,i ,n) ,len-fields)))
              (,fixer ,name1)
              ,(b* ((pair (assoc 'lem/struct$a::accessor fi-bindings))
                    (lform (second pair))
                    (accessor (append (take 2 lform)
                                      `((declare (ignorable ,i ,x)))
                                      (nthcdr 2 lform)))
                    (pair (assoc 'lem/struct$a::field-copy fi-bindings))
                    (lform (second pair))
                    (field-copy (if (consp lform)
                                    (append (take 2 lform)
                                            `((declare (ignorable ,i ,x ,y)))
                                            (nthcdr 2 lform))
                                    lform))
                    (pair (assoc 'lem/struct$a::updater fi-bindings))
                    (lform (second pair))
                    (updater (append (take 2 lform)
                                     `((declare (ignorable ,i ,field ,x)))
                                     (nthcdr 2 lform))))
                 `(let* ((,field1 (,accessor ,i ,name1))
                         (,field2 (,accessor ,i ,name2))
                         (,field1 (,field-copy ,i ,field1 ,field2))
                         (,name1 (,updater ,i ,field1 ,name1))
                         (,name2 (,updater ,i ,field2 ,name2)))
                    (,copy-rec (1+ ,i) (1- ,n) ,name1 ,name2))))))

      (defun ,copy (,name1 ,name2)
        (declare (xargs :guard (and (,recognizer ,name1)
                                    (,recognizer ,name2))
                        :verify-guards nil
                        :type-prescription :none)
                 ,@(and (zp len-fields)
                        `((ignorable ,name1 ,name2))))
        ,(loop$ :with body := `(,fixer ,name1)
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
                                 `(let* ((,field2 (,accessor ,name2))
                                         (,field1 ,(if fixer
                                                       `(,fixer ,field2)
                                                       field2))
                                         (,name1 (,updater ,field1 ,name1)))
                                    ,body)))))
                 (setq fields (cdr fields))
                 (setq fixers (cdr fixers))
                 (setq accessors (cdr accessors))
                 (setq updaters (cdr updaters)))))

      (local
        (defun ,exportp-rec (,i ,n ,x)
          (declare (xargs :guard (and (natp ,i)
                                      (natp ,n)
                                      (equal (+ ,i ,n) ,len-fields))
                          :verify-guards nil
                          :type-prescription :none
                          :measure (acl2-count ,n)))
          (cond
            ((or (zp ,n)
                 (not (natp ,i))
                 (not (equal (+ ,i ,n) ,len-fields)))
             (null ,x))
            ((atom ,x)
             nil)
            (t
             (and ,(b* ((pair (assoc 'lem/struct$a::field-export-p fi-bindings))
                        (lform (second pair))
                        (field-export-p (append (take 2 lform)
                                                `((declare (ignorable ,i ,x)))
                                                (nthcdr 2 lform))))
                     `(,field-export-p ,i (car ,x)))
                  (,exportp-rec (1+ ,i) (1- ,n) (cdr ,x)))))))

      (defun ,exportp (,x)
        (declare (xargs :guard t
                        :verify-guards nil
                        :type-prescription :none))
        (and (consp ,x)
             (equal (car ,x) ',name)
             (true-listp ,x)
             (equal (len ,x) ,(1+ len-fields))
             ,@(loop$ :for recognizer :in recognizers
                     :as exportp :in field-export-recognizers
                     :as i :from 1 :to len-fields
                     :when recognizer
                     :collect (cond
                                (exportp
                                 `(,exportp (nth ,i ,x)))
                                (recognizer
                                 `(,recognizer (nth ,i ,x)))))
             t))

      (local
        (defun ,export-rec (,i ,n ,name)
          (declare (xargs :guard (and (natp ,i)
                                      (natp ,n)
                                      (equal (+ ,i ,n) ,len-fields)
                                      (,recognizer ,name))
                          :verify-guards nil
                          :type-prescription :none
                          :measure (acl2-count ,n)))
          (if (or (zp ,n)
                  (not (natp ,i))
                  (not (equal (+ ,i ,n) ,len-fields)))
              ()
              ,(b* ((pair (assoc 'lem/struct$a::accessor fi-bindings))
                    (lform (second pair))
                    (accessor (append (take 2 lform)
                                      `((declare (ignorable ,i ,x)))
                                      (nthcdr 2 lform)))
                    (pair (assoc 'lem/struct$a::field-export fi-bindings))
                    (lform (second pair))
                    (field-export (if (consp lform)
                                      (append (take 2 lform)
                                              `((declare (ignorable ,i ,x)))
                                              (nthcdr 2 lform))
                                      lform)))
                 `(let* ((,field (,accessor ,i ,name))
                         (,x (,field-export ,i ,field)))
                    (cons ,x
                          (,export-rec (1+ ,i) (1- ,n) ,name)))))))

      (defun ,export (,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none)
                 ,@(and (zp len-fields)
                        `((ignorable ,name))))
        (list ',name
              ,@(loop$ :for field :in fields
                      :as accessor :in accessors
                      :as export :in field-exports
                      :collect `(let ((,field (,accessor ,name)))
                                  ,(if export
                                       `(,export ,field)
                                       field)))))

      (local
        (defun ,import-rec (,i ,n ,l ,name)
          (declare (xargs :guard (and (natp ,i)
                                      (natp ,n)
                                      (equal (+ ,i ,n) ,len-fields)
                                      (,exportp-rec ,i ,n ,l)
                                      (,recognizer ,name))
                          :verify-guards nil
                          :type-prescription :none
                          :measure (acl2-count ,l)))
          (if (or (zp ,n)
                  (not (natp ,i))
                  (not (equal (+ ,i ,n) ,len-fields))
                  (atom ,l))
              (,fixer ,name)
              ,(b* ((pair (assoc 'lem/struct$a::accessor fi-bindings))
                    (lform (second pair))
                    (accessor (append (take 2 lform)
                                      `((declare (ignorable ,i ,x)))
                                      (nthcdr 2 lform)))
                    (pair (assoc 'lem/struct$a::field-import fi-bindings))
                    (lform (second pair))
                    (field-import (if (consp lform)
                                      (append (take 2 lform)
                                              `((declare (ignorable ,i ,x ,field)))
                                              (nthcdr 2 lform))
                                      lform))
                    (pair (assoc 'lem/struct$a::updater fi-bindings))
                    (lform (second pair))
                    (updater (append (take 2 lform)
                                     `((declare (ignorable ,i ,x)))
                                     (nthcdr 2 lform))))
                 `(let* ((,field (,accessor ,i ,name))
                         (,field (,field-import ,i (car ,l) ,field))
                         (,name (,updater ,i ,field ,name)))
                    (,import-rec (1+ ,i) (1- ,n) (cdr ,l) ,name))))))

      (defun ,import (,x ,name)
        (declare (xargs :guard (and (,exportp ,x)
                                    (,recognizer ,name))
                        :verify-guards nil
                        :type-prescription :none))
        (if (,exportp ,x)
            (let ((,x (cdr ,x)))
              (declare (ignorable ,x))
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
            (,creator))))))


;;;; `DEFSTRUCT$A/MAKE-THEOREMS'
(defun defstruct$a/make-theorems (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (struct$a-property-p property))))
  (b* ((pkg-witness (access struct$a-property property :pkg-witness))
       (name (access struct$a-property property :name))
       (name1 (symbolicate$ pkg-witness name 1))
       (name2 (symbolicate$ pkg-witness name 2))
       (name-equiv (symbolicate$ pkg-witness name "-EQUIV"))
       (recognizer (access struct$a-property property :recognizer))
       (recognizer-rec (symbolicate$ pkg-witness recognizer "-REC"))
       (creator (access struct$a-property property :creator))
       (creator-rec (symbolicate$ pkg-witness creator "-REC"))
       (fixer (access struct$a-property property :fixer))
       (equiv (access struct$a-property property :equiv))
       (equiv-rec (symbolicate$ pkg-witness equiv "-REC"))
       (accessors (access struct$a-property property :accessors))
       (updaters (access struct$a-property property :updaters))
       (view (access struct$a-property property :view))
       (copy (access struct$a-property property :copy))
       (copy-rec (symbolicate$ pkg-witness copy "-REC"))
       (exportp (access struct$a-property property :exportp))
       (exportp-rec (symbolicate$ pkg-witness exportp "-REC"))
       (export (access struct$a-property property :export))
       (export-rec (symbolicate$ pkg-witness export "-REC"))
       (import (access struct$a-property property :import))
       (import-rec (symbolicate$ pkg-witness import "-REC"))

       (initial-values (access struct$a-property property :initial-values))
       (recognizers (access struct$a-property property :recognizers))
       (creators (access struct$a-property property :creators))
       (fixers (access struct$a-property property :fixers))
       (equivs (access struct$a-property property :equivs))
       (fields (cdr (assoc :fields tmp)))
       (len-fields (len fields))
       (field-copiers (cdr (assoc :field-copiers tmp)))
       (field-export-recognizers (cdr (assoc :field-export-recognizers tmp)))
       (exports (cdr (assoc :exports tmp)))
       (imports (cdr (assoc :imports tmp)))
       (fi-bindings (defstruct$a/make-fi-bindings tmp property))

       ;; Theorem Names
       (booleanp-of-recognizer (symbolicate$ pkg-witness "BOOLEANP-OF-" recognizer))

       (recognizer-cr (symbolicate$ pkg-witness recognizer "-CR"))
       (recognizer-of-creator (symbolicate$ pkg-witness recognizer "-OF-" creator))
       (recognizer-of-fixer (symbolicate$ pkg-witness recognizer "-OF-" fixer))
       (booleanp-of-equiv (symbolicate$ pkg-witness "BOOLEANP-OF-" equiv))
       (recognizer-of-view (symbolicate$ pkg-witness recognizer "-OF-" view))
       (recognizer-of-copy (symbolicate$ pkg-witness recognizer "-OF-" copy))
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

       (view-elim (symbolicate$ pkg-witness view "-ELIM"))

       (extensionality (symbolicate$ pkg-witness name "-EXTENSIONALITY"))

       (copy-rw (symbolicate$ pkg-witness copy "-RW"))
       (import-ignores-2 (symbolicate$ pkg-witness import "-IGNORES-2"))
       (export-of-import (symbolicate$ pkg-witness export "-OF-" import))
       (import-of-export (symbolicate$ pkg-witness import "-OF-" export))

       (x (symbolicate$ pkg-witness "X")))

    `((set-ignore-ok t)

      (local
        (defthm name-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            ,@(let ((defuns (loop$ :for recognizer :in recognizers
                                  :as fixer :in fixers
                                  :as equiv :in equivs
                                  :when (member equiv '(iff))
                                  :append (list recognizer
                                                fixer
                                                equiv))))
                (and defuns
                     `(:in-theory (enable ,@defuns))))
            :by (:functional-instance lem/struct$a::name-tp
                                      ,@fi-bindings)))))

      (local
        (defthm-fi recognizer-rec-fi
          t
          :rule-classes ()
          :theorem lem/struct$a::recognizer-rec
          :bindings ,fi-bindings))

      (local
        (defthm recognizer-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :expand ((:free (i n struct)
                            (,recognizer-rec i n struct)))
            :by (:instance (:functional-instance lem/struct$a::recognizer
                                                 ,@fi-bindings))))))

      (local
        (defthm-fi creator-rec-fi
          t
          :rule-classes ()
          :theorem lem/struct$a::creator-rec
          :bindings ,fi-bindings))

      (local
        (defthm creator-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :expand ((:free (i n)
                            (,creator-rec i n)))
            :by (:functional-instance lem/struct$a::creator
                                      ,@fi-bindings)))))

      (local
        (defthm fixer-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,recognizer
                                ,creator)
            :by (:functional-instance lem/struct$a::fixer
                                      ,@fi-bindings)))))

      (local
        (defthm accessor-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,@(loop$ :for fixer :in fixers
                                        :when fixer
                                        :collect fixer))
            :by (:functional-instance lem/struct$a::accessor
                                      ,@fi-bindings)))))

      (local
        (defthm updater-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,@(loop$ :for fixer :in fixers
                                        :when fixer
                                        :collect fixer))
            :by (:functional-instance lem/struct$a::updater
                                      ,@fi-bindings)))))

      (local
        (defthm view-wrapper-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            ,@(let ((fixers (loop$ :for fixer :in fixers
                                  :when fixer
                                  :collect fixer)))
                (and fixers
                     `(:in-theory (disable ,@fixers))))
            :by (:functional-instance lem/struct$a::view-wrapper-rec
                                      ,@fi-bindings)))))

      (local
        (defthm view-wrapper-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            ,@(let ((fixers (loop$ :for fixer :in fixers
                                  :when fixer
                                  :collect fixer)))
                (and fixers
                     `(:in-theory (disable ,@fixers))))
            :by (:functional-instance lem/struct$a::view-wrapper
                                      ,@fi-bindings)))))

      (local
        (defthm equiv-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,@accessors)
            :by (:functional-instance lem/struct$a::equiv-rec
                                      ,@fi-bindings)))))

      (local
        (defthm equiv-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,@accessors)
            :expand ((:free (i n struct1 struct2)
                            (,equiv-rec i n struct1 struct2)))
            :by (:functional-instance lem/struct$a::equiv
                                      ,@fi-bindings)))))

      (local
        (in-theory
          (current-theory 'acl2::ground-zero)))

      (local
        (in-theory
          (e/d (,@(loop$ :for i :from 0 :to (1- len-fields)
                        :as recognizer :in recognizers
                        :as creator :in creators
                        :when creator
                        :collect (symbolicate$ "ATOMIC-STOBJS" recognizer "-OF-INITIAL-VALUE-" i))
                  ,@(loop$ :for i :from 0 to (1- len-fields)
                          :as recognizer :in recognizers
                          :as fixer :in fixers
                          :when fixer
                          :collect (symbolicate$ "ATOMIC-STOBJS" recognizer "-OF-" fixer "-" i))
                  ,@(loop$ :for i :from 0 to (1- len-fields)
                          :as recognizer :in recognizers
                          :as fixer :in fixers
                          :when fixer
                          :collect (symbolicate$ "ATOMIC-STOBJS" fixer "-WHEN-" recognizer "-" i))
                  ,@(loop$ :for i :from 0 to (1- len-fields)
                          :as fixer :in fixers
                          :as equiv :in equivs
                          :when equiv
                          :collect (symbolicate$ "ATOMIC-STOBJS" fixer "-MOD-" equiv "-" i)))
               (,@(remove nil recognizers :test 'eq)
                  ,@(remove nil fixers :test 'eq)
                  ,@(remove nil equivs :test 'eq)))))

      ;; Verify Guards
      (verify-guards ,recognizer
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/struct$a::recognizer)
                                    ,@fi-bindings))))

      (verify-guards ,creator
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/struct$a::creator)
                                    ,@fi-bindings))))

      (verify-guards ,fixer
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/struct$a::fixer)
                                    ,@fi-bindings))))

      ,@(loop$ :for i :from 0 :to (1- len-fields)
              :as accessor :in accessors
              :collect `(verify-guards ,accessor
                          :hints
                          (("Goal"
                            :use ((:instance (:functional-instance (:guard-theorem lem/struct$a::accessor)
                                                                   ,@fi-bindings)
                                             (i ,i)
                                             (struct ,name)))))))

      ,@(loop$ :for i :from 0 :to (1- len-fields)
              :as updater :in updaters
              :as field :in fields
              :collect `(verify-guards ,updater
                          :hints
                          (("Goal"
                            :use ((:instance (:functional-instance (:guard-theorem lem/struct$a::updater)
                                                                   ,@fi-bindings)
                                             (i ,i)
                                             (field ,field)
                                             (struct ,name)))))))

      (verify-guards ,view
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/struct$a::view-wrapper)
                                    ,@fi-bindings))))

      (verify-guards ,equiv
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/struct$a::equiv)
                                    ,@fi-bindings))))

      ;; Return Values
      (defthm-fi ,booleanp-of-recognizer
        (booleanp (,recognizer ,name))
        :rule-classes
        ((:rewrite :corollary (equal (booleanp (,recognizer ,name)) t))
         (:type-prescription :typed-term (,recognizer ,name)))
        :theorem lem/struct$a::booleanp-of-recognizer
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-cr
        (implies (,recognizer ,name)
                 (or (and (consp ,name)
                          (not (true-listp ,name)))
                     (and (symbolp ,name)
                          (not (equal ,name nil))
                          (not (equal ,name t)))))
        :rule-classes :compound-recognizer
        :theorem lem/struct$a::recognizer-cr
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-creator
        (,recognizer (,creator))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,creator)) t))
         (:forward-chaining :trigger-terms ((,creator))))
        :theorem lem/struct$a::recognizer-of-creator
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-fixer
        (,recognizer (,fixer ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,fixer ,name)) t))
         (:forward-chaining :trigger-terms ((,fixer ,name))))
        :theorem lem/struct$a::recognizer-of-fixer
        :bindings ,fi-bindings)

      ,@(loop$ :for recognizer :in recognizers
              :as accessor :in accessors
              :as i :from 0 :to (1- len-fields)
              :when recognizer
              :collect
              `(defthm ,(symbolicate$ pkg-witness recognizer "-OF-" accessor)
                 (,recognizer (,accessor ,name))
                 :rule-classes
                 (:rewrite
                  (:forward-chaining :trigger-terms ((,accessor ,name))))
                 :hints
                 (("Goal"
                   :use ((:instance (:functional-instance lem/struct$a::field-recognizer-of-accessor
                                                          ,@fi-bindings)
                                    (i ,i)
                                    (struct ,name)))))))

      ,@(loop$ :for updater :in updaters
              :as field :in fields
              :as i :from 0 :to (1- len-fields)
              :collect
              `(defthm ,(symbolicate$ pkg-witness recognizer "-OF-" updater)
                 (,recognizer (,updater ,field ,name))
                 :rule-classes
                 ((:rewrite :corollary (equal (,recognizer (,updater ,field ,name)) t))
                  (:forward-chaining :trigger-terms ((,updater ,field ,name))))
                 :hints
                 (("Goal"
                   :use ((:instance (:functional-instance lem/struct$a::recognizer-of-updater
                                                          ,@fi-bindings)
                                    (i ,i)
                                    (field ,field)
                                    (struct ,name)))))))

      (defthm ,recognizer-of-view
        (,recognizer (,view ,@fields))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,view ,@fields)) t))
         (:forward-chaining :trigger-terms ((,view ,@fields))))
        :hints
        (("Goal"
          :use ((:instance (:functional-instance lem/struct$a::recognizer-of-view-wrapper
                                                 ,@fi-bindings)
                           ,@(and (not (zp len-fields))
                                  `((fields (list ,@fields)))))))))

      (defthm-fi ,booleanp-of-equiv
        (booleanp (,equiv ,name1 ,name2))
        :rule-classes
        ((:rewrite :corollary (equal (booleanp (,equiv ,name1 ,name2)) t))
         (:type-prescription :typed-term (,equiv ,name1 ,name2)))
        :theorem lem/struct$a::booleanp-of-equiv
        :bindings ,fi-bindings)

      ;; Congruences
      (defequiv ,equiv
        :hints
        (("Goal"
          :by (:functional-instance lem/struct$a::equiv-is-an-equivalence
                                    ,@fi-bindings))))

      (defthmd ,equiv-def
        (equal (,equiv ,name1 ,name2)
               (equal (,fixer ,name1) (,fixer ,name2)))
        :rule-classes :definition
        :hints
        (("Goal"
          :by (:functional-instance lem/struct$a::equiv-def
                                    ,@fi-bindings))))

      (defthm-fi ,equiv-when-equal-fixer
        (implies (equal (,fixer ,name1) (,fixer ,name2))
                 (,equiv ,name1 ,name2))
        :theorem lem/struct$a::equiv-when-equal-fixer
        :bindings ,fi-bindings)

      (defthm-fi ,equiv-when-recognizer
        (implies (and (,recognizer ,name1)
                      (,recognizer ,name2))
                 (equal (,equiv ,name1 ,name2)
                        (equal ,name1 ,name2)))
        :theorem lem/struct$a::equiv-when-recognizer
        :bindings ,fi-bindings)

      (defthm-fi ,fixer-when-recognizer
        (implies (,recognizer ,name)
                 (equal (,fixer ,name) ,name))
        :theorem lem/struct$a::fixer-when-recognizer
        :bindings ,fi-bindings)

      (defthm-fi ,fixer-when-not-recognizer
        (implies (not (,recognizer ,name))
                 (equal (,fixer ,name) (,creator)))
        :theorem lem/struct$a::fixer-when-not-recognizer
        :bindings ,fi-bindings)

      (defcong ,equiv equal (,fixer ,name) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/struct$a::equiv-implies-equal-fixer-1
                                    ,@fi-bindings))))

      (defthm-fi ,fixer-mod-equiv
        (,equiv (,fixer ,name) ,name)
        :theorem lem/struct$a::fixer-mod-equiv
        :bindings ,fi-bindings)

      ,@(loop$ :for accessor :in accessors
              :as i :from 0 :to (1- len-fields)
              :collect `(defcong ,equiv equal (,accessor ,name) 1
                          :hints
                          (("Goal"
                            :use ((:instance (:functional-instance lem/struct$a::equiv-implies-equal-accessor-2
                                                                   ,@fi-bindings)
                                             (i ,i)
                                             (struct ,name)
                                             (struct-equiv ,name-equiv)))))))

      ,@(loop$ :for updater :in updaters
              :as equiv :in equivs
              :as field :in fields
              :as i :from 0 :to (1- len-fields)
              :when equiv
              :collect `(defcong ,equiv equal (,updater ,field ,name) 1
                          :hints
                          (("Goal"
                            :use ((:instance (:functional-instance lem/struct$a::field-equiv-implies-equal-updater-2
                                                                   ,@fi-bindings)
                                             (i ,i)
                                             (field ,field)
                                             (field-equiv ,(symbolicate$ pkg-witness field "-EQUIV"))
                                             (struct ,name)))))))

      ,@(loop$ :for updater :in updaters
              :as field :in fields
              :as i :from 0 :to (1- len-fields)
              :collect `(defcong ,equiv equal (,updater ,field ,name) 2
                          :hints
                          (("Goal"
                            :use ((:instance (:functional-instance lem/struct$a::equiv-implies-equal-updater-3
                                                                   ,@fi-bindings)
                                             (i ,i)
                                             (field ,field)
                                             (struct ,name)
                                             (struct-equiv ,name-equiv)))))))

      ,@(loop$ :for i :from 1 :to len-fields
              :as equiv :in equivs
              :as j :from 0 :to (1- len-fields)
              :when equiv
              :collect `(defcong ,equiv equal (,view ,@fields) ,i
                          :hints
                          (("Goal"
                            :in-theory (enable ,view
                                               ,(symbolicate$ "ATOMIC-STOBJS" equiv "-RW-" j))))))

      ;; Interface Theorems
      ,@(loop$ :for accessor :in accessors
              :as field-creator :in creators
              :as initial-value :in initial-values
              :as i :from 0 :to (1- len-fields)
              :collect `(defthm ,(symbolicate$ pkg-witness accessor "-OF-" creator)
                          (equal (,accessor (,creator))
                                 ,(if field-creator
                                      `(,field-creator)
                                      initial-value))
                          :hints
                          (("Goal"
                            :use ((:instance (:functional-instance lem/struct$a::accessor-of-creator
                                                                   ,@fi-bindings)
                                             (i ,i)))))))

      ,@(loop$ :for accessor :in accessors
              :as field :in fields
              :as fixer :in fixers
              :as i :from 0 :to (1- len-fields)
              :collect `(defthm ,(symbolicate$ pkg-witness accessor "-OF-" view)
                          (equal (,accessor (,view ,@fields))
                                 ,(if fixer
                                      `(,fixer ,field)
                                      field))
                          :hints
                          (("Goal"
                            :use ((:instance (:functional-instance lem/struct$a::accessor-of-view-wrapper
                                                                   ,@fi-bindings)
                                             (i ,i)
                                             (fields (list ,@fields))))))))

      ,@(loop$ :for updater :in updaters
              :as field :in fields
              :as fixer :in fixers
              :as equiv :in equivs
              :as i :from 0 :to (1- len-fields)
              :collect (let ((field* (symbolicate$ pkg-witness field "*")))
                         `(defthm ,(symbolicate$ pkg-witness updater "-OF-" view)
                            (equal (,updater ,field* (,view ,@fields))
                                   (,view ,@(update-nth i field* fields)))
                            :hints
                            (("Goal"
                              :use ((:instance (:functional-instance lem/struct$a::updater-of-view-wrapper
                                                                     ,@fi-bindings)
                                               (i ,i)
                                               (field ,field*)
                                               (fields (list ,@fields)))))))))

      (encapsulate ()
        (local
          (defthm nthcdr-of-update-nth
            (implies (and (natp n)
                          (natp i)
                          (< i n))
                     (equal (nthcdr n (update-nth i v x))
                            (nthcdr n x)))))

        (local
          (defthm len-when-nthcdr
            (implies (and (natp n)
                          (atom (nthcdr n x))
                          (nthcdr n x))
                     (equal (len x) n))
            :rule-classes
            ((:forward-chaining :trigger-terms ((nthcdr n x))))))

        (local
          (defthm nthcdr-of-cons
            (equal (nthcdr n (cons a d))
                   (if (zp n)
                       (cons a d)
                       (nthcdr (1- n) d)))))

        (local
          (defthm len-of-cons
            (equal (len (cons a d))
                   (1+ (len d)))))

        (local
          (defthm nth-of-cons
            (equal (nth n (cons a d))
                   (if (zp n)
                       a
                       (nth (1- n) d)))))

        (local
          (in-theory
            (e/d (acl2::nth-wog-rw
                  acl2::update-nth-wog-rw
                  rest-n
                  ,@updaters
                  ,view
                  ,@accessors
                  ,recognizer
                  ,creator
                  ,fixer)
                 (len
                  nthcdr
                  nth
                  update-nth))))

        ,@(let ((accessors-applied (loop$ :for accessor :in accessors
                                         :collect `(,accessor ,name))))
            (loop$ :for updater :in updaters
                  :as field :in fields
                  :as field-recognizer :in recognizers
                  :as field-fixer :in fixers
                  :as field-equiv :in equivs
                  :as i :from 0 :to (1- len-fields)
                  :append
                  `((local
                      (defthm ,(symbolicate$ "ATOMIC-STOBJS" updater "-RW-LEMMA")
                        (implies (and ,@(and field-recognizer
                                             `((,field-recognizer ,field)))
                                      (,recognizer ,name))
                                 (equal (,updater ,field ,name)
                                        (,view ,@(update-nth i field accessors-applied))))
                        :rule-classes ()
                        :hints
                        ((acl2::equal-by-nths-wog-hint))))

                    (defthm ,(symbolicate$ pkg-witness updater "-RW")
                      (equal (,updater ,field ,name)
                             (,view ,@(update-nth i field accessors-applied)))
                      :rule-classes
                      ((:rewrite :corollary (implies (syntaxp (not (and (consp ,name)
                                                                        (eq (car ,name) ',view))))
                                                     (equal (,updater ,field ,name)
                                                            (,view ,@(update-nth i field accessors-applied))))))
                      :hints
                      (("Goal"
                        :use ((:instance ,(symbolicate$ "ATOMIC-STOBJS" updater "-RW-LEMMA")
                                         (,field ,(if field-fixer
                                                      `(,field-fixer ,field)
                                                      field))
                                         (,name (,fixer ,name)))))))))))

      ;; Extensionality
      (defthmd ,extensionality
        (implies (and (,recognizer ,name1)
                      (,recognizer ,name2))
                 (equal (equal ,name1 ,name2)
                        (and ,@(loop$ :for accessor :in accessors
                                     :collect `(equal (,accessor ,name1)
                                                      (,accessor ,name2))))))
        :rule-classes
        ((:rewrite :corollary
                   (implies (or (,recognizer ,name1)
                                (,recognizer ,name2))
                            (equal (equal ,name1 ,name2)
                                   (and (,recognizer ,name1)
                                        (,recognizer ,name2)
                                        ,@(loop$ :for accessor :in accessors
                                                :collect `(equal (,accessor (double-rewrite ,name1))
                                                                 (,accessor (double-rewrite ,name2)))))))))
        :hints
        (("Goal"
          :expand ((:free (i n struct1 struct2)
                          (,equiv-rec i n struct1 struct2)))
          :use ((:instance (:functional-instance lem/struct$a::struct-equality
                                                 ,@fi-bindings)
                           (struct1 ,name1)
                           (struct2 ,name2))))))

      ,@(and (not (zp len-fields))
             `((defthm ,view-elim
                 (implies (,recognizer ,name)
                          (equal (,view ,@(loop$ :for accessor :in accessors
                                                :collect `(,accessor ,name)))
                                 ,name))
                 :rule-classes :elim
                 :hints
                 (("Goal"
                   :in-theory (enable ,extensionality))))))

      (local
        (defthm-fi field-copy-fi
          t
          :rule-classes ()
          :theorem lem/struct$a::field-copy-rw
          :bindings ,fi-bindings))

      (local
        (defthm copy-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (e/d (,copy-rec)
                            (,fixer
                             ,@accessors
                             ,@updaters
                             ,@(loop$ :for fixer :in fixers
                                     :when fixer
                                     :collect fixer)
                             ,@(loop$ :for copy :in field-copiers
                                     :when copy
                                     :collect copy)))
            :by (:functional-instance lem/struct$a::copy-rec
                                      ,@fi-bindings)))))

      (local
        (defthm copy-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :expand ((:free (i n struct1 struct2)
                            (,copy-rec i n struct1 struct2)))
            :in-theory (e/d (,copy)
                            (,fixer
                             ,@accessors
                             ,@updaters
                             ,@(loop$ :for fixer :in fixers
                                     :when fixer
                                     :collect fixer)
                             ,@(loop$ :for copy :in field-copiers
                                     :when copy
                                     :collect copy)))
            :by (:functional-instance lem/struct$a::copy
                                      ,@fi-bindings)))))

      (verify-guards ,copy
        :hints
        (("Goal"
          :use ((:instance (:functional-instance (:guard-theorem lem/struct$a::copy)
                                                 ,@fi-bindings)
                           (struct1 ,name1)
                           (struct2 ,name2))))))

      (defthm-fi ,recognizer-of-copy
        (,recognizer (,copy ,name1 ,name2))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,copy ,name1 ,name2)) t))
         (:forward-chaining :trigger-terms ((,copy ,name1 ,name2))))
        :theorem lem/struct$a::recognizer-of-copy
        :bindings ,fi-bindings)

      (defcong ,equiv equal (,copy ,name1 ,name2) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/struct$a::equiv-implies-equal-copy-1
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,copy ,name1 ,name2) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/struct$a::equiv-implies-equal-copy-2
                                    ,@fi-bindings))))

      (defthm-fi ,copy-rw
        (equal (,copy ,name1 ,name2)
               (,fixer ,name2))
        :theorem lem/struct$a::copy-rw
        :bindings ,fi-bindings)

      (local
        (defthm field-export-p-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (enable equal
                               ,@(loop$ :for i :from 0 :to (1- len-fields)
                                       :as equiv :in equivs
                                       :when equiv
                                       :collect (symbolicate$ "ATOMIC-STOBJS" equiv "-RW-" i))
                               ,@(loop$ :for recognizer :in recognizers
                                       :as fixer :in fixers
                                       :as equiv :in equivs
                                       :when (member equiv '(iff))
                                       :append (list recognizer
                                                     fixer
                                                     equiv)))
            :by (:functional-instance lem/struct$a::field-export-p-of-field-export
                                      ,@fi-bindings)))))

      (local
        (defthm exportp-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (e/d (,exportp-rec)
                            (,@(loop$ :for recognizer :in recognizers
                                     :when recognizer
                                     :collect recognizer)
                               ,@(loop$ :for exportp :in field-export-recognizers
                                       :when exportp
                                       :collect exportp)))
            :by (:functional-instance lem/struct$a::exportp-rec
                                      ,@fi-bindings)))))

      (local
        (defthm exportp-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :expand ((:free (i n x)
                            (,exportp-rec i n x)))
            :in-theory (e/d (len-when-true-listp
                             ,exportp)
                            (,@(loop$ :for recognizer :in recognizers
                                     :when recognizer
                                     :collect recognizer)
                               ,@(loop$ :for exportp :in field-export-recognizers
                                       :when exportp
                                       :collect exportp)))
            :by (:functional-instance lem/struct$a::exportp
                                      ,@fi-bindings)))))

      (local
        (defthm export-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (e/d (,export-rec)
                            (,@accessors
                             ,@(loop$ :for fixer :in fixers
                                     :when fixer
                                     :collect fixer)
                             ,@(loop$ :for export :in exports
                                     :when export
                                     :collect export)))
            :by (:functional-instance lem/struct$a::export-rec
                                      ,@fi-bindings)))))

      (local
        (defthm export-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :expand ((:free (i n x)
                            (,export-rec i n x)))
            :in-theory (e/d (,export)
                            (,@accessors
                             ,@(loop$ :for fixer :in fixers
                                     :when fixer
                                     :collect fixer)
                             ,@(loop$ :for export :in exports
                                     :when export
                                     :collect export)))
            :by (:functional-instance lem/struct$a::export
                                      ,@fi-bindings)))))

      (local
        (defthm import-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (e/d (,import-rec)
                            (,fixer
                             ,@accessors
                             ,@updaters
                             ,@(loop$ :for fixer :in fixers
                                     :when fixer
                                     :collect fixer)
                             ,@(loop$ :for import :in imports
                                     :when import
                                     :collect import)))
            :by (:functional-instance lem/struct$a::import-rec
                                      ,@fi-bindings)))))

      (local
        (defthm import-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :expand ((:free (i n x struct)
                            (,import-rec i n x struct)))
            :in-theory (e/d (,import
                             ,extensionality
                             ,exportp)
                            ())
            :by (:functional-instance lem/struct$a::import
                                      ,@fi-bindings)))))

      (verify-guards ,exportp
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/struct$a::exportp)
                                    ,@fi-bindings))))

      (verify-guards ,export
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/struct$a::export)
                                    ,@fi-bindings))))

      (verify-guards ,import
        :hints
        (("Goal"
          :in-theory (enable ,exportp)
          :use ((:instance (:functional-instance (:guard-theorem lem/struct$a::import)
                                                 ,@fi-bindings)
                           (export ,x)
                           (struct ,name))))))

      (defthm-fi ,exportp-tp
        (booleanp (,exportp ,x))
        :rule-classes
        ((:rewrite :corollary (equal (booleanp (,exportp ,x)) t))
         (:type-prescription :typed-term (,exportp ,x)))
        :theorem lem/struct$a::exportp-tp
        :bindings ,fi-bindings)

      (defthm-fi ,exportp-cr
        (implies (,exportp ,x)
                 (and (consp ,x)
                      (true-listp ,x)))
        :rule-classes :compound-recognizer
        :theorem lem/struct$a::exportp-cr
        :bindings ,fi-bindings)

      (defthm-fi ,exportp-of-export
        (,exportp (,export ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,exportp (,export ,name)) t))
         (:forward-chaining :trigger-terms ((,export ,name))))
        :theorem lem/struct$a::exportp-of-export
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-import
        (,recognizer (,import ,x ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,import ,x ,name)) t))
         (:forward-chaining :trigger-terms ((,import ,x ,name))))
        :theorem lem/struct$a::recognizer-of-import
        :bindings ,fi-bindings)

      (defcong ,equiv equal (,export ,name) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/struct$a::equiv-implies-equal-export-1
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,import ,x ,name) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/struct$a::equiv-implies-equal-import-2
                                    ,@fi-bindings))))

      (defthm-fi ,import-ignores-2
        (equal (,import ,x ,name)
               (,import ,x :ignore))
        :rule-classes
        ((:rewrite :corollary (implies (syntaxp (not (equal ,name '':ignore)))
                                       (equal (,import ,x ,name)
                                              (,import ,x :ignore)))))
        :theorem lem/struct$a::import-ignores-2
        :bindings ,fi-bindings)

      (defthm-fi ,export-of-import
        (implies (,exportp ,x)
                 (equal (,export (,import ,x ,name))
                        ,x))
        :theorem lem/struct$a::export-of-import
        :bindings ,fi-bindings)

      (defthm-fi ,import-of-export
        (equal (,import (,export ,name1) ,name2)
               (,fixer ,name1))
        :theorem lem/struct$a::import-of-export
        :bindings ,fi-bindings))))


;;;; `DEFSTRUCT$A-FN'
(defun defstruct$a-fn (form debug)
  (declare (xargs :mode :program
                  :guard (true-listp form)))
  `(with-output
     ,@(and (not debug)
            *constructor-output*)
     (make-event
       (b* (((mv tmp property) (defstruct$a/parse-form ',form state))

            (name (access struct$a-property property :name))
            (field-stobj-properties (cdr (assoc :field-stobj-properties tmp)))
            (pkg-witness (access struct$a-property property :pkg-witness))

            (begin-label (symbolicate$ pkg-witness name "-BEGIN"))
            (end-label (symbolicate$ pkg-witness name "-END"))
            (theory (access struct$a-property property :theory))
            (exportp (access struct$a-property property :exportp)))

         `(progn
            (deflabel ,begin-label)

            ,@(let ((initial-values (access struct$a-property
                                            property
                                            :initial-values))
                    (initial-value-vals (cdr (assoc :initial-value-vals tmp)))
                    (world (w state)))
                (loop$ :for initial-value :in initial-values
                      :as initial-value-val :in initial-value-vals
                      :as field-stobj-property :in field-stobj-properties
                      :when (and (not field-stobj-property)
                                 (not (getprop initial-value 'acl2::const
                                               nil 'acl2::current-acl2-world
                                               world)))
                      :collect `(defconst ,initial-value ,initial-value-val)))

            (encapsulate ()

              ,@(defstruct$a/field-constraints tmp property)

              (local
                (deflabel end-of-prologue))

              (local
                (defthm len-when-true-listp
                  (implies (and (true-listp x)
                                x)
                           (< 0 (len x)))
                  :rule-classes :linear))

              (local
                (include-book "projects/atomic-stobjs/lemmas/struct/a" :dir :system))

              (local
                (include-book "projects/atomic-stobjs/lemmas/struct/equal-by-nths-wog" :dir :system))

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

              ,@(let ((recognizers (access struct$a-property property :recognizers)))
                  (loop$ :for recognizer :in recognizers
                        :when recognizer
                        :collect `(local
                                    (in-theory
                                      (enable (:e ,recognizer))))))

              (local
                (in-theory
                  (e/d (acl2::nth-wog-rw
                        acl2::update-nth-wog-rw)
                       (,@(let ((recognizers (access struct$a-property property :recognizers))
                                (fixers (access struct$a-property property :fixers))
                                (equivs (access struct$a-property property :equivs)))
                            (loop$ :for recognizer :in recognizers
                                  :as fixer :in fixers
                                  :as equiv :in equivs
                                  :when (and recognizer
                                             fixer
                                             equiv)
                                  :append (list recognizer
                                                fixer
                                                equiv)))))))

              ,@(defstruct$a/make-defuns tmp property)

              ,@(defstruct$a/make-theorems tmp property))

            (deflabel ,end-label)

            (deftheory-static ,theory
              (union-theories
               (strip-theory
                (set-difference-theories
                 (current-theory ',end-label)
                 (current-theory ',begin-label)))
               '((:e ,exportp))))

            (in-theory
              (union-theories (current-theory ',begin-label)
                              (theory ',theory)))

            (table stobj$a ',name ',property))))))


;;;; `DEFSTRUCT$A'
(defmacro defstruct$a
    (&whole form
       name
     &body body)
  (declare (xargs :guard t)
           (ignore name))
  (b* (((mv kvl &)
        (defstruct$a/split-body body))
       (debug (let ((debug (assoc-keyword :debug kvl)))
                (and debug
                     (second debug)))))
    (defstruct$a-fn form debug)))
