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
(include-book "std/lists/top" :dir :system)
(include-book "../lemmas/struct/c")
|#

(include-book "std/util/bstar" :dir :system)
(include-book "projects/type-spec/top" :dir :system)

(include-book "../utilities/top")


(defconst *defstruct$c/field-keywords*
  '(:element-type :initial-value :recognizer :accessor :updater))

(defconst *defstruct$c/body-keywords*
  '(:inline :memoizable :executable
    :recognizer :creator :view
    :pkg-witness :debug))


;;;; `DEFSTRUCT$C/PARSE-FIELD-DESCRIPTOR'
(defun defstruct$c/parse-field-descriptor (form name pkg-witness state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (consp form)
                              (legal-variablep name)
                              (pkg-witness-p pkg-witness))))
  (b* (((cons field-name kvl) form)
       ((unless (legal-variablep field-name))
        (mv-er 12 hard 'defstruct$c
               "Invalid field name: ~x0." field-name))
       ((unless (and (keyword-value-listp kvl)
                     (subsetp (evens kvl) *defstruct$c/field-keywords* :test 'eq)))
        (mv-er 12 hard 'defstruct$c
               "Invalid field descriptor: ~x0.~%~
                The valid field keywords are ~x1"
               form *defstruct$c/field-keywords*))

       (element-type (let ((element-type (assoc-keyword :element-type kvl)))
                       (if element-type
                           (second element-type)
                           t)))
       (field-stobj-property (and (symbolp element-type)
                                  (getpropc element-type 'acl2::stobj)))
       ((unless (or (acl2-type-spec-p element-type)
                    field-stobj-property))
        (mv-er 12 hard 'defstruct$c
               "~x0 must be a stobj name or type-spec: ~x1."
               :element-type element-type))
       (initial-value (let ((initial-value (assoc-keyword :initial-value kvl)))
                        (and initial-value
                             (second initial-value))))
       ((unless (if (acl2-type-spec-p element-type)
                    (or (typep$ initial-value element-type)
                        (and (legal-constantp initial-value)
                             (let ((qval (getpropc initial-value 'acl2::const)))
                               (typep$ (unquote qval) element-type))))
                    (and field-stobj-property
                         (null initial-value))))
        (mv-er 12 hard 'defstruct$c
               "Bad ~x0: ~x1.  If ~x0 is provided, ~x2 must be a type-spec and ~
               ~x0 must satisfy it.  Here, ~x2 is ~x3."
               :initial-value initial-value
               :element-type element-type))
       ((mv initial-value initial-value-val)
        (if (acl2-type-spec-p element-type)
            (cond ; See comment in `DEFINE-VECTOR$C/PARSE-FORM'
              ((legal-constantp initial-value)
               (mv initial-value
                   (getpropc initial-value 'acl2::const)))
              ((typep$ initial-value element-type)
               (mv (symbolicate$ pkg-witness "*" name "-" field-name "-INITIAL-VALUE*")
                   (kwote initial-value)))
              (t
               (mv-er 2 hard 'defstruct$c
                      "GUARD VIOLATION: ~x0" :initial-value)))
            (mv nil nil)))
       (recognizer (let ((recognizer (assoc-keyword :recognizer kvl)))
                     (if recognizer
                         (second recognizer)
                         (symbolicate$ pkg-witness name "-" field-name "-P"))))
       ((unless (legal-variablep recognizer))
        (mv-er 12 hard 'deftable$c
               "~x0 is not a legal variable name." recognizer))
       (accessor (let ((accessor (assoc-keyword :accessor kvl)))
                   (if accessor
                       (second accessor)
                       (symbolicate$ pkg-witness name "-" field-name))))
       ((unless (legal-variablep accessor))
        (mv-er 12 hard 'deftable$c
               "~x0 is not a legal variable name." accessor))
       (updater (let ((updater (assoc-keyword :updater kvl)))
                  (if updater
                      (second updater)
                      (symbolicate$ pkg-witness name "-" field-name "-SET"))))
       ((unless (legal-variablep updater))
        (mv-er 12 hard 'deftable$c
               "~x0 is not a legal variable name." updater))

       (field-absstobj-info (and field-stobj-property
                                 (getpropc element-type 'acl2::absstobj-info)))
       (field-stobj$a-property (and field-stobj-property
                                    (stobj$a-property element-type (w state))))
       (field-recognizer$a (access stobj$a-property field-stobj$a-property :recognizer))
       (field-creator$a (access stobj$a-property field-stobj$a-property :creator)))
    (mv field-name element-type
        initial-value initial-value-val
        recognizer accessor updater
        field-stobj-property field-absstobj-info field-stobj$a-property
        field-recognizer$a field-creator$a)))


;;;; `DEFSTRUCT$C/PARSE-FIELD-DESCRIPTORS-ACC'
(defun defstruct$c/parse-field-descriptors-acc
    ;; NOTE: This function returns its values reversed relative to FDS.
    (fds name pkg-witness state
     field-names element-types
     initial-values initial-value-vals
     recognizers accessors updaters
     field-stobj-properties field-absstobj-infos field-stobj$a-properties
     field-recognizers$a field-creators$a)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (alistp fds)
                              (legal-variablep name)
                              (pkg-witness-p pkg-witness)
                              (true-listp field-names)
                              (true-listp element-types)
                              (true-listp initial-values)
                              (true-listp initial-value-vals)
                              (true-listp recognizers)
                              (true-listp accessors)
                              (true-listp updaters)
                              (true-listp field-stobj-properties)
                              (true-listp field-absstobj-infos)
                              (true-listp field-stobj$a-properties)
                              (true-listp field-recognizers$a)
                              (true-listp field-creators$a))))
  (b* (((when (or (endp fds)
                  (atom (car fds))))
        (mv field-names element-types
            initial-values initial-value-vals
            recognizers accessors updaters
            field-stobj-properties
            field-absstobj-infos
            field-stobj$a-properties
            field-recognizers$a field-creators$a))
       ((mv field-name element-type
            initial-value initial-value-val
            recognizer accessor updater
            field-stobj-property field-absstobj-info field-stobj$a-property
            field-recognizer$a field-creator$a)
        (defstruct$c/parse-field-descriptor (car fds) name pkg-witness state)))
    (defstruct$c/parse-field-descriptors-acc
        (cdr fds) name pkg-witness state
        (cons field-name field-names)
        (cons element-type element-types)
        (cons initial-value initial-values)
        (cons initial-value-val initial-value-vals)
        (cons recognizer recognizers)
        (cons accessor accessors)
        (cons updater updaters)
        (cons field-stobj-property field-stobj-properties)
        (cons field-absstobj-info field-absstobj-infos)
        (cons field-stobj$a-property field-stobj$a-properties)
        (cons field-recognizer$a field-recognizers$a)
        (cons field-creator$a field-creators$a))))


;;;; `DEFSTRUCT$C/PARSE-FIELD-DESCRIPTORS'
(defun defstruct$c/parse-field-descriptors (fds name pkg-witness state)
  ;; NOTE: This function returns its values reversed relative to FDS.
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (alistp fds)
                              (legal-variablep name)
                              (pkg-witness-p pkg-witness))))
  (defstruct$c/parse-field-descriptors-acc
      fds name pkg-witness state
      () () () ()
      () () () ()
      () () () ()))


;;;; `DEFSTRUCT$C/SPLIT-BODY-ACC'
(defun defstruct$c/split-body-acc (body kvl fds)
  ;; NOTE: This function returns its values reversed relative to BODY.
  (declare (xargs :mode :program
                  :guard (and (true-listp body)
                              (keyword-value-listp kvl)
                              (alistp fds))))
  (cond
    ((endp body)
     (mv kvl fds))
    ((atom (car body))
     (defstruct$c/split-body-acc
         (cddr body) (list* (first body) (second body) kvl) fds))
    (t
     (defstruct$c/split-body-acc
         (cdr body) kvl (cons (car body) fds)))))


;;;; `DEFSTRUCT$C/SPLIT-BODY'
(defun defstruct$c/split-body (body)
  ;; NOTE: This function returns its values reversed relative to BODY.
  (declare (xargs :mode :program
                  :guard (true-listp body)))
  (defstruct$c/split-body-acc body () ()))


;;;; `DEFSTRUCT$C/PARSE-FORM'
(defun defstruct$c/parse-form (form state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (true-listp form)))
  (b* (((list* & name body) form)
       ((unless (legal-variablep name))
        (mv-er 2 hard 'defstruct$c
               "Invalid stobj name: ~x0." name))
       ((mv kvl fds) (defstruct$c/split-body body))
       ((unless (and (keyword-value-listp kvl)
                     (subsetp (evens kvl) *defstruct$c/body-keywords* :test 'eq)))
        (mv-er 2 hard 'defstruct$c
               "Invalid form: ~x0.~%~
                The valid body keywords are ~x1"
               form *defstruct$c/body-keywords*))

       (pkg-witness (let ((suppliedp (assoc-keyword :pkg-witness kvl)))
                      (pkg-witness-fix (if suppliedp
                                           (second suppliedp)
                                           (current-package state)))))

       (recognizer (let ((recognizer (assoc-keyword :recognizer kvl)))
                     (if recognizer
                         (second recognizer)
                         (symbolicate$ pkg-witness name (make-predicate-suffix name)))))
       ((unless (legal-variablep recognizer))
        (mv-er 2 hard 'defstruct$c
               "~x0 is not a legal variable name." recognizer))
       (creator (let ((creator (assoc-keyword :creator kvl)))
                  (if creator
                      (second creator)
                      (symbolicate$ pkg-witness "CREATE-" name))))
       ((unless (legal-variablep creator))
        (mv-er 2 hard 'defstruct$c
               "~x0 is not a legal variable name." creator))
       (view (let ((view (assoc-keyword :view kvl)))
               (if view
                   (second view)
                   (symbolicate$ pkg-witness name "-VIEW"))))
       ((unless (legal-variablep view))
        (mv-er 2 hard 'defstruct$c
               "~x0 is not a legal variable name." view))

       (debug (let ((debug (assoc-keyword :debug kvl)))
                (and debug
                     (second debug))))
       ((unless (booleanp debug))
        (mv-er 2 hard 'defstruct$c
               "If provided, ~x0 must be boolean." :debug))
       (inline (let ((inline (assoc-keyword :inline kvl)))
                 (if inline
                     (second inline)
                     t)))
       ((unless (booleanp inline))
        (mv-er 2 hard 'defstruct$c
               "If provided, ~x0 must be boolean." :inline))
       (memoizable (let ((memoizable (assoc-keyword :memoizable kvl)))
                     (and memoizable
                          (second memoizable))))
       ((unless (booleanp memoizable))
        (mv-er 2 hard 'defstruct$c
               "If provided, ~x0 must be boolean." :memoizable))
       (executable (let ((executable (assoc-keyword :executable kvl)))
                     (and executable
                          (second executable))))
       ((unless (booleanp executable))
        (mv-er 2 hard 'defstruct$c
               "If provided, ~x0 must be boolean." :executable))

       ((mv fields element-types
            initial-values initial-value-vals
            recognizers accessors updaters
            field-stobj-properties
            field-absstobj-infos
            field-stobj$a-properties
            field-recognizers$a
            field-creators$a)
        (defstruct$c/parse-field-descriptors fds name pkg-witness state)))

    (mv (list (cons :initial-value-vals initial-value-vals)
              (cons :field-stobj-properties field-stobj-properties)
              (cons :field-absstobj-infos field-absstobj-infos)
              (cons :field-stobj$a-properties field-stobj$a-properties)
              (cons :recognizers$a field-recognizers$a)
              (cons :creators$a field-creators$a)
              (cons :inline inline)
              (cons :executable executable)
              (cons :debug debug)
              (cons :recognizer-rec (symbolicate$ pkg-witness recognizer "-REC"))
              (cons :creator-rec (symbolicate$ pkg-witness creator "-REC"))
              (cons :view-wrapper-rec (symbolicate$ pkg-witness view "-WRAPPER-REC")))
        (make struct$c-property
              :name name
              :recognizer recognizer
              :creator creator
              :view view
              :recognizers recognizers
              :accessors accessors
              :updaters updaters
              :fields fields
              :element-types element-types
              :initial-values initial-values
              :memoizable memoizable
              :theory (symbolicate$ pkg-witness name "-THEORY")
              :pkg-witness pkg-witness))))


;;;; `DEFSTRUCT$C/MAKE-DEFSTOBJ-DOUBLETS'
(defun defstruct$c/make-defstobj-doublets (property)
  (declare (xargs :mode :program
                  :guard (struct$c-property-p property)))
  (b* ((pkg-witness (access struct$c-property property :pkg-witness))
       (name (access struct$c-property property :name))
       (recognizer (access struct$c-property property :recognizer))
       (recognizer-stobj-default (symbolicate$ pkg-witness name "P"))
       (creator (access struct$c-property property :creator))
       (creator-stobj-default (symbolicate$ pkg-witness "CREATE-" name))
       (fields (access struct$c-property property :fields))
       (recognizers (access struct$c-property property :recognizers))
       (recognizer-stobj-defaults (loop$ :for field :in fields
                                        :collect (symbolicate$ pkg-witness name "-" field "P")))
       (accessors (access struct$c-property property :accessors))
       (accessor-stobj-defaults (loop$ :for field :in fields
                                      :collect (symbolicate$ pkg-witness name "-" field)))
       (updaters (access struct$c-property property :updaters))
       (updater-stobj-defaults (loop$ :for field :in fields
                                     :collect (symbolicate$ pkg-witness "UPDATE-" name "-" field))))
    (append (and (not (eq recognizer recognizer-stobj-default))
                 `((,recognizer-stobj-default ,recognizer)))
            (and (not (eq creator creator-stobj-default))
                 `((,creator-stobj-default ,creator)))
            (loop$ :for recognizer :in recognizers
                  :as recognizer-stobj-default :in recognizer-stobj-defaults
                  :when (not (eq recognizer recognizer-stobj-default))
                  :collect `(,recognizer-stobj-default ,recognizer))
            (loop$ :for accessor :in accessors
                  :as accessor-stobj-default :in accessor-stobj-defaults
                  :when (not (eq accessor accessor-stobj-default))
                  :collect `(,accessor-stobj-default ,accessor))
            (loop$ :for updater :in updaters
                  :as updater-stobj-default :in updater-stobj-defaults
                  :when (not (eq updater updater-stobj-default))
                  :collect `(,updater-stobj-default ,updater)))))


;;;; `DEFSTRUCT$C/MAKE-DEFSTOBJ-FORM'
(defun defstruct$c/make-defstobj-form (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (struct$c-property-p property))))
  (b* ((accessors (access struct$c-property property :accessors))
       (element-types (access struct$c-property property :element-types))
       (field-stobj-properties (cdr (assoc :field-stobj-properties tmp)))
       (initial-value-vals (cdr (assoc :initial-value-vals tmp)))
       (doublets (defstruct$c/make-defstobj-doublets property))
       (inline (cdr (assoc :inline tmp)))
       (memoizable (access struct$c-property property :memoizable))
       (executable (cdr (assoc :executable tmp))))

    `(defstobj ,(access struct$c-property property :name)
       ,@(loop$ :for accessor :in accessors
               :as element-type :in element-types
               :as field-stobj-property :in field-stobj-properties
               :as initial-value-val :in initial-value-vals
               :collect `(,accessor
                          :type ,element-type
                          ,@(and (not field-stobj-property)
                                 `(:initially ,(unquote initial-value-val)))))
       :renaming ,doublets
       :inline ,inline
       :non-memoizable ,(not memoizable)
       :non-executable ,(not executable))))


;;;; `DEFSTRUCT$C/MAKE-FI-BINDINGS'
(defun defstruct$c/make-fi-bindings (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (struct$c-property-p property))))
  (b* ((recognizers$a (cdr (assoc :recognizers$a tmp)))
       (creators$a (cdr (assoc :creators$a tmp)))
       (initial-values (access struct$c-property property :initial-values))
       (fields (access struct$c-property property :fields))
       (element-types (access struct$c-property property :element-types))
       (recognizer (access struct$c-property property :recognizer))
       (creator (access struct$c-property property :creator))
       (accessors (access struct$c-property property :accessors))
       (updaters (access struct$c-property property :updaters))
       (view (access struct$c-property property :view))

       (recognizer-rec (cdr (assoc :recognizer-rec tmp)))
       (creator-rec (cdr (assoc :creator-rec tmp)))
       (view-wrapper-rec (cdr (assoc :view-wrapper-rec tmp)))
       (len-fields (len fields)))

    `((lem/struct$c::n (lambda ()
                         ,len-fields))
      (lem/struct$c::field-recognizer (lambda (i x)
                                        (case i
                                          ,@(loop$ :for i
                                                  :from 0
                                                  :to (1- len-fields)
                                                  :as element-type :in element-types
                                                  :as field-recognizer$a :in recognizers$a
                                                  :collect `(,i
                                                             ,(if field-recognizer$a
                                                                  `(,field-recognizer$a x)
                                                                  (typep$expansion 'x element-type))))
                                          (t t))))
      (lem/struct$c::initial-value (lambda (i)
                                     (case i
                                       ,@(loop$ :for i
                                               :from 0
                                               :to (1- len-fields)
                                               :as initial-value :in initial-values
                                               :as field-creator$a :in creators$a
                                               :collect `(,i
                                                          ,(if field-creator$a
                                                               `(,field-creator$a)
                                                               initial-value))))))
      (lem/struct$c::recognizer-rec ,recognizer-rec)
      (lem/struct$c::recognizer ,recognizer)
      (lem/struct$c::creator-rec ,creator-rec)
      (lem/struct$c::creator ,creator)
      (lem/struct$c::accessor (lambda (i struct)
                                (case i
                                  ,@(loop$ :for i
                                          :from 0
                                          :to (1- len-fields)
                                          :as accessor :in accessors
                                          :collect `(,i
                                                     (,accessor struct)))
                                  (t (nth i struct)))))
      (lem/struct$c::updater (lambda (i field struct)
                               (case i
                                 ,@(loop$ :for i
                                         :from 0
                                         :to (1- len-fields)
                                         :as updater :in updaters
                                         :collect `(,i
                                                    (,updater field struct)))
                                 (t (update-nth i field struct)))))
      (lem/struct$c::view-wrapper-rec ,view-wrapper-rec)
      (lem/struct$c::view-wrapper (lambda (fields)
                                    (,view ,@(loop$ :for i
                                                   :from 0
                                                   :to (1- len-fields)
                                                   :collect `(nth ,i fields))))))))



;;;; `DEFSTRUCT$C/MAKE-DEFUNS'
(defun defstruct$c/make-defuns (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (struct$c-property-p property))))
  (b* ((name (access struct$c-property property :name))
       (view (access struct$c-property property :view))
       (recognizers (access struct$c-property property :recognizers))
       (fields (access struct$c-property property :fields))
       (len-fields (len fields))
       (fi-bindings (defstruct$c/make-fi-bindings tmp property))

       (recognizer-rec (cdr (assoc :recognizer-rec tmp)))
       (creator-rec (cdr (assoc :creator-rec tmp)))
       (view-wrapper-rec (cdr (assoc :view-wrapper-rec tmp))))

    `((local
        (defun ,recognizer-rec (i n ,name)
          (declare (xargs :guard (and (natp i)
                                      (natp n)
                                      (<= (+ i n) ,len-fields)
                                      (true-listp ,name))
                          :measure (acl2-count n)))
          (if (or (zp n)
                  (not (natp i))
                  (< ,len-fields (+ i n)))
              t
              (and ,(b* ((pair (assoc 'lem/struct$c::field-recognizer fi-bindings))
                         (lform (second pair))
                         (lform (append (take 2 lform)
                                        '((declare (ignorable i x)))
                                        (nthcdr 2 lform))))
                      `(,lform i (nth i ,name)))
                   (,recognizer-rec (+ 1 i)
                                    (+ -1 n)
                                    ,name)))))

      (local
        (defun ,creator-rec (i n)
          (declare (xargs :guard (and (natp i)
                                      (natp n)
                                      (<= (+ i n) ,len-fields))
                          :measure (acl2-count n)))
          (if (or (zp n)
                  (not (natp i))
                  (< ,len-fields (+ i n)))
              ()
              (cons ,(b* ((pair (assoc 'lem/struct$c::initial-value fi-bindings))
                          (lform (second pair))
                          (lform (append (take 2 lform)
                                         '((declare (ignorable i)))
                                         (nthcdr 2 lform))))
                       `(,lform i))
                    (,creator-rec (+ 1 i) (+ -1 n))))))

      (local
        (defun ,view-wrapper-rec (i n fields)
          (declare (xargs :guard (and (natp i)
                                      (natp n)
                                      (<= (+ i n) ,len-fields)
                                      (true-listp fields))
                          :measure (acl2-count n)))
          (if (or (zp n)
                  (not (natp i))
                  (< ,len-fields (+ i n)))
              ()
              (cons (nth i fields)
                    (,view-wrapper-rec (1+ i)
                                       (1- n)
                                       fields)))))

      (defun ,view (,@fields)
        (declare (xargs :guard (and ,@(loop$ :for recognizer :in recognizers
                                            :as field :in fields
                                            :collect `(,recognizer ,field)))
                        :type-prescription ,(if (zp (len fields))
                                                `(null (,view ,@fields))
                                                `(and (consp (,view ,@fields))
                                                      (true-listp (,view ,@fields))))))
        (list ,@fields)))))



;;;; `DEFSTRUCT$C/MAKE-THEOREMS'
(defun defstruct$c/make-theorems (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (struct$c-property-p property))))
  (b* ((name (access struct$c-property property :name))
       (recognizer (access struct$c-property property :recognizer))
       (creator (access struct$c-property property :creator))
       (fields (access struct$c-property property :fields))
       (element-types (access struct$c-property property :element-types))
       (accessors (access struct$c-property property :accessors))
       (updaters (access struct$c-property property :updaters))
       (view (access struct$c-property property :view))
       (initial-values (access struct$c-property property :initial-values))
       (pkg-witness (access struct$c-property property :pkg-witness))

       (recognizers$a (cdr (assoc :recognizers$a tmp)))
       (creators$a (cdr (assoc :creators$a tmp)))
       (recognizer-rec (cdr (assoc :recognizer-rec tmp)))
       (fi-bindings (defstruct$c/make-fi-bindings tmp property))

       ;; Theorem Names
       (recognizer-of-creator (symbolicate$ pkg-witness recognizer "-OF-" creator))
       (recognizer-of-view (symbolicate$ pkg-witness recognizer "-OF-" view)))

    `((set-ignore-ok t)

      (local
        (defthm-fi field-recognizer-fi
          t
          :rule-classes ()
          :theorem lem/struct$c::natp-of-n
          :bindings ,fi-bindings))

      (local
        (defthm-fi recognizer-rec-fi
          t
          :rule-classes ()
          :theorem lem/struct$c::recognizer-rec
          :bindings ,fi-bindings))

      (local
        (defthm recognizer-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :expand ((:free (i n struct)
                            (,recognizer-rec i n struct)))
            :by (:instance (:functional-instance lem/struct$c::recognizer
                                                 ,@fi-bindings)
                           (struct ,name))))))

      (local
        (defthm-fi creator-rec-fi
          t
          :rule-classes ()
          :theorem lem/struct$c::creator-rec
          :bindings ,fi-bindings))

      (local
        (defthm-fi creator-fi
          t
          :rule-classes ()
          :theorem lem/struct$c::creator
          :bindings ,fi-bindings))

      (local
        (defthm-fi accessor-fi
          t
          :rule-classes ()
          :theorem lem/struct$c::accessor
          :bindings ,fi-bindings))

      (local
        (defthm-fi updater-fi
          t
          :rule-classes ()
          :theorem lem/struct$c::updater
          :bindings ,fi-bindings))

      (local
        (defthm-fi view-wrapper-rec-fi
          t
          :rule-classes ()
          :theorem lem/struct$c::view-wrapper-rec
          :bindings ,fi-bindings))

      (local
        (defthm-fi view-wrapper-fi
          t
          :rule-classes ()
          :theorem lem/struct$c::view-wrapper
          :bindings ,fi-bindings))

      (local
        (in-theory
          (current-theory 'acl2::ground-zero)))

      (defthm-fi ,recognizer-of-creator
        (,recognizer (,creator))
        :theorem lem/struct$c::recognizer-of-creator
        :bindings ,fi-bindings)

      ,@(loop$ :for i :from 0 :to (1- (len fields))
              :as field-recognizer$a :in recognizers$a
              :as updater :in updaters
              :as element-type :in element-types
              :collect
              `(defthm ,(symbolicate$ pkg-witness recognizer "-OF-" updater)
                 (implies ,(cond
                             (field-recognizer$a
                              `(and (,field-recognizer$a field)
                                    (,recognizer ,name)))
                             ((eq element-type t)
                              `(,recognizer ,name))
                             (t
                              `(and ,(typep$expansion 'field element-type)
                                    (,recognizer ,name))))
                          (,recognizer (,updater field ,name)))
                 :hints
                 (("Goal"
                   :use ((:instance (:functional-instance lem/struct$c::recognizer-of-updater
                                                          ,@fi-bindings)
                                    (i ,i)
                                    (v field)
                                    (struct ,name)))))))

      (defthm ,recognizer-of-view
        (implies (and ,@(loop$ :for i :from 0 :to (1- (len fields))
                              :as field-recognizer$a :in recognizers$a
                              :as field :in fields
                              :as element-type :in element-types
                              :when (or field-recognizer$a
                                        (not (eq element-type t)))
                              :collect (cond
                                         (field-recognizer$a
                                          `(,field-recognizer$a ,field))
                                         ((not (eq element-type t))
                                          (typep$expansion field element-type)))))
                 (,recognizer (,view ,@fields)))
        :hints
        (("Goal"
          :expand ((,recognizer (list ,@fields)))
          :use ((:instance (:functional-instance lem/struct$c::recognizer-of-view-wrapper
                                                 ,@fi-bindings)
                           (fields (list ,@fields)))))))

      ,@(loop$ :for i :from 0 :to (1- (len fields))
              :as accessor :in accessors
              :as initial-value :in initial-values
              :as field-creator$a :in creators$a
              :collect
              `(defthm ,(symbolicate$ pkg-witness accessor "-OF-" creator)
                 (equal (,accessor (,creator))
                        ,(if field-creator$a
                             `(,field-creator$a)
                             initial-value))
                 :hints
                 (("Goal"
                   :use ((:instance (:functional-instance lem/struct$c::accessor-of-creator
                                                          ,@fi-bindings)
                                    (i ,i)))))))

      ,@(loop$ :for i :from 0 :to (1- (len fields))
              :as accessor :in accessors
              :as field :in fields
              :collect
              `(defthm ,(symbolicate$ pkg-witness accessor "-OF-" view)
                 (equal (,accessor (,view ,@fields))
                        ,field)
                 :hints
                 (("Goal"
                   :use ((:instance (:functional-instance lem/struct$c::accessor-of-view-wrapper
                                                          ,@fi-bindings)
                                    (i ,i)
                                    (fields (list ,@fields))))))))

      ,@(loop$ :for i :from 0 :to (1- (len fields))
              :as updater :in updaters
              :as field :in fields
              :collect
              `(defthm ,(symbolicate$ pkg-witness updater "-OF-" view)
                 (equal (,updater field* (,view ,@fields))
                        (,view ,@(update-nth i 'field* fields)))
                 :hints
                 (("Goal"
                   :use ((:instance (:functional-instance lem/struct$c::updater-of-view-wrapper
                                                          ,@fi-bindings)
                                    (i ,i)
                                    (v field*)
                                    (fields (list ,@fields))))))))

      (local
        (defthm nth-of-cons
          (equal (nth i (cons a d))
                 (if (zp i)
                     a
                     (nth (1- i) d)))))

      (local
        (in-theory
          (e/d (,@accessors
                ,@updaters
                (:t ,recognizer)
                (:d ,recognizer)
                ,view)
               (nth
                update-nth
                (:i len)))))

      ,@(let ((accessors-applied (loop$ :for accessor :in accessors
                                       :collect `(,accessor ,name))))
          (loop$ :for i :from 0 :to (1- (len fields))
                :as updater :in updaters
                :as field-recognizer$a :in recognizers$a
                :as field :in fields
                :as element-type :in element-types
                :collect
                `(defthm ,(symbolicate$ pkg-witness updater "-RW")
                   (implies ,(cond
                               (field-recognizer$a
                                `(and (,field-recognizer$a ,field)
                                      (,recognizer ,name)))
                               ((eq element-type t)
                                `(,recognizer ,name))
                               (t
                                `(and ,(typep$expansion field element-type)
                                      (,recognizer ,name))))
                            (equal (,updater ,field ,name)
                                   (,view ,@(update-nth i field accessors-applied))))
                   :rule-classes
                   ((:rewrite :corollary (implies (and (syntaxp (not (and (consp ,name)
                                                                          (eq (car ,name)
                                                                              ',view))))
                                                       ,@(cond
                                                           (field-recognizer$a
                                                            `((,field-recognizer$a ,field)))
                                                           ((not (eq element-type t))
                                                            `(,(typep$expansion field element-type))))
                                                       (,recognizer ,name))
                                                  (equal (,updater ,field ,name)
                                                         (,view ,@(update-nth i field accessors-applied))))))
                   :hints
                   ((acl2::equal-by-nths-hint))))))))


;;;; `DEFSTRUCT$C-FN'
(defun defstruct$c-fn (form debug)
  (declare (xargs :mode :program
                  :guard (true-listp form)))
  `(with-output
     ,@(and (not debug)
            *constructor-output*)
     (make-event
       (b* (((mv tmp property) (defstruct$c/parse-form ',form state))

            (name (access struct$c-property property :name))
            (field-stobj-properties (cdr (assoc :field-stobj-properties tmp)))
            (pkg-witness (access struct$c-property property :pkg-witness))

            (begin-label (symbolicate$ pkg-witness name "-BEGIN"))
            (end-label (symbolicate$ pkg-witness name "-END"))
            (theory (access struct$c-property property :theory))

            (defstobj-form (defstruct$c/make-defstobj-form tmp property)))

         `(progn
            (deflabel ,begin-label)

            ,@(let ((initial-values (access struct$c-property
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

            ,defstobj-form

            (encapsulate ()

              ,@(let ((field-recognizers$a (cdr (assoc :recognizers$a tmp)))
                      (field-creators$a (cdr (assoc :creators$a tmp))))
                  (loop$ :for field-recognizer$a :in field-recognizers$a
                        :as field-creator$a :in field-creators$a
                        :as field-stobj-property :in field-stobj-properties
                        :as i :from 0 :to (1- (len field-stobj-properties))
                        :when field-stobj-property
                        :collect
                        `(local
                           (defthm ,(symbolicate$ "ATOMIC-STOBJS" "FIELD-CONSTRAINTS-" i)
                             (,field-recognizer$a (,field-creator$a))))))

              ,@(defstruct$c/make-defuns tmp property)

              (local
                (deflabel end-of-prologue))

              (local
                (include-book "projects/atomic-stobjs/lemmas/struct/c" :dir :system))

              (local
                (include-book "std/lists/nth" :dir :system))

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
                  (e/d (type-spec::theory)
                       ())))

              ,@(defstruct$c/make-theorems tmp property))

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


;;;; `DEFSTRUCT$C'
(defmacro defstruct$c
    (&whole form
       name
     &body body)
  (declare (xargs :guard t)
           (ignore name))
  (b* (((mv kvl &)
        (defstruct$c/split-body body))
       (debug (let ((debug (assoc-keyword :debug kvl)))
                (and debug
                     (second debug)))))
    (defstruct$c-fn form debug)))
