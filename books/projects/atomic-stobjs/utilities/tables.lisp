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

; We use property accessors in logic mode `LOOP$'s.
(include-book "projects/apply/top" :dir :system)
(include-book "projects/type-spec/top" :dir :system)

(include-book "pkg-witness")


;;;; `STOBJ$C' Table
; ACL2 system stobj-related properties are insufficient.
(defrec stobj$c-property
; Generic property for the `STOBJ$C' table.
  (type
   name
   (recognizer . creator)
   . extra)
  t)

(defun stobj$c-property-p (x)
  (declare (xargs :guard t))
  (and (weak-stobj$c-property-p x)
       (member (access stobj$c-property x :type)
               '(vector$c-property
                 table$c-property
                 struct$c-property)
               :test 'eq)
       (legal-variablep (access stobj$c-property x :name))
       (legal-variablep (access stobj$c-property x :recognizer))
       (legal-variablep (access stobj$c-property x :creator))))

(defrec vector$c-property
  (name
   (recognizer . creator)
   (length
    resizer
    accessor
    updater)
   (contents . contents-recognizer)
   (element-type initial-element . default-length)
   (resizable . memoizable)
   theory . pkg-witness)
  nil)

(defun vector$c-property-p (x)
  (declare (xargs :guard t))
  (and (weak-vector$c-property-p x)
       (stobj$c-property-p x)
       (legal-variablep (access vector$c-property x :length))
       (legal-variablep (access vector$c-property x :resizer))
       (legal-variablep (access vector$c-property x :accessor))
       (legal-variablep (access vector$c-property x :updater))
       (legal-variablep (access vector$c-property x :contents))
       (legal-variablep (access vector$c-property x :contents-recognizer))
       (or (legal-variablep (access vector$c-property x :element-type))
           (acl2-type-spec-p (access vector$c-property x :element-type)))
       (or (legal-constantp (access vector$c-property x :initial-element))
           (null (access vector$c-property x :initial-element)))
       (legal-constantp (access vector$c-property x :default-length))
       (booleanp (access vector$c-property x :resizable))
       (booleanp (access vector$c-property x :memoizable))
       (legal-variablep (access vector$c-property x :theory))
       (pkg-witness-p (access vector$c-property x :pkg-witness))))

(defrec table$c-property
  (name
   (recognizer . creator)
   (accessor
    updater
    boundp
    getp
    remover
    count
    keys
    clear
    init)
   (contents . contents-recognizer)
   (element-type . default-value)
   (test . memoizable)
   theory . pkg-witness)
  nil)

(defun table$c-property-p (x)
  (declare (xargs :guard t))
  (and (weak-table$c-property-p x)
       (stobj$c-property-p x)
       (legal-variablep (access table$c-property x :accessor))
       (legal-variablep (access table$c-property x :updater))
       (legal-variablep (access table$c-property x :boundp))
       (legal-variablep (access table$c-property x :getp))
       (legal-variablep (access table$c-property x :remover))
       (legal-variablep (access table$c-property x :count))
       (legal-variablep (access table$c-property x :keys))
       (legal-variablep (access table$c-property x :clear))
       (legal-variablep (access table$c-property x :init))
       (legal-variablep (access table$c-property x :contents))
       (legal-variablep (access table$c-property x :contents-recognizer))
       (or (legal-variablep (access table$c-property x :element-type))
           (acl2-type-spec-p (access table$c-property x :element-type)))
       (or (legal-constantp (access table$c-property x :default-value))
           (null (access table$c-property x :default-value)))
       (member (access table$c-property x :test)
               '#.*table-tests*
               :test 'eq)
       (booleanp (access table$c-property x :memoizable))
       (legal-variablep (access table$c-property x :theory))
       (pkg-witness-p (access table$c-property x :pkg-witness))))

(defrec struct$c-property
  (name
   (recognizer . creator)
   (recognizers
    accessors
    updaters
    view)
   (fields element-types . initial-values)
   memoizable
   theory . pkg-witness)
  nil)

(defun valid-element-types-p (element-types)
  (declare (xargs :guard t))
  (if (consp element-types)
      (and (or (legal-variablep (car element-types))
               (acl2-type-spec-p (car element-types)))
           (valid-element-types-p (cdr element-types)))
      (null element-types)))

#!ACL2
(defun legal-variable-listp (lst)
  (declare (xargs :guard t))
  (if (consp lst)
      (and (legal-variablep (car lst))
           (legal-variable-listp (cdr lst)))
      (null lst)))

#!ACL2
(defun legal-constant-listp (lst)
  (declare (xargs :guard t))
  (if (consp lst)
      (and (legal-constantp (car lst))
           (legal-constant-listp (cdr lst)))
      (null lst)))

(defun struct$c-property-p (x)
  (declare (xargs :guard t))
  (and (weak-struct$c-property-p x)
       (stobj$c-property-p x)
       (legal-variable-listp (access struct$c-property x :recognizers))
       (legal-variable-listp (access struct$c-property x :accessors))
       (legal-variable-listp (access struct$c-property x :updaters))
       (legal-variablep (access struct$c-property x :view))
       (legal-variable-listp (access struct$c-property x :fields))
       (valid-element-types-p (access struct$c-property x :element-types))
       (and (true-listp (access struct$c-property x :initial-values))
            (legal-constant-listp (remove 'nil
                                          (access struct$c-property x :initial-values)
                                          :test 'eq)))
       (booleanp (access struct$c-property x :memoizable))
       (legal-variablep (access struct$c-property x :theory))
       (pkg-witness-p (access struct$c-property x :pkg-witness))
       (let ((n (len (access struct$c-property x :fields))))
         (and (int= n (len (access struct$c-property x :recognizers)))
              (int= n (len (access struct$c-property x :accessors)))
              (int= n (len (access struct$c-property x :updaters)))
              (int= n (len (access struct$c-property x :element-types)))
              (int= n (len (access struct$c-property x :initial-values)))))))

(local
  (defthm stobj$c-property-generalizes
    (implies (or (weak-vector$c-property-p property)
                 (weak-table$c-property-p property)
                 (weak-struct$c-property-p property))
             (weak-stobj$c-property-p property))))

(table stobj$c nil nil :guard (and (legal-variablep acl2::key)
                                   (or (vector$c-property-p acl2::val)
                                       (table$c-property-p acl2::val)
                                       (struct$c-property-p acl2::val))))

(table stobj$c nil nil :clear)

(defun stobj$c-property (name wrld)
  (declare (xargs :mode :program
                  :guard (and (legal-variablep name)
                              (plist-worldp wrld))))
  (cdr (assoc name (table-alist 'stobj$c wrld))))

(defbadge stobj$c-property)


;;;; `STOBJ$A' Table
(defrec stobj$a-property
  (type
   name
   ((recognizer . creator)
    (fixer . equiv))
   (copy exportp export . import)
   . extra)
  t)

(defun stobj$a-property-p (x)
  (declare (xargs :guard t))
  (and (weak-stobj$a-property-p x)
       (member (access stobj$a-property x :type)
               '(vector$a-property
                 table$a-property
                 struct$a-property)
               :test 'eq)
       (legal-variablep (access stobj$a-property x :name))
       (legal-variablep (access stobj$a-property x :recognizer))
       (legal-variablep (access stobj$a-property x :creator))
       (legal-variablep (access stobj$a-property x :fixer))
       (legal-variablep (access stobj$a-property x :equiv))
       (legal-variablep (access stobj$a-property x :copy))
       (legal-variablep (access stobj$a-property x :exportp))
       (legal-variablep (access stobj$a-property x :export))
       (legal-variablep (access stobj$a-property x :import))))

(defrec vector$a-property
  (name
   ((recognizer . creator)
    (fixer . equiv))
   (copy exportp export . import)
   ((element-type
     initial-element
     element-recognizer
     element-creator
     element-fixer
     element-equiv)
    (default-length . resizable)
    (length
     resizer
     accessor
     updater))
   theory . pkg-witness)
  nil)

(defun vector$a-property-p (x)
  (declare (xargs :guard t))
  (and (weak-vector$a-property-p x)
       (stobj$a-property-p x)
       (or (null (access vector$a-property x :element-type))
           (legal-variablep (access vector$a-property x :element-type)))
       (or (null (access vector$a-property x :element-recognizer))
           (legal-variablep (access vector$a-property x :element-recognizer)))
       (or (null (access vector$a-property x :element-creator))
           (legal-variablep (access vector$a-property x :element-creator)))
       (or (null (access vector$a-property x :element-fixer))
           (legal-variablep (access vector$a-property x :element-fixer)))
       (or (null (access vector$a-property x :element-equiv))
           (legal-variablep (access vector$a-property x :element-equiv)))
       (booleanp (access vector$a-property x :resizable))
       (legal-constantp (access vector$a-property x :default-length))
       (legal-variablep (access vector$a-property x :length))
       (legal-variablep (access vector$a-property x :resizer))
       (legal-variablep (access vector$a-property x :accessor))
       (legal-variablep (access vector$a-property x :updater))
       (legal-variablep (access vector$a-property x :theory))
       (pkg-witness-p (access vector$a-property x :pkg-witness))))

(defrec table$a-property
  (name
   ((recognizer . creator)
    (fixer . equiv))
   (copy exportp export . import)
   ((key-recognizer
     key-fixer
     key-equiv)
    (keys-recognizer
     keys-fixer
     keys-equiv)
    (val-type
     default-val
     val-recognizer
     val-creator
     val-fixer
     val-equiv)
    (accessor
     updater
     boundp
     getp
     remover
     count
     keys
     clear
     init))
   theory . pkg-witness)
  nil)

(defun table$a-property-p (x)
  (declare (xargs :guard t))
  (and (weak-table$a-property-p x)
       (stobj$a-property-p x)
       (or (null (access table$a-property x :key-recognizer))
           (legal-variablep (access table$a-property x :key-recognizer)))
       (or (null (access table$a-property x :key-fixer))
           (legal-variablep (access table$a-property x :key-fixer)))
       (or (null (access table$a-property x :key-equiv))
           (legal-variablep (access table$a-property x :key-equiv)))
       (legal-variablep (access table$a-property x :keys-recognizer))
       (legal-variablep (access table$a-property x :keys-fixer))
       (legal-variablep (access table$a-property x :keys-equiv))
       (or (null (access table$a-property x :val-type))
           (legal-variablep (access table$a-property x :val-type)))
       (or (null (access table$a-property x :val-recognizer))
           (legal-variablep (access table$a-property x :val-recognizer)))
       (or (null (access table$a-property x :val-creator))
           (legal-variablep (access table$a-property x :val-creator)))
       (or (null (access table$a-property x :val-fixer))
           (legal-variablep (access table$a-property x :val-fixer)))
       (or (null (access table$a-property x :val-equiv))
           (legal-variablep (access table$a-property x :val-equiv)))
       (legal-variablep (access table$a-property x :accessor))
       (legal-variablep (access table$a-property x :updater))
       (legal-variablep (access table$a-property x :boundp))
       (legal-variablep (access table$a-property x :getp))
       (legal-variablep (access table$a-property x :remover))
       (legal-variablep (access table$a-property x :count))
       (legal-variablep (access table$a-property x :keys))
       (legal-variablep (access table$a-property x :clear))
       (legal-variablep (access table$a-property x :init))
       (legal-variablep (access table$a-property x :theory))
       (pkg-witness-p (access table$a-property x :pkg-witness))))

(defrec struct$a-property
  (name
   ((recognizer . creator)
    (fixer . equiv))
   (copy exportp export . import)
   (field-types
    initial-values
    recognizers
    creators
    fixers
    equivs
    accessors
    updaters
    view)
   theory . pkg-witness)
  nil)

(defun struct$a-property-p (x)
  (declare (xargs :guard t))
  (and (weak-struct$a-property-p x)
       (stobj$a-property-p x)
       (symbol-listp (access struct$a-property x :field-types))
       (symbol-listp (access struct$a-property x :recognizers))
       (symbol-listp (access struct$a-property x :fixers))
       (symbol-listp (access struct$a-property x :equivs))
       (legal-variable-listp (access struct$a-property x :accessors))
       (legal-variable-listp (access struct$a-property x :updaters))
       (legal-variablep (access struct$a-property x :view))
       (let ((n (len (access struct$a-property x :field-types))))
         (and (int= n (len (access struct$a-property x :recognizers)))
              (int= n (len (access struct$a-property x :initial-values)))
              (int= n (len (access struct$a-property x :fixers)))
              (int= n (len (access struct$a-property x :equivs)))
              (int= n (len (access struct$a-property x :accessors)))
              (int= n (len (access struct$a-property x :updaters)))))))

(local
  (defthm stobj$a-property-generalizes
    (implies (or (weak-vector$a-property-p property)
                 (weak-table$a-property-p property)
                 (weak-struct$a-property-p property))
             (weak-stobj$a-property-p property))))

(table stobj$a nil nil :guard (and (legal-variablep acl2::key)
                                   (or (vector$a-property-p acl2::val)
                                       (table$a-property-p acl2::val)
                                       (struct$a-property-p acl2::val))))

(table stobj$a nil nil :clear)

(defun stobj$a-property (name wrld)
  (declare (xargs :mode :program
                  :guard (and (legal-variablep name)
                              (plist-worldp wrld))))
  (cdr (assoc name (table-alist 'stobj$a wrld))))

(defbadge stobj$a-property)


;;;; `STOBJ$ABS' Table
(defrec stobj$abs-property
  (type
   name
   ((recognizer . creator)
    (clear fixer . equiv))
   (name$c name$a . corr)
   (copy export . import)
   . extra)
  t)

(defun stobj$abs-property-p (x)
  (declare (xargs :guard t))
  (and (weak-stobj$abs-property-p x)
       (member (access stobj$abs-property x :type)
               '(vector$abs-property
                 table$abs-property
                 struct$abs-property)
               :test 'eq)
       (legal-variablep (access stobj$abs-property x :name))
       (legal-variablep (access stobj$abs-property x :recognizer))
       (legal-variablep (access stobj$abs-property x :creator))
       (legal-variablep (access stobj$abs-property x :clear))
       (legal-variablep (access stobj$abs-property x :fixer))
       (legal-variablep (access stobj$abs-property x :equiv))
       (legal-variablep (access stobj$abs-property x :name$c))
       (legal-variablep (access stobj$abs-property x :name$a))
       (legal-variablep (access stobj$abs-property x :corr))
       (legal-variablep (access stobj$abs-property x :copy))
       (legal-variablep (access stobj$abs-property x :export))
       (legal-variablep (access stobj$abs-property x :import))))

(defrec vector$abs-property
  (name
   ((recognizer . creator)
    (clear fixer . equiv))
   (name$c name$a . corr)
   (copy export . import)
   (length
    resizer
    accessor
    updater)
   theory . pkg-witness)
  nil)

(defun vector$abs-property-p (x)
  (declare (xargs :guard t))
  (and (weak-vector$abs-property-p x)
       (stobj$abs-property-p x)
       (legal-variablep (access vector$abs-property x :length))
       (legal-variablep (access vector$abs-property x :resizer))
       (legal-variablep (access vector$abs-property x :accessor))
       (legal-variablep (access vector$abs-property x :updater))
       (legal-variablep (access vector$abs-property x :theory))
       (pkg-witness-p (access vector$abs-property x :pkg-witness))))

(defrec table$abs-property
  (name
   ((recognizer . creator)
    (clear fixer . equiv))
   (name$c name$a . corr)
   (copy export . import)
   (accessor
    updater
    boundp
    getp
    remover
    count
    keys
    init)
   theory . pkg-witness)
  nil)

(defun table$abs-property-p (x)
  (declare (xargs :guard t))
  (and (weak-table$abs-property-p x)
       (stobj$abs-property-p x)
       (legal-variablep (access table$abs-property x :accessor))
       (legal-variablep (access table$abs-property x :updater))
       (legal-variablep (access table$abs-property x :boundp))
       (legal-variablep (access table$abs-property x :getp))
       (legal-variablep (access table$abs-property x :remover))
       (legal-variablep (access table$abs-property x :count))
       (legal-variablep (access table$abs-property x :keys))
       (legal-variablep (access table$abs-property x :init))
       (legal-variablep (access table$abs-property x :theory))
       (pkg-witness-p (access table$abs-property x :pkg-witness))))

(defrec struct$abs-property
  (name
   ((recognizer . creator)
    (clear fixer . equiv))
   (name$c name$a . corr)
   (copy export . import)
   (accessors
    updaters
    view)
   theory . pkg-witness)
  nil)

(defun struct$abs-property-p (x)
  (declare (xargs :guard t))
  (and (weak-struct$abs-property-p x)
       (stobj$abs-property-p x)
       (legal-variable-listp (access struct$abs-property x :accessors))
       (legal-variable-listp (access struct$abs-property x :updaters))
       (legal-variablep (access struct$abs-property x :view))
       (legal-variablep (access struct$abs-property x :theory))
       (pkg-witness-p (access struct$abs-property x :pkg-witness))))

(local
  (defthm stobj$abs-property-generalizes
    (implies (or (weak-vector$abs-property-p property)
                 (weak-table$abs-property-p property)
                 (weak-struct$abs-property-p property))
             (weak-stobj$abs-property-p property))))

(table stobj$abs nil nil :guard (and (legal-variablep acl2::key)
                                     (or (vector$abs-property-p acl2::val)
                                         (table$abs-property-p acl2::val)
                                         (struct$abs-property-p acl2::val))))

(table stobj$abs nil nil :clear)

(defun stobj$abs-property (name wrld)
  (declare (xargs :mode :program
                  :guard (and (legal-variablep name)
                              (plist-worldp wrld))))
  (cdr (assoc name (table-alist 'stobj$abs wrld))))

(defbadge stobj$abs-property)
