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
(include-book "../lemmas/vector/a-fixed-length")
(include-book "../lemmas/vector/a-resizable")
|#

(include-book "std/util/bstar" :dir :system)

(include-book "../utilities/top")
(include-book "../lemmas/vector/nat-defuns")


;;;; `DEFVECTOR$A/PARSE-FORM'
(defun defvector$a/parse-form (form state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (true-listp form)))
  (b* (((list* & name dimensions kvl) form)
       ((unless (legal-variablep name))
        (mv-er 2 hard 'defvector$a
               "Invalid stobj name: ~x0." name))
       ((unless (keyword-value-listp kvl))
        (mv-er 2 hard 'defvector$a
               "Invalid form: ~x0." form))

       (pkg-witness (let ((suppliedp (assoc-keyword :pkg-witness kvl)))
                      (pkg-witness-fix (if suppliedp
                                           (second suppliedp)
                                           (current-package state)))))

       ((unless (if (atom dimensions)
                    (or (natp dimensions)
                        (and (legal-constantp dimensions)
                             (let ((qval (getpropc dimensions 'acl2::const)))
                               (and (quotep qval)
                                    (natp (unquote qval))))))
                    (and (null (cdr dimensions))
                         (let ((dimensions (car dimensions)))
                           (or (natp dimensions)
                               (and (legal-constantp dimensions)
                                    (let ((qval (getpropc dimensions 'acl2::const)))
                                      (and (quotep qval)
                                           (natp (unquote qval))))))))))
        (mv-er 2 hard 'defvector$a
               "Invalid stobj array dimensions: ~x0." dimensions))
       ((mv default-length default-length-val)
        (cond
          ((natp dimensions)
           (mv (symbolicate$ pkg-witness "*" name "-DEFAULT-LENGTH*")
               (kwote dimensions)))
          ((symbolp dimensions)
           (mv dimensions
               (getpropc dimensions 'acl2::const)))
          ((natp (car dimensions))
           (mv (symbolicate$ pkg-witness "*" name "-DEFAULT-LENGTH*")
               (kwote (car dimensions))))
          ((symbolp (car dimensions))
           (mv (car dimensions)
               (getpropc (car dimensions) 'acl2::const)))
          (t
           (mv-er 2 hard 'defvector$a
                  "GUARD VIOLATION: ~x0" :dimensions))))

       (recognizer (let ((recognizer (assoc-keyword :recognizer kvl)))
                     (if recognizer
                         (second recognizer)
                         (symbolicate$ pkg-witness name (make-predicate-suffix name)))))
       ((unless (legal-variablep recognizer))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." recognizer))
       (creator (let ((creator (assoc-keyword :creator kvl)))
                  (if creator
                      (second creator)
                      (symbolicate$ pkg-witness "CREATE-" name))))
       ((unless (legal-variablep creator))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." creator))
       (fixer (let ((fixer (assoc-keyword :fixer kvl)))
                (if fixer
                    (second fixer)
                    (symbolicate$ pkg-witness name "-FIX"))))
       ((unless (legal-variablep fixer))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." fixer))
       (equiv (let ((equiv (assoc-keyword :equiv kvl)))
                (if equiv
                    (second equiv)
                    (symbolicate$ pkg-witness name "-EQV"))))
       ((unless (legal-variablep equiv))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." equiv))
       (length (let ((length (assoc-keyword :length kvl)))
                 (if length
                     (second length)
                     (symbolicate$ pkg-witness name "-LEN"))))
       ((unless (legal-variablep length))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." length))
       (resizer (let ((resizer (assoc-keyword :resizer kvl)))
                  (if resizer
                      (second resizer)
                      (symbolicate$ pkg-witness name "-RSZ"))))
       ((unless (legal-variablep resizer))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." resizer))
       (accessor (let ((accessor (assoc-keyword :accessor kvl)))
                   (if accessor
                       (second accessor)
                       (symbolicate$ pkg-witness name "-REF"))))
       ((unless (legal-variablep accessor))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." accessor))
       (updater (let ((updater (assoc-keyword :updater kvl)))
                  (if updater
                      (second updater)
                      (symbolicate$ pkg-witness name "-SET"))))
       ((unless (legal-variablep updater))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." updater))
       (copy (let ((copy (assoc-keyword :copy kvl)))
               (if copy
                   (second copy)
                   (symbolicate$ pkg-witness name "-COPY"))))
       ((unless (legal-variablep copy))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." copy))
       (export (let ((export (assoc-keyword :export kvl)))
                 (if export
                     (second export)
                     (symbolicate$ pkg-witness name "-EXPORT"))))
       ((unless (legal-variablep export))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." export))
       (exportp (let ((exportp (assoc-keyword :exportp kvl)))
                  (if exportp
                      (second exportp)
                      (symbolicate$ pkg-witness export (make-predicate-suffix export)))))
       ((unless (legal-variablep exportp))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." exportp))
       (import (let ((import (assoc-keyword :import kvl)))
                 (if import
                     (second import)
                     (symbolicate$ pkg-witness name "-IMPORT"))))
       ((unless (legal-variablep import))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." import))

       (debug (let ((debug (assoc-keyword :debug kvl)))
                (and debug
                     (second debug))))
       ((unless (booleanp debug))
        (mv-er 2 hard 'defvector$a
               "If provided, ~x0 must be boolean." :debug))
       (resizable (let ((resizable (assoc-keyword :resizable kvl)))
                    (if resizable
                        (second resizable)
                        t)))
       ((unless (booleanp resizable))
        (mv-er 2 hard 'defvector$a
               "If provided, ~x0 must be boolean." :resizable))

       (element-type (let ((element-type (assoc-keyword :element-type kvl)))
; `ELEMENT-TYPE' must be a stobj name or `NIL'.  We want to extend to FTY types
; eventually.
                       (and element-type
                            (second element-type))))
       (element-stobj-property (and element-type
                                    (getpropc element-type 'acl2::stobj)))
       ((unless (or (null element-type)
                    element-stobj-property))
        (mv-er 2 hard 'defvector$a
               "~x0 must be a stobj name or NIL: ~x1."
               :element-type element-type))
       (initial-element (let ((initial-element (assoc-keyword :initial-element kvl)))
                          (and initial-element
                               (second initial-element))))
       ((unless (cond
                  (element-stobj-property
                   (null initial-element))
                  ((legal-constantp initial-element)
                   (getpropc initial-element 'acl2::const))
                  (t
                   t)))
        (mv-er 2 hard 'defvector$a
               "Bad ~x0: ~x1.  If ~x0 is provided, ~x2 must be a NIL and ~
               ~x0 must satisfy it.  Here, ~x2 is ~x3."
               :initial-element initial-element
               :element-type element-type))
       ((mv initial-element initial-element-val)
        (cond
          (element-stobj-property
           (mv nil nil))
          ((legal-constantp initial-element)
           (mv initial-element
               (getpropc initial-element 'acl2::const)))
          (t
           (mv (symbolicate$ pkg-witness "*" name "-INITIAL-ELEMENT*")
               (kwote initial-element)))))
       (element-absstobj-info (and element-stobj-property
                                   (getpropc element-type 'acl2::absstobj-info)))
       (element-stobj$a-property (and element-stobj-property
                                      (stobj$a-property element-type (w state))))

       ;; We may want to cause an error if ELEMENT-TYPE is given and at least
       ;; one of ELEMENT-RECOGNIZER, ELEMENT-FIXER, or ELEMENT-EQUIV is given.
       (element-recognizer (let ((element-recognizer (assoc-keyword :element-recognizer kvl)))
                             (cond
                               (element-stobj$a-property
                                (access stobj$a-property
                                        element-stobj$a-property
                                        :recognizer))
                               (element-recognizer
                                (second element-recognizer))
                               (t
                                'nil))))
       ((unless (or (null element-recognizer)
                    (legal-variablep element-recognizer)))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." element-recognizer))
       (element-creator (and element-stobj$a-property
                             (access stobj$a-property
                                     element-stobj$a-property
                                     :creator)))
       ((unless (or (null element-creator)
                    (legal-variablep element-creator)))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." element-creator))
       (element-fixer (let ((element-fixer (assoc-keyword :element-fixer kvl)))
                        (cond
                          (element-stobj$a-property
                           (access stobj$a-property
                                   element-stobj$a-property
                                   :fixer))
                          (element-fixer
                           (second element-fixer))
                          (t
                           'nil))))
       ((unless (or (null element-fixer)
                    (legal-variablep element-fixer)))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." element-fixer))
       (element-equiv (let ((element-equiv (assoc-keyword :element-equiv kvl)))
                        (cond
                          (element-stobj$a-property
                           (access stobj$a-property
                                   element-stobj$a-property
                                   :equiv))
                          (element-equiv
                           (second element-equiv))
                          (t
                           'nil))))
       ((unless (or (null element-equiv)
                    (legal-variablep element-equiv)))
        (mv-er 2 hard 'defvector$a
               "~x0 is not a legal variable name." element-equiv))
       (element-copy (and element-stobj$a-property
                          (access stobj$a-property element-stobj$a-property :copy)))
       (element-export-p (and element-stobj$a-property
                              (access stobj$a-property element-stobj$a-property :exportp)))
       (element-export (and element-stobj$a-property
                            (access stobj$a-property element-stobj$a-property :export)))
       (element-import (and element-stobj$a-property
                            (access stobj$a-property element-stobj$a-property :import))))

    (mv (list (cons :default-length-val default-length-val)
              (cons :initial-element-val initial-element-val)
              (cons :element-stobj-property element-stobj-property)
              (cons :element-absstobj-info element-absstobj-info)
              (cons :element-stobj$a-property element-stobj$a-property)
              (cons :element-copy element-copy)
              (cons :element-export-p element-export-p)
              (cons :element-export element-export)
              (cons :element-import element-import)
              (cons :debug debug))
        (make vector$a-property
              :name name
              :recognizer recognizer
              :creator creator
              :fixer fixer
              :equiv equiv
              :length length
              :resizer resizer
              :accessor accessor
              :updater updater
              :copy copy
              :exportp exportp
              :export export
              :import import

              :element-type element-type
              :initial-element initial-element
              :element-recognizer element-recognizer
              :element-creator element-creator
              :element-fixer element-fixer
              :element-equiv element-equiv

              :default-length default-length
              :resizable resizable

              :theory (symbolicate$ pkg-witness name "-THEORY")
              :pkg-witness pkg-witness))))


;;;; `DEFVECTOR$A/ELEMENT-CONSTRAINTS'
(defun defvector$a/element-constraints (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (vector$a-property-p property))))
  (b* ((initial-element (access vector$a-property property :initial-element))
       (element-recognizer (access vector$a-property property :element-recognizer))
       (element-creator (access vector$a-property property :element-creator))
       (element-fixer (access vector$a-property property :element-fixer))
       (element-equiv (access vector$a-property property :element-equiv))
       (element-copy (cdr (assoc :element-copy tmp)))
       (element-export-p (cdr (assoc :element-export-p tmp)))
       (element-export (cdr (assoc :element-export tmp)))
       (element-import (cdr (assoc :element-import tmp))))
    (append
     (and element-recognizer
          element-fixer
          element-equiv
          `((local
              (defthm element-recognizer-of-initial-element
                (,element-recognizer ,(if element-creator
                                          `(,element-creator)
                                          initial-element))
                :rule-classes
                ,(and element-creator
                      `((:forward-chaining :trigger-terms ((,element-creator)))))))

            (local
              (defthm element-recognizer-of-element-fixer
                (,element-recognizer (,element-fixer element))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,element-fixer element))))))

            (local
              (defthm element-fixer-when-element-recognizer
                (implies (,element-recognizer element)
                         (equal (,element-fixer element)
                                element))))

            (local
              (defthm element-equiv-rw
                (equal (,element-equiv element1 element2)
                       (equal (,element-fixer element1)
                              (,element-fixer element2)))))

            (local
              (defequiv ,element-equiv))))

     (and element-copy
          element-fixer
          `((local
              (defthm element-copy-rw
                (equal (,element-copy element1 element2)
                       (,element-fixer element2))))))

     (and element-recognizer
          element-fixer
          element-equiv
          element-export-p
          element-export
          element-import
          `((local
              (defthm element-export-p-of-element-export
                (,element-export-p (,element-export element))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,element-export element))))))

            (local
              (defcong ,element-equiv equal (,element-export element) 1))

            (local
              (defthm element-recognizer-of-element-import
                (,element-recognizer (,element-import export element))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,element-import export element))))))

            (local
              (defcong ,element-equiv equal (,element-import export element) 2))

            (local
              (defthm element-import-ignores-2
                (equal (,element-import export element)
                       (,element-import export :ignore))
                :rule-classes
                ((:rewrite :corollary (implies (syntaxp (not (equal element '':ignore)))
                                               (equal (,element-import export element)
                                                      (,element-import export :ignore)))))))

            (local
              (defthm element-export-of-element-import
                (implies (,element-export-p export)
                         (equal (,element-export (,element-import export element))
                                export))))

            (local
              (defthm element-import-of-element-export
                (equal (,element-import (,element-export element1) element2)
                       (,element-fixer element1)))))))))



;;;; `DEFVECTOR$A/MAKE-DEFUNS'
(defun defvector$a/make-defuns (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (vector$a-property-p property))))
  (b* ((pkg-witness (access vector$a-property property :pkg-witness))
       (name (access vector$a-property property :name))
       (name1 (symbolicate$ pkg-witness name 1))
       (name2 (symbolicate$ pkg-witness name 2))
       (recognizer (access vector$a-property property :recognizer))
       (recognizer-rec (symbolicate$ pkg-witness recognizer "-REC"))
       (creator (access vector$a-property property :creator))
       (creator-rec (symbolicate$ pkg-witness creator "-REC"))
       (fixer (access vector$a-property property :fixer))
       (equiv (access vector$a-property property :equiv))
       (equiv-rec (symbolicate$ pkg-witness equiv "-REC"))
       (length (access vector$a-property property :length))
       (resizer (access vector$a-property property :resizer))
       (resizer-rec (symbolicate$ pkg-witness resizer "-REC"))
       (accessor (access vector$a-property property :accessor))
       (accessor-rec (symbolicate$ pkg-witness accessor "-REC"))
       (updater (access vector$a-property property :updater))
       (updater-rec (symbolicate$ pkg-witness updater "-REC"))
       (same-elements (symbolicate$ pkg-witness name "-SAME-ELEMENTS"))
       (vector-index (symbolicate$ pkg-witness name "-INDEX"))
       (copy (access vector$a-property property :copy))
       (copy-rec (symbolicate$ pkg-witness copy "-REC"))
       (exportp (access vector$a-property property :exportp))
       (exportp-rec (symbolicate$ pkg-witness exportp "-REC"))
       (export (access vector$a-property property :export))
       (export-acc (symbolicate$ pkg-witness export "-ACC"))
       (import (access vector$a-property property :import))
       (import-rec (symbolicate$ pkg-witness import "-REC"))

       (resizable (access vector$a-property property :resizable))
       (default-length (access vector$a-property property :default-length))
       (initial-element (access vector$a-property property :initial-element))
       (element-recognizer (access vector$a-property property :element-recognizer))
       (element-creator (access vector$a-property property :element-creator))
       (element-fixer (access vector$a-property property :element-fixer))
       (element-copy (cdr (assoc :element-copy tmp)))
       (element-export-p (cdr (assoc :element-export-p tmp)))
       (element-export (cdr (assoc :element-export tmp)))
       (element-import (cdr (assoc :element-import tmp)))

       (l (symbolicate$ pkg-witness "L"))
       (i (symbolicate$ pkg-witness "I"))
       (e (symbolicate$ pkg-witness "E"))
       (e1 (symbolicate$ pkg-witness e 1))
       (e2 (symbolicate$ pkg-witness e 2))
       (x (symbolicate$ pkg-witness "X"))
       (b (symbolicate$ pkg-witness "B"))
       (acc (symbolicate$ pkg-witness "ACC")))

    `((defun ,recognizer-rec (,name)
        (declare (xargs :guard t
                        :verify-guards nil
                        :type-prescription :none))
        (if (consp ,name)
            ,(if element-recognizer
                 `(and (,element-recognizer (car ,name))
                       (,recognizer-rec (cdr ,name)))
                 `(,recognizer-rec (cdr ,name)))
            (equal ,name ',name)))

      (defun ,recognizer (,name)
        (declare (xargs :guard t
                        :verify-guards nil
                        :type-prescription :none))
        ,(if resizable
             `(,recognizer-rec ,name)
             `(and (equal (len ,name) ,default-length)
                   (,recognizer-rec ,name))))

      (defun ,creator-rec (,l)
        (declare (xargs :guard (natp ,l)
                        :verify-guards nil
                        :type-prescription :none))
        (if (zp ,l)
            ',name
            (cons ,(if element-creator
                       `(,element-creator)
                       initial-element)
                  (,creator-rec (1- ,l)))))

      (defun ,creator ()
        (declare (xargs :guard t
                        :verify-guards nil
                        :type-prescription :none))
        (,creator-rec ,default-length))

      (defun ,fixer (,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none))
        (if (,recognizer ,name)
            ,name
            (,creator)))

      (defun ,length (,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none)
                 ,@(and (not resizable)
                        `((ignore ,name))))
        ,(if resizable
             `(let ((,name (,fixer ,name)))
                (len ,name))
             default-length))

      ,@(and resizable
             `((defun ,resizer-rec (,l ,name)
                 (declare (xargs :guard (natp ,l)
                                 :verify-guards nil
                                 :type-prescription :none))
                 (if (zp ,l)
                     ',name
                     (if (consp ,name)
                         (cons (car ,name)
                               (,resizer-rec (1- ,l) (cdr ,name)))
                         (cons ,(if element-creator
                                    `(,element-creator)
                                    initial-element)
                               (,resizer-rec (1- ,l) ,name)))))))

      (defun ,resizer (,l ,name)
        (declare (xargs :guard (and (natp ,l)
                                    (,recognizer ,name))
                        :verify-guards nil
                        :type-prescription :none)
                 ,@(and (not resizable)
                        `((ignore ,l))))
        ,(if resizable
             `(let ((,l (nfix ,l))
                    (,name (,fixer ,name)))
                (,fixer (,resizer-rec ,l ,name)))
             `(,fixer ,name)))

      (defun ,accessor-rec (,i ,name)
        (declare (xargs :guard (natp ,i)
                        :verify-guards nil
                        :type-prescription :none))
        (if (zp ,i)
            (if (consp ,name)
                (car ,name)
                ,(if element-creator
                     `(,element-creator)
                     initial-element))
            (,accessor-rec (1- ,i)
                           (if (consp ,name)
                               (cdr ,name)
                               ,name))))

      (defun ,accessor (,i ,name)
        (declare (xargs :guard (and (natp ,i)
                                    (,recognizer ,name)
                                    (< ,i ,(if resizable
                                               `(,length ,name)
                                               default-length)))
                        :verify-guards nil
                        :type-prescription :none))
        (let ((,i (nfix ,i))
              (,name (,fixer ,name)))
          ,(if element-fixer
               `(,element-fixer (,accessor-rec ,i ,name))
               `(,accessor-rec ,i ,name))))

      (defun ,updater-rec (,i ,e ,name)
        (declare (xargs :guard (natp ,i)
                        :verify-guards nil
                        :type-prescription :none))
        (if (consp ,name)
            (if (zp ,i)
                (cons ,e
                      (cdr ,name))
                (cons (car ,name)
                      (,updater-rec (1- ,i)
                                    ,e
                                    (cdr ,name))))
            ',name))

      (defun ,updater (,i ,e ,name)
        (declare (xargs :guard (and (natp ,i)
                                    ,@(and element-recognizer
                                           `((,element-recognizer ,e)))
                                    (,recognizer ,name)
                                    (< ,i ,(if resizable
                                               `(,length ,name)
                                               default-length)))
                        :verify-guards nil
                        :type-prescription :none))
        (let ((,i (nfix ,i))
              ,@(and element-fixer
                     `((,e (,element-fixer ,e))))
              (,name (,fixer ,name)))
          (,fixer (,updater-rec ,i ,e ,name))))

      (defun ,equiv-rec (,b ,name1 ,name2)
        (declare (xargs :guard (and (natp ,b)
                                    (,recognizer ,name1)
                                    (<= ,b ,(if resizable
                                                `(,length ,name1)
                                                default-length))
                                    (,recognizer ,name2)
                                    (<= ,b ,(if resizable
                                                `(,length ,name2)
                                                default-length)))
                        :verify-guards nil
                        :type-prescription :none))
        (if (zp ,b)
            t
            (let ((,i (1- ,b)))
              (and (equal (,accessor ,i ,name1)
                          (,accessor ,i ,name2))
                   (,equiv-rec ,i ,name1 ,name2)))))

      (defun ,equiv (,name1 ,name2)
        (declare (xargs :guard (and (,recognizer ,name1)
                                    (,recognizer ,name2))
                        :verify-guards nil
                        :type-prescription :none))
        ,(if resizable
             `(and (equal (,length ,name1) (,length ,name2))
                   (,equiv-rec (,length ,name1) ,name1 ,name2))
             `(,equiv-rec ,default-length ,name1 ,name2)))

      (defun-sk ,same-elements (,name1 ,name2)
        (declare (xargs :guard (and (,recognizer ,name1)
                                    (,recognizer ,name2))
                        :verify-guards nil
                        :type-prescription :none))
        (forall ,i
          (non-exec
            (equal (,accessor ,i ,name1)
                   (,accessor ,i ,name2))))
        :rewrite :direct
        :skolem-name ,vector-index)

      (defun ,copy-rec (,b ,name1 ,name2)
        (declare (xargs :guard (and (natp ,b)
                                    (,recognizer ,name1)
                                    (<= ,b ,(if resizable
                                                `(,length ,name1)
                                                default-length))
                                    (,recognizer ,name2)
                                    (<= ,b ,(if resizable
                                                `(,length ,name2)
                                                default-length)))
                        :verify-guards nil
                        :type-prescription :none))
        (if (zp ,b)
            (,fixer ,name1)
            (let* ((,i (1- ,b))
                   ,@(and element-copy
                          `((,e1 (,accessor ,i ,name1))))
                   (,e2 (,accessor ,i ,name2))
                   (,e1 ,(cond
                           (element-copy
                            `(,element-copy ,e1 ,e2))
                           (element-fixer
                            `(,element-fixer ,e2))
                           (t
                            e2)))
                   (,name1 (,updater ,i ,e1 ,name1))
                   (,name2 (,updater ,i ,e2 ,name2)))
              (,copy-rec ,i ,name1 ,name2))))

      (defun ,copy (,name1 ,name2)
        (declare (xargs :guard (and (,recognizer ,name1)
                                    (,recognizer ,name2))
                        :verify-guards nil
                        :type-prescription :none))
        (let* ((,l ,(if resizable
                        `(,length ,name2)
                        default-length))
               (,name1 ,(if resizable
                            `(,resizer ,l ,name1)
                            `(,fixer ,name1))))
          (,copy-rec ,l ,name1 ,name2)))

      (defun ,exportp-rec (,x)
        (declare (xargs :guard t
                        :verify-guards nil
                        :type-prescription :none))
        (if (atom ,x)
            (null ,x)
            ,(cond
               (element-export-p
                `(and (,element-export-p (car ,x))
                      (,exportp-rec (cdr ,x))))
               (element-recognizer
                `(and (,element-recognizer (car ,x))
                      (,exportp-rec (cdr ,x))))
               (t
                `(,exportp-rec (cdr ,x))))))

      (defun ,exportp (,x)
        (declare (xargs :guard t
                        :verify-guards nil
                        :type-prescription :none))
        (and (consp ,x)
             (equal (car ,x) ',name)
             ,@(and (not resizable)
                    `((equal (len (cdr ,x)) ,default-length)))
             (,exportp-rec (cdr ,x))))

      (defun ,export-acc (,b ,acc ,name)
        (declare (xargs :guard (and (natp ,b)
                                    (,exportp-rec ,acc)
                                    (,recognizer ,name)
                                    (<= ,b ,(if resizable
                                                `(,length ,name)
                                                default-length)))
                        :verify-guards nil
                        :type-prescription :none))
        (if (zp ,b)
            (true-list-fix ,acc)
            (let* ((,i (1- ,b))
                   (,e (,accessor ,i ,name))
                   (,x ,(cond
                          (element-export
                           `(,element-export ,e))
                          (element-fixer
                           `(,element-fixer ,e))
                          (t
                           e))))
              (,export-acc ,i
                           (cons ,x ,acc)
                           ,name))))

      (defun ,export (,name)
        (declare (xargs :guard (,recognizer ,name)
                        :verify-guards nil
                        :type-prescription :none))
        (cons ',name
              (,export-acc ,(if resizable
                                `(,length ,name)
                                default-length)
                           ()
                           ,name)))

      (defun ,import-rec (,l ,i ,name)
        (declare (xargs :guard (and (,exportp-rec ,l)
                                    (natp ,i)
                                    (,recognizer ,name)
                                    (<= (+ (len ,l) ,i) ,(if resizable
                                                             `(,length ,name)
                                                             default-length)))
                        :verify-guards nil
                        :type-prescription :none))
        (if (atom ,l)
            (,fixer ,name)
            (let* ((,i (nfix ,i))
                   ,@(and element-import
                          `((,e (,accessor ,i ,name))))
                   (,e ,(cond
                          (element-import
                           `(,element-import (car ,l) ,e))
                          (element-fixer
                           `(,element-fixer (car ,l)))
                          (t
                           `(car ,l))))
                   (,name (,updater ,i ,e ,name)))
              (,import-rec (cdr ,l) (1+ ,i) ,name))))

      (defun ,import (,x ,name)
        (declare (xargs :guard (and (,exportp ,x)
                                    (,recognizer ,name))
                        :verify-guards nil
                        :type-prescription :none))
        (if (,exportp ,x)
            (let* ((,l (cdr ,x))
                   (,name ,(if resizable
                               `(,resizer (len ,l) ,name)
                               `(,fixer ,name))))
              (,import-rec ,l 0 ,name))
            (,creator))))))


;;;; `DEFVECTOR$A/MAKE-FI-BINDINGS'
(defun defvector$a/make-fi-bindings (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (vector$a-property-p property))))
  (b* ((pkg-witness (access vector$a-property property :pkg-witness))
       (name (access vector$a-property property :name))
       (recognizer (access vector$a-property property :recognizer))
       (recognizer-rec (symbolicate$ pkg-witness recognizer "-REC"))
       (creator (access vector$a-property property :creator))
       (creator-rec (symbolicate$ pkg-witness creator "-REC"))
       (fixer (access vector$a-property property :fixer))
       (equiv (access vector$a-property property :equiv))
       (equiv-rec (symbolicate$ pkg-witness equiv "-REC"))
       (length (access vector$a-property property :length))
       (resizer (access vector$a-property property :resizer))
       (resizer-rec (symbolicate$ pkg-witness resizer "-REC"))
       (accessor (access vector$a-property property :accessor))
       (accessor-rec (symbolicate$ pkg-witness accessor "-REC"))
       (updater (access vector$a-property property :updater))
       (updater-rec (symbolicate$ pkg-witness updater "-REC"))
       (same-elements (symbolicate$ pkg-witness name "-SAME-ELEMENTS"))
       (vector-index (symbolicate$ pkg-witness name "-INDEX"))
       (copy (access vector$a-property property :copy))
       (copy-rec (symbolicate$ pkg-witness copy "-REC"))
       (exportp (access vector$a-property property :exportp))
       (exportp-rec (symbolicate$ pkg-witness exportp "-REC"))
       (export (access vector$a-property property :export))
       (export-acc (symbolicate$ pkg-witness export "-ACC"))
       (import (access vector$a-property property :import))
       (import-rec (symbolicate$ pkg-witness import "-REC"))

       (resizable (access vector$a-property property :resizable))
       (default-length (access vector$a-property property :default-length))
       (initial-element (access vector$a-property property :initial-element))
       (element-recognizer (access vector$a-property property :element-recognizer))
       (element-creator (access vector$a-property property :element-creator))
       (element-fixer (access vector$a-property property :element-fixer))
       (element-equiv (access vector$a-property property :element-equiv))
       (element-copy (cdr (assoc :element-copy tmp)))
       (element-export-p (cdr (assoc :element-export-p tmp)))
       (element-export (cdr (assoc :element-export tmp)))
       (element-import (cdr (assoc :element-import tmp))))

    `((lem/vector$a::name (lambda ()
                            ',name))
      (lem/vector$a::default-length (lambda ()
                                      ,default-length))
      (lem/vector$a::initial-element ,(or element-creator
                                          `(lambda ()
                                             ,initial-element)))
      (lem/vector$a::element-recognizer ,(or element-recognizer
                                             `(lambda (x)
                                                t)))
      (lem/vector$a::element-fixer ,(or element-fixer
                                        `(lambda (x)
                                           x)))
      (lem/vector$a::element-equiv ,(or element-equiv
                                        'equal))
      (lem/vector$a::element-copy ,(cond
                                     (element-copy)
                                     (element-fixer
                                      `(lambda (x y)
                                         (,element-fixer y)))
                                     (t
                                      `(lambda (x y)
                                         y))))
      (lem/vector$a::element-export-p ,(cond
                                         (element-export-p)
                                         (element-recognizer)
                                         (t
                                          `(lambda (x)
                                             t))))
      (lem/vector$a::element-export ,(cond
                                       (element-export)
                                       (element-fixer)
                                       (t
                                        `(lambda (x)
                                           x))))
      (lem/vector$a::element-import ,(cond
                                       (element-import)
                                       (element-fixer
                                        `(lambda (x y)
                                           (,element-fixer x)))
                                       (t
                                        `(lambda (x y)
                                           x))))

      (lem/vector$a::recognizer-rec ,recognizer-rec)
      (lem/vector$a::recognizer ,recognizer)
      (lem/vector$a::creator-rec ,creator-rec)
      (lem/vector$a::creator ,creator)
      (lem/vector$a::fixer ,fixer)
      (lem/vector$a::length ,length)
      ,@(and resizable
             `((lem/vector$a::resizer-rec ,resizer-rec)))
      (lem/vector$a::resizer ,resizer)
      (lem/vector$a::accessor-rec ,accessor-rec)
      (lem/vector$a::accessor ,accessor)
      (lem/vector$a::updater-rec ,updater-rec)
      (lem/vector$a::updater ,updater)
      (lem/vector$a::equiv-rec ,equiv-rec)
      (lem/vector$a::equiv ,equiv)
      (lem/vector$a::same-elements ,same-elements)
      (lem/vector$a::vector-index ,vector-index)
      (lem/vector$a::copy-rec ,copy-rec)
      (lem/vector$a::copy ,copy)
      (lem/vector$a::exportp-rec ,exportp-rec)
      (lem/vector$a::exportp ,exportp)
      (lem/vector$a::export-acc ,export-acc)
      (lem/vector$a::export ,export)
      (lem/vector$a::import-rec ,import-rec)
      (lem/vector$a::import ,import))))


;;;; `DEFVECTOR$A/MAKE-THEOREMS'
(defun defvector$a/make-theorems (tmp property)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (vector$a-property-p property))))
  (b* ((pkg-witness (access vector$a-property property :pkg-witness))
       (name (access vector$a-property property :name))
       (name1 (symbolicate$ pkg-witness name 1))
       (name2 (symbolicate$ pkg-witness name 2))
       (recognizer (access vector$a-property property :recognizer))
       (recognizer-rec (symbolicate$ pkg-witness recognizer "-REC"))
       (creator (access vector$a-property property :creator))
       (creator-rec (symbolicate$ pkg-witness creator "-REC"))
       (fixer (access vector$a-property property :fixer))
       (equiv (access vector$a-property property :equiv))
       (equiv-rec (symbolicate$ pkg-witness equiv "-REC"))
       (length (access vector$a-property property :length))
       (resizer (access vector$a-property property :resizer))
       (resizer-rec (symbolicate$ pkg-witness resizer "-REC"))
       (accessor (access vector$a-property property :accessor))
       (accessor-rec (symbolicate$ pkg-witness accessor "-REC"))
       (updater (access vector$a-property property :updater))
       (updater-rec (symbolicate$ pkg-witness updater "-REC"))
       (same-elements (symbolicate$ pkg-witness name "-SAME-ELEMENTS"))
       (vector-index (symbolicate$ pkg-witness name "-INDEX"))
       (copy (access vector$a-property property :copy))
       (copy-rec (symbolicate$ pkg-witness copy "-REC"))
       (exportp (access vector$a-property property :exportp))
       (exportp-rec (symbolicate$ pkg-witness exportp "-REC"))
       (export (access vector$a-property property :export))
       (export-acc (symbolicate$ pkg-witness export "-ACC"))
       (import (access vector$a-property property :import))
       (import-rec (symbolicate$ pkg-witness import "-REC"))

       (resizable (access vector$a-property property :resizable))
       (default-length (access vector$a-property property :default-length))
       (default-length-val (cdr (assoc :default-length-val tmp)))
       (initial-element (access vector$a-property property :initial-element))
       (element-recognizer (access vector$a-property property :element-recognizer))
       (element-creator (access vector$a-property property :element-creator))
       (element-fixer (access vector$a-property property :element-fixer))
       (element-equiv (access vector$a-property property :element-equiv))
       (element-copy (cdr (assoc :element-copy tmp)))
       (element-export-p (cdr (assoc :element-export-p tmp)))
       (element-export (cdr (assoc :element-export tmp)))
       (element-import (cdr (assoc :element-import tmp)))
       (fi-bindings (defvector$a/make-fi-bindings tmp property))

       ;; Theorem Names
       (booleanp-of-recognizer (symbolicate$ pkg-witness "BOOLEANP-OF-" recognizer))

       (recognizer-cr (symbolicate$ pkg-witness recognizer "-CR"))
       (recognizer-of-creator (symbolicate$ pkg-witness recognizer "-OF-" creator))
       (recognizer-of-fixer (symbolicate$ pkg-witness recognizer "-OF-" fixer))
       (natp-of-length (symbolicate$ pkg-witness "NATP-OF-" length))
       (recognizer-of-resizer (symbolicate$ pkg-witness recognizer "-OF-" resizer))
       (element-recognizer-of-accessor (symbolicate$ pkg-witness element-recognizer "-OF-" accessor))
       (recognizer-of-updater (symbolicate$ pkg-witness recognizer "-OF-" updater))
       (booleanp-of-equiv (symbolicate$ pkg-witness "BOOLEANP-OF-" equiv))
       (recognizer-of-copy (symbolicate$ pkg-witness recognizer "-OF-" copy))
       (exportp-rec-tp (symbolicate$ pkg-witness exportp "-REC-TP"))
       (exportp-rec-cr (symbolicate$ pkg-witness exportp "-REC-CR"))
       (element-export-p-of-nth-when-exportp-rec
        (symbolicate$ pkg-witness (or element-export-p element-recognizer)
                      "-OF-NTH-WHEN" exportp "-REC"))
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

       (length-of-creator (symbolicate$ pkg-witness length "-OF-" creator))
       (zp-of-length (symbolicate$ pkg-witness "ZP-OF-" length))
       (length-of-resizer (symbolicate$ pkg-witness length "-OF-" resizer))
       (length-of-updater (symbolicate$ pkg-witness length "-OF-" updater))
       (length-rw (symbolicate$ pkg-witness length "-RW"))

       (resizer-of-resizer (symbolicate$ pkg-witness resizer "-OF-" resizer))
       (resizer-rw (symbolicate$ pkg-witness resizer "-RW"))

       (accessor-oob (symbolicate$ pkg-witness accessor "-OOB"))
       (accessor-of-creator (symbolicate$ pkg-witness accessor "-OF-" creator))
       (accessor-of-resizer (symbolicate$ pkg-witness accessor "-OF-" resizer))
       (accessor-of-updater (symbolicate$ pkg-witness accessor "-OF-" updater))

       (updater-oob (symbolicate$ pkg-witness updater "-OOB"))
       (updater-of-accessor (symbolicate$ pkg-witness updater "-OF-" accessor))
       (updater-of-updater-same (symbolicate$ pkg-witness updater "-OF-" updater "-SAME"))
       (updater-of-updater-diff (symbolicate$ pkg-witness updater "-OF-" updater "-DIFF"))

       (extensionality (symbolicate$ pkg-witness name "-EXTENSIONALITY"))

       (copy-rw (symbolicate$ pkg-witness copy "-RW"))
       (import-ignores-2 (symbolicate$ pkg-witness import "-IGNORES-2"))
       (export-of-import (symbolicate$ pkg-witness export "-OF-" import))
       (import-of-export (symbolicate$ pkg-witness import "-OF-" export))

       (l (symbolicate$ pkg-witness "L"))
       (x (symbolicate$ pkg-witness "X"))
       (l1 (symbolicate$ pkg-witness l 1))
       (l2 (symbolicate$ pkg-witness l 2))
       (b (symbolicate$ pkg-witness "B"))
       (i (symbolicate$ pkg-witness "I"))
       (i1 (symbolicate$ pkg-witness i 1))
       (i2 (symbolicate$ pkg-witness i 2))
       (e (symbolicate$ pkg-witness "E"))
       (e1 (symbolicate$ pkg-witness e 1))
       (e2 (symbolicate$ pkg-witness e 2)))

    `((set-ignore-ok t)

      (local
        (defthm name-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            ,@(and element-recognizer
                   element-fixer
                   element-equiv
                   (member element-equiv '(iff))
                   `(:in-theory (enable ,element-recognizer
                                        ,element-fixer
                                        ,element-equiv)))
            :by (:functional-instance lem/vector$a::name-tp
                                      ,@fi-bindings)))))

      (local
        (defthm-fi element-copy-fi
          t
          :rule-classes ()
          :theorem lem/vector$a::element-copy-rw
          :bindings ,fi-bindings))

      (local
        (defthm element-export-p-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            ,@(and (member element-equiv '(iff))
                   `(:in-theory (enable ,element-recognizer
                                        ,element-fixer
                                        ,element-equiv)))
            :by (:functional-instance lem/vector$a::element-export-p-of-element-export
                                      ,@fi-bindings)))))

      (local
        (defthm recognizer-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            ,@(and element-recognizer
                   `(:in-theory (disable ,element-recognizer)))
            :by (:functional-instance lem/vector$a::recognizer-rec
                                      ,@fi-bindings)))))

      (local
        (defthm recognizer-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,recognizer-rec)
            :by (:functional-instance lem/vector$a::recognizer
                                      ,@fi-bindings)))))

      (local
        (defthm creator-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            ,@(and element-creator
                   `(:in-theory (disable element-creator)))
            :by (:functional-instance lem/vector$a::creator-rec
                                      ,@fi-bindings)))))

      (local
        (defthm creator-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,creator-rec)
            :by (:functional-instance lem/vector$a::creator
                                      ,@fi-bindings)))))

      (local
        (defthm fixer-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,recognizer
                                ,creator)
            :by (:functional-instance lem/vector$a::fixer
                                      ,@fi-bindings)))))

      (local
        (defthm length-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer)
            :by (:functional-instance lem/vector$a::length
                                      ,@fi-bindings)))))

      ,@(and resizable
             `((local
                 (defthm resizer-rec-fi
                   t
                   :rule-classes ()
                   :hints
                   (("Goal"
                     ,@(and element-creator
                            `(:in-theory (disable ,element-creator)))
                     :by (:functional-instance lem/vector$a::resizer-rec
                                               ,@fi-bindings)))))))

      (local
        (defthm resizer-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,@(and resizable
                                       `(,resizer-rec)))
            :by (:functional-instance lem/vector$a::resizer
                                      ,@fi-bindings)))))

      (local
        (defthm accessor-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            ,@(and element-creator
                   `(:in-theory (disable ,element-creator)))
            :by (:functional-instance lem/vector$a::accessor-rec
                                      ,@fi-bindings)))))

      (local
        (defthm accessor-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,accessor-rec
                                ,@(and element-fixer
                                       `(,element-fixer)))
            :by (:functional-instance lem/vector$a::accessor
                                      ,@fi-bindings)))))

      (local
        (defthm updater-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :by (:functional-instance lem/vector$a::updater-rec
                                      ,@fi-bindings)))))

      (local
        (defthm updater-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,updater-rec
                                ,@(and element-fixer
                                       `(,element-fixer)))
            :by (:functional-instance lem/vector$a::updater
                                      ,@fi-bindings)))))

      (local
        (defthm equiv-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,accessor)
            :by (:functional-instance lem/vector$a::equiv-rec
                                      ,@fi-bindings)))))

      (local
        (defthm equiv-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,length
                                ,equiv-rec)
            :by (:functional-instance lem/vector$a::equiv
                                      ,@fi-bindings)))))

      (local
        (defthm same-elements-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,accessor
                                ,same-elements)
            :by (:functional-instance lem/vector$a::same-elements
                                      ,@fi-bindings))
           ("Subgoal 1"
            :in-theory (enable ,same-elements)))))

      (local
        (defthm copy-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,accessor
                                ,updater
                                ,@(and element-fixer
                                       `(,element-fixer))
                                ,@(and element-copy
                                       `(,element-copy)))
            :by (:functional-instance lem/vector$a::copy-rec
                                      ,@fi-bindings)))))

      (local
        (defthm copy-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,fixer
                                ,length
                                ,resizer
                                ,copy-rec)
            :by (:functional-instance lem/vector$a::copy
                                      ,@fi-bindings)))))

      (local
        (defthm exportp-rec-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            ,@(cond
                (element-export-p
                 `(:in-theory (disable ,element-export-p)))
                (element-recognizer
                 `(:in-theory (disable ,element-recognizer))))
            :by (:functional-instance lem/vector$a::exportp-rec
                                      ,@fi-bindings)))))

      (local
        (defthm exportp-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,exportp-rec)
            :by (:functional-instance lem/vector$a::exportp
                                      ,@fi-bindings)))))

      (local
        (defthm export-acc-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,accessor
                                ,@(cond
                                    (element-export
                                     `(,element-export))
                                    (element-fixer
                                     `(,element-fixer))))
            :by (:functional-instance lem/vector$a::export-acc
                                      ,@fi-bindings)))))

      (local
        (defthm export-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,length
                                ,export-acc)
            :by (:functional-instance lem/vector$a::export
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
                                    (element-import
                                     `(,element-import))
                                    (element-fixer
                                     `(,element-fixer))))
            :by (:functional-instance lem/vector$a::import-rec
                                      ,@fi-bindings)))))

      (local
        (defthm import-fi
          t
          :rule-classes ()
          :hints
          (("Goal"
            :in-theory (disable ,creator
                                ,fixer
                                ,resizer
                                ,exportp
                                ,import-rec)
            :by (:functional-instance lem/vector$a::import
                                      ,@fi-bindings)))))

      (local
        (in-theory
          (current-theory 'acl2::ground-zero)))

      ;; Verify Guards
      (verify-guards ,recognizer-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::recognizer-rec)
                                    ,@fi-bindings))))

      (verify-guards ,recognizer
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::recognizer)
                                    ,@fi-bindings))))

      (verify-guards ,creator-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::creator-rec)
                                    ,@fi-bindings))))

      (verify-guards ,creator
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::creator)
                                    ,@fi-bindings))))

      (verify-guards ,fixer
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::fixer)
                                    ,@fi-bindings))))

      (verify-guards ,length
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::length)
                                    ,@fi-bindings))))

      ,@(and resizable
             `((verify-guards ,resizer-rec
                 :hints
                 (("Goal"
                   :by (:functional-instance (:guard-theorem lem/vector$a::resizer-rec)
                                             ,@fi-bindings))))))

      (verify-guards ,resizer
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::resizer)
                                    ,@fi-bindings))))

      (verify-guards ,accessor-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::accessor-rec)
                                    ,@fi-bindings))))

      (verify-guards ,accessor
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::accessor)
                                    ,@fi-bindings))))

      (verify-guards ,updater-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::updater-rec)
                                    ,@fi-bindings))))

      (verify-guards ,updater
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::updater)
                                    ,@fi-bindings))))

      (verify-guards ,equiv-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::equiv-rec)
                                    ,@fi-bindings))))

      (verify-guards ,equiv
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::equiv)
                                    ,@fi-bindings))))

      (verify-guards ,same-elements
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::same-elements)
                                    ,@fi-bindings))))

      (verify-guards ,copy-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::copy-rec)
                                    ,@fi-bindings))))

      (verify-guards ,copy
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::copy)
                                    ,@fi-bindings))))

      (verify-guards ,exportp-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::exportp-rec)
                                    ,@fi-bindings))))

      (verify-guards ,exportp
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::exportp)
                                    ,@fi-bindings))))

      (verify-guards ,export-acc
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::export-acc)
                                    ,@fi-bindings))))

      (verify-guards ,export
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::export)
                                    ,@fi-bindings))))

      (verify-guards ,import-rec
        :hints
        (("Goal"
          :by (:functional-instance (:guard-theorem lem/vector$a::import-rec)
                                    ,@fi-bindings))))

      (verify-guards ,import
        :hints
        (("Goal"
          :by (:instance (:functional-instance (:guard-theorem lem/vector$a::import)
                                               ,@fi-bindings)
                         (vector ,name)
                         (export ,x)))))

      ;; Return Values
      (defthm-fi ,booleanp-of-recognizer
        (booleanp (,recognizer ,name))
        :rule-classes
        ((:rewrite :corollary (equal (booleanp (,recognizer ,name)) t))
         (:type-prescription :typed-term (,recognizer ,name)))
        :theorem lem/vector$a::booleanp-of-recognizer
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-cr
        (implies (,recognizer ,name)
                 (or (and (consp ,name)
                          (not (true-listp ,name)))
                     (and (symbolp ,name)
                          (not (equal ,name nil))
                          (not (equal ,name t)))))
        :rule-classes :compound-recognizer
        :theorem lem/vector$a::recognizer-cr
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-creator
        (,recognizer (,creator))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,creator)) t))
         (:forward-chaining :trigger-terms ((,creator))))
        :theorem lem/vector$a::recognizer-of-creator
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-fixer
        (,recognizer (,fixer ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,fixer ,name)) t))
         (:forward-chaining :trigger-terms ((,fixer ,name))))
        :theorem lem/vector$a::recognizer-of-fixer
        :bindings ,fi-bindings)

      (defthm-fi ,natp-of-length
        (natp (,length ,name))
        :rule-classes
        ((:rewrite :corollary (equal (natp (,length ,name)) t))
         (:type-prescription :typed-term (,length ,name)))
        :theorem lem/vector$a::natp-of-length
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-resizer
        (,recognizer (,resizer ,l ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,resizer ,l ,name)) t))
         (:forward-chaining :trigger-terms ((,resizer ,l ,name))))
        :theorem lem/vector$a::recognizer-of-resizer
        :bindings ,fi-bindings)

      ,@(and element-recognizer
             `((defthm-fi ,element-recognizer-of-accessor
                 (,element-recognizer (,accessor ,i ,name))
                 :rule-classes
                 (:rewrite
                  (:forward-chaining :trigger-terms ((,accessor ,i ,name))))
                 :theorem lem/vector$a::element-recognizer-of-accessor
                 :bindings ,fi-bindings)))

      (defthm-fi ,recognizer-of-updater
        (,recognizer (,updater ,i ,e ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,updater ,i ,e ,name)) t))
         (:forward-chaining :trigger-terms ((,updater ,i ,e ,name))))
        :theorem lem/vector$a::recognizer-of-updater
        :bindings ,fi-bindings)

      (defthm-fi ,booleanp-of-equiv
        (booleanp (,equiv ,name1 ,name2))
        :rule-classes
        ((:rewrite :corollary (equal (booleanp (,equiv ,name1 ,name2)) t))
         (:type-prescription :typed-term (,equiv ,name1 ,name2)))
        :theorem lem/vector$a::booleanp-of-equiv
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-copy
        (,recognizer (,copy ,name1 ,name2))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,copy ,name1 ,name2)) t))
         (:forward-chaining :trigger-terms ((,copy ,name1 ,name2))))
        :theorem lem/vector$a::recognizer-of-copy
        :bindings ,fi-bindings)

      (defthm-fi ,exportp-rec-tp
        (booleanp (,exportp-rec ,x))
        :rule-classes
        ((:rewrite :corollary (equal (booleanp (,exportp-rec ,x)) t))
         (:type-prescription :typed-term (,exportp-rec ,x)))
        :theorem lem/vector$a::exportp-rec-tp
        :bindings ,fi-bindings)

      (defthm-fi ,exportp-rec-cr
        (implies (,exportp-rec ,x)
                 (true-listp ,x))
        :rule-classes :compound-recognizer
        :theorem lem/vector$a::exportp-rec-cr
        :bindings ,fi-bindings)

      ,@(and (or element-export-p
                 element-recognizer)
             `((defthm-fi ,element-export-p-of-nth-when-exportp-rec
                 (implies (and (natp ,i)
                               (< ,i (len ,x))
                               (,exportp-rec ,x))
                          (,(or element-export-p
                                element-recognizer)
                            (nth ,i ,x)))
                 :theorem lem/vector$a::element-export-p-of-nth-when-exportp-rec
                 :bindings ,fi-bindings)))

      (defthm-fi ,exportp-tp
        (booleanp (,exportp ,x))
        :rule-classes
        ((:rewrite :corollary (equal (booleanp (,exportp ,x)) t))
         (:type-prescription :typed-term (,exportp ,x)))
        :theorem lem/vector$a::exportp-tp
        :bindings ,fi-bindings)

      (defthm-fi ,exportp-cr
        (implies (,exportp ,x)
                 (and (consp ,x)
                      (true-listp ,x)))
        :rule-classes :compound-recognizer
        :theorem lem/vector$a::exportp-cr
        :bindings ,fi-bindings)

      (defthm-fi ,exportp-of-export
        (,exportp (,export ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,exportp (,export ,name)) t))
         (:forward-chaining :trigger-terms ((,export ,name))))
        :theorem lem/vector$a::exportp-of-export
        :bindings ,fi-bindings)

      (defthm-fi ,recognizer-of-import
        (,recognizer (,import ,export ,name))
        :rule-classes
        ((:rewrite :corollary (equal (,recognizer (,import ,export ,name)) t))
         (:forward-chaining :trigger-terms ((,import ,export ,name))))
        :theorem lem/vector$a::recognizer-of-import
        :bindings ,fi-bindings)

      ;; Congruences
      (defequiv ,equiv
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::equiv-is-an-equivalence
                                    ,@fi-bindings))))

      (defthmd ,equiv-def
        (equal (,equiv ,name1 ,name2)
               (equal (,fixer ,name1) (,fixer ,name2)))
        :rule-classes :definition
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::equiv-def
                                    ,@fi-bindings))))

      (defthm-fi ,equiv-when-equal-fixer
        (implies (equal (,fixer ,name1) (,fixer ,name2))
                 (,equiv ,name1 ,name2))
        :theorem lem/vector$a::equiv-when-equal-fixer
        :bindings ,fi-bindings)

      (defthm-fi ,equiv-when-recognizer
        (implies (and (,recognizer ,name1)
                      (,recognizer ,name2))
                 (equal (,equiv ,name1 ,name2)
                        (equal ,name1 ,name2)))
        :theorem lem/vector$a::equiv-when-recognizer
        :bindings ,fi-bindings)

      (defthm-fi ,fixer-when-recognizer
        (implies (,recognizer ,name)
                 (equal (,fixer ,name) ,name))
        :theorem lem/vector$a::fixer-when-recognizer
        :bindings ,fi-bindings)

      (defthm-fi ,fixer-when-not-recognizer
        (implies (not (,recognizer ,name))
                 (equal (,fixer ,name) (,creator)))
        :theorem lem/vector$a::fixer-when-not-recognizer
        :bindings ,fi-bindings)

      (defcong ,equiv equal (,fixer ,name) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::equiv-implies-equal-fixer-1
                                    ,@fi-bindings))))

      (defthm-fi ,fixer-mod-equiv
        (,equiv (,fixer ,name) ,name)
        :theorem lem/vector$a::fixer-mod-equiv
        :bindings ,fi-bindings)

      (defcong ,equiv equal (,length ,name) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::equiv-implies-equal-length-1
                                    ,@fi-bindings))))

      (defcong nat-equiv equal (,resizer ,l ,name) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::nat-equiv-implies-equal-resizer-1
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,resizer ,l ,name) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::equiv-implies-equal-resizer-2
                                    ,@fi-bindings))))

      (defcong nat-equiv equal (,accessor ,i ,name) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::nat-equiv-implies-equal-accessor-1
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,accessor ,i ,name) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::equiv-implies-equal-accessor-2
                                    ,@fi-bindings))))

      (defcong nat-equiv equal (,updater ,i ,e ,name) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::nat-equiv-implies-equal-updater-1
                                    ,@fi-bindings))))

      ,@(and element-equiv
             `((defcong ,element-equiv equal (,updater ,i ,e ,name) 2
                 :hints
                 (("Goal"
                   :by (:functional-instance lem/vector$a::element-equiv-implies-equal-updater-2
                                             ,@fi-bindings))))))

      (defcong ,equiv equal (,updater ,i ,e ,name) 3
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::equiv-implies-equal-updater-3
                                    ,@fi-bindings))))

      (defcong nat-equiv equal (,copy-rec ,b ,name1 ,name2) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::nat-equiv-implies-equal-copy-rec-1
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,copy-rec ,b ,name1 ,name2) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::equiv-implies-equal-copy-rec-2
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,copy-rec ,b ,name1 ,name2) 3
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::equiv-implies-equal-copy-rec-3
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,copy ,name1 ,name2) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::equiv-implies-equal-copy-1
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,copy ,name1 ,name2) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::equiv-implies-equal-copy-2
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,export ,name) 1
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::equiv-implies-equal-export-1
                                    ,@fi-bindings))))

      (defcong ,equiv equal (,import ,export ,name) 2
        :hints
        (("Goal"
          :by (:functional-instance lem/vector$a::equiv-implies-equal-import-2
                                    ,@fi-bindings))))

      ;; Length
      ,@(if resizable
            `((defthm-fi ,length-of-creator
                (equal (,length (,creator))
                       ,default-length)
                :theorem lem/vector$a::length-of-creator
                :bindings ,fi-bindings)

              ,@(and (zp default-length-val)
                     `((defthm ,zp-of-length
                         (equal (zp (,length ,name))
                                (,equiv ,name (,creator)))
                         :rule-classes
                         (:rewrite
                          (:forward-chaining :corollary (implies (zp (,length ,name))
                                                                 (,equiv ,name (,creator)))))
                         :hints
                         (("Goal"
                           :use ((:instance (:functional-instance lem/vector$a::zp-of-length
                                                                  ,@fi-bindings)
                                            (vector ,name))))))))

              (defthm-fi ,length-of-resizer
                (equal (,length (,resizer ,l ,name))
                       (nfix ,l))
                :theorem lem/vector$a::length-of-resizer
                :bindings ,fi-bindings)

              (defthm-fi ,length-of-updater
                (equal (,length (,updater ,i ,e ,name))
                       (,length ,name))
                :theorem lem/vector$a::length-of-updater
                :bindings ,fi-bindings))

            `((defthm-fi ,length-rw
                (equal (,length ,name)
                       ,default-length)
                :theorem lem/vector$a::length-rw
                :bindings ,fi-bindings)))

      ;; Resizer
      ,@(if resizable
            `((defthm-fi ,resizer-of-resizer
                (implies (or (<= (nfix ,l1) (nfix ,l2))
                             (<= (,length ,name) (nfix ,l2)))
                         (equal (,resizer ,l1 (,resizer ,l2 ,name))
                                (,resizer ,l1 ,name)))
                :theorem lem/vector$a::resizer-of-resizer
                :bindings ,fi-bindings))

            `((defthm-fi ,resizer-rw
                (equal (,resizer ,l ,name)
                       (,fixer ,name))
                :theorem lem/vector$a::resizer-rw
                :bindings ,fi-bindings)))

      ;; Accessor
      (defthm-fi ,accessor-oob
        (implies (<= ,(if resizable
                          `(,length ,name)
                          default-length)
                     (nfix ,i))
                 (equal (,accessor ,i ,name)
                        ,(if element-creator
                             `(,element-creator)
                             initial-element)))
        :theorem lem/vector$a::accessor-oob
        :bindings ,fi-bindings)

      (defthm-fi ,accessor-of-creator
        (equal (,accessor ,i (,creator))
               ,(if element-creator
                    `(,element-creator)
                    initial-element))
        :theorem lem/vector$a::accessor-of-creator
        :bindings ,fi-bindings)

      ,@(and resizable
             `((defthm-fi ,accessor-of-resizer
                 (equal (,accessor ,i (,resizer ,l ,name))
                        (if (< (nfix ,i) (nfix ,l))
                            (,accessor ,i ,name)
                            ,(if element-creator
                                 `(,element-creator)
                                 initial-element)))
                 :theorem lem/vector$a::accessor-of-resizer
                 :bindings ,fi-bindings)))

      (defthm-fi ,accessor-of-updater
        (equal (,accessor ,i1 (,updater ,i2 ,e ,name))
               (cond
                 ((<= ,(if resizable
                           `(,length ,name)
                           default-length)
                      (nfix ,i1))
                  ,(if element-creator
                       `(,element-creator)
                       initial-element))
                 ((nat-equiv ,i1 ,i2)
                  ,(if element-fixer
                       `(,element-fixer ,e)
                       e))
                 (t
                  (,accessor ,i1 ,name))))
        :theorem lem/vector$a::accessor-of-updater
        :bindings ,fi-bindings)

      ;; Updater
      (defthm-fi ,updater-oob
        (implies (<= ,(if resizable
                          `(,length ,name)
                          default-length)
                     (nfix ,i))
                 (equal (,updater ,i ,e ,name)
                        (,fixer ,name)))
        :theorem lem/vector$a::updater-oob
        :bindings ,fi-bindings)

      (defthm-fi ,updater-of-accessor
        (equal (,updater ,i (,accessor ,i ,name) ,name)
               (,fixer ,name))
        :theorem lem/vector$a::updater-of-accessor
        :bindings ,fi-bindings)

      (defthm-fi ,updater-of-updater-same
        (implies (nat-equiv ,i1 ,i2)
                 (equal (,updater ,i1 ,e1 (,updater ,i2 ,e2 ,name))
                        (,updater ,i1 ,e1 ,name)))
        :theorem lem/vector$a::updater-of-updater-same
        :bindings ,fi-bindings)

      (defthm-fi ,updater-of-updater-diff
        (implies (not (nat-equiv ,i1 ,i2))
                 (equal (,updater ,i1 ,e1 (,updater ,i2 ,e2 ,name))
                        (,updater ,i2 ,e2 (,updater ,i1 ,e1 ,name))))
        :rule-classes
        ((:rewrite :loop-stopper ((,i1 ,i2 ,updater))))
        :theorem lem/vector$a::updater-of-updater-diff
        :bindings ,fi-bindings)

      ;; Extensionality
      (defthmd ,extensionality
        (implies (and (,recognizer ,name1)
                      (,recognizer ,name2))
                 (equal (equal ,name1 ,name2)
                        ,(if resizable
                             `(and (nat-equiv (,length ,name1) (,length ,name2))
                                   (let ((,i (,vector-index ,name1 ,name2)))
                                     (,(or element-equiv 'equal)
                                       (,accessor ,i ,name1)
                                       (,accessor ,i ,name2))))
                             `(let ((,i (,vector-index ,name1 ,name2)))
                                (,(or element-equiv 'equal)
                                  (,accessor ,i ,name1)
                                  (,accessor ,i ,name2))))))
        :rule-classes
        ((:rewrite :corollary
                   (implies (or (,recognizer ,name1)
                                (,recognizer ,name2))
                            (equal (equal ,name1 ,name2)
                                   (and (,recognizer ,name1)
                                        (,recognizer ,name2)
                                        ,@(and resizable
                                               `((equal (,length (double-rewrite ,name1))
                                                        (,length (double-rewrite ,name2)))))
                                        (let ((,i (,vector-index ,name1 ,name2)))
                                          (equal (,accessor ,i ,name1)
                                                 (,accessor ,i ,name2))))))))
        :hints
        (("Goal"
          :use ((:instance (:functional-instance lem/vector$a::vector-extensionality
                                                 ,@fi-bindings)
                           (vector1 ,name1)
                           (vector2 ,name2))))))

      (defthm-fi ,copy-rw
        (equal (,copy ,name1 ,name2)
               (,fixer ,name2))
        :theorem lem/vector$a::copy-rw
        :bindings ,fi-bindings)

      (defthm-fi ,import-ignores-2
        (equal (,import ,export ,name)
               (,import ,export :ignore))
        :rule-classes
        ((:rewrite :corollary (implies (syntaxp (not (equal ,name '':ignore)))
                                       (equal (,import ,export ,name)
                                              (,import ,export :ignore)))))
        :theorem lem/vector$a::import-ignores-2
        :bindings ,fi-bindings)

      (defthm-fi ,export-of-import
        (implies (,exportp ,export)
                 (equal (,export (,import ,export ,name))
                        ,export))
        :theorem lem/vector$a::export-of-import
        :bindings ,fi-bindings)

      (defthm-fi ,import-of-export
        (equal (,import (,export ,name1) ,name2)
               (,fixer ,name1))
        :theorem lem/vector$a::import-of-export
        :bindings ,fi-bindings))))


;;;; `DEFVECTOR$A-FN'
(defun defvector$a-fn (form debug)
  (declare (xargs :mode :program
                  :guard (true-listp form)))
  `(with-output
     ,@(and (not debug)
            *constructor-output*)
     (make-event
       (b* (((mv tmp property) (defvector$a/parse-form ',form state))

            (name (access vector$a-property property :name))
            (element-stobj-property (cdr (assoc :element-stobj-property tmp)))
            (pkg-witness (access vector$a-property property :pkg-witness))

            (begin-label (symbolicate$ pkg-witness name "-BEGIN"))
            (end-label (symbolicate$ pkg-witness name "-END"))
            (theory (access vector$a-property property :theory))
            (exportp (access vector$a-property property :exportp))
            (exportp-rec (symbolicate$ pkg-witness exportp "-REC")))

         `(progn
            (deflabel ,begin-label)

            ,@(let ((default-length (access vector$a-property
                                            property
                                            :default-length))
                    (default-length-val (cdr (assoc :default-length-val tmp))))
                (and (not (getpropc default-length 'acl2::const))
                     `((defconst ,default-length ,default-length-val))))

            ,@(let ((initial-element (access vector$a-property
                                             property
                                             :initial-element))
                    (initial-element-val (cdr (assoc :initial-element-val tmp))))
                (and (not element-stobj-property)
                     (not (getpropc initial-element 'acl2::const))
                     `((defconst ,initial-element ,initial-element-val))))

            (encapsulate ()

              ,@(defvector$a/element-constraints tmp property)

              (local
                (deflabel end-of-prologue))

              (local
                ,(if (access vector$a-property property :resizable)
                     '(include-book "projects/atomic-stobjs/lemmas/vector/a-resizable" :dir :system)
                     '(include-book "projects/atomic-stobjs/lemmas/vector/a-fixed-length" :dir :system)))

              (local
                (table acl2::theory-invariant-table nil nil :clear))

              (local
                (in-theory
                  (union-theories (current-theory 'acl2::ground-zero)
                                  (set-difference-theories
                                   (current-theory 'end-of-prologue)
                                   (current-theory ',begin-label)))))

              ,@(let ((element-absstobj-info (cdr (assoc :element-absstobj-info tmp))))
                  (and element-absstobj-info
                       `((local
                           (in-theory
                             (enable ,@(strip-cars (cdr element-absstobj-info))))))))

              ,@(let ((element-recognizer (access vector$a-property property :element-recognizer)))
                  (and element-recognizer
                       `((local
                           (in-theory
                             (enable (:e ,element-recognizer)))))))

              (local
                (in-theory
                  (e/d ()
                       (,@(let ((element-recognizer (access vector$a-property property :element-recognizer))
                                (element-fixer (access vector$a-property property :element-fixer))
                                (element-equiv (access vector$a-property property :element-equiv)))
                            (and element-recognizer
                                 element-fixer
                                 element-equiv
                                 (list element-recognizer
                                       element-fixer
                                       element-equiv)))))))

              ,@(defvector$a/make-defuns tmp property)

              ,@(defvector$a/make-theorems tmp property))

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


;;;; `DEFVECTOR$A'
(defmacro defvector$a
    (&whole form
       name dimensions
     &key
       (element-type 'nil)
       (initial-element 'nil)
       (element-recognizer 'nil)
       (element-fixer 'nil)
       (element-equiv 'nil)

       (resizable 't)

       (recognizer 'nil)
       (creator 'nil)
       (fixer 'nil)
       (equiv 'nil)
       (length 'nil)
       (resizer 'nil)
       (accessor 'nil)
       (updater 'nil)
       (copy 'nil)
       (exportp 'nil)
       (export 'nil)
       (import 'nil)

       (pkg-witness 'nil)
       (debug 'nil))

  (declare (xargs :guard t)
           (ignore name dimensions
                   element-type initial-element element-recognizer
                   element-fixer element-equiv

                   resizable

                   recognizer
                   creator
                   fixer
                   equiv
                   length
                   resizer
                   accessor
                   updater
                   copy
                   exportp
                   export
                   import

                   pkg-witness))
  (defvector$a-fn form debug))
