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

(include-book "../utilities/top")
(include-book "../lemmas/vector/nat-defuns")


;;;; `DEFVECTOR$ABS/PARSE-FORM'
(defun defvector$abs/parse-form (form state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (true-listp form)))
  (b* (((list* & name kvl) form)
       ((unless (legal-variablep name))
        (mv-er 2 hard 'defvector$abs
               "Invalid stobj name: ~x0." name))
       ((unless (keyword-value-listp kvl))
        (mv-er 2 hard 'defvector$abs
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
        (mv-er 2 hard 'defvector$abs
               "~x0 is not a legal variable name." recognizer))
       (creator (let ((creator (assoc-keyword :creator kvl)))
                  (if creator
                      (second creator)
                      (symbolicate$ pkg-witness "CREATE-" name))))
       ((unless (legal-variablep creator))
        (mv-er 2 hard 'defvector$abs
               "~x0 is not a legal variable name." creator))
       (clear (let ((clear (assoc-keyword :clear kvl)))
                (if clear
                    (second clear)
                    (symbolicate$ pkg-witness name "-CLR"))))
       ((unless (legal-variablep clear))
        (mv-er 2 hard 'defvector$abs
               "~x0 is not a legal variable name." clear))
       (fixer (let ((fixer (assoc-keyword :fixer kvl)))
                (if fixer
                    (second fixer)
                    (symbolicate$ pkg-witness name "-FIX"))))
       ((unless (legal-variablep fixer))
        (mv-er 2 hard 'defvector$abs
               "~x0 is not a legal variable name." fixer))
       (equiv (let ((equiv (assoc-keyword :equiv kvl)))
                (if equiv
                    (second equiv)
                    (symbolicate$ pkg-witness name "-EQV"))))
       ((unless (legal-variablep equiv))
        (mv-er 2 hard 'defvector$abs
               "~x0 is not a legal variable name." equiv))
       (length (let ((length (assoc-keyword :length kvl)))
                 (if length
                     (second length)
                     (symbolicate$ pkg-witness name "-LEN"))))
       ((unless (legal-variablep length))
        (mv-er 2 hard 'defvector$abs
               "~x0 is not a legal variable name." length))
       (resizer (let ((resizer (assoc-keyword :resizer kvl)))
                  (if resizer
                      (second resizer)
                      (symbolicate$ pkg-witness name "-RSZ"))))
       ((unless (legal-variablep resizer))
        (mv-er 2 hard 'defvector$abs
               "~x0 is not a legal variable name." resizer))
       (accessor (let ((accessor (assoc-keyword :accessor kvl)))
                   (if accessor
                       (second accessor)
                       (symbolicate$ pkg-witness name "-REF"))))
       ((unless (legal-variablep accessor))
        (mv-er 2 hard 'defvector$abs
               "~x0 is not a legal variable name." accessor))
       (updater (let ((updater (assoc-keyword :updater kvl)))
                  (if updater
                      (second updater)
                      (symbolicate$ pkg-witness name "-SET"))))
       ((unless (legal-variablep updater))
        (mv-er 2 hard 'defvector$abs
               "~x0 is not a legal variable name." updater))
       (copy (let ((copy (assoc-keyword :copy kvl)))
               (if copy
                   (second copy)
                   (symbolicate$ pkg-witness name "-COPY"))))
       ((unless (legal-variablep copy))
        (mv-er 2 hard 'defvector$abs
               "~x0 is not a legal variable name." copy))
       (export (let ((export (assoc-keyword :export kvl)))
                 (if export
                     (second export)
                     (symbolicate$ pkg-witness name "-EXPORT"))))
       ((unless (legal-variablep export))
        (mv-er 2 hard 'defvector$abs
               "~x0 is not a legal variable name." export))
       (import (let ((import (assoc-keyword :import kvl)))
                 (if import
                     (second import)
                     (symbolicate$ pkg-witness name "-IMPORT"))))
       ((unless (legal-variablep import))
        (mv-er 2 hard 'defvector$abs
               "~x0 is not a legal variable name." import))

       (debug (let ((debug (assoc-keyword :debug kvl)))
                (and debug
                     (second debug))))
       ((unless (booleanp debug))
        (mv-er 2 hard 'defvector$abs
               "If provided, ~x0 must be boolean." :debug))
       (executable (let ((executable (assoc-keyword :executable kvl)))
                     (and executable
                          (second executable))))
       ((unless (booleanp executable))
        (mv-er 2 hard 'defvector$abs
               "If provided, ~x0 must be boolean." :executable))
       (attachable (let ((attachable (assoc-keyword :attachable kvl)))
                     (and attachable
                          (second attachable))))
       ((unless (booleanp attachable))
        (mv-er 2 hard 'defvector$abs
               "If provided, ~x0 must be boolean." :attachable))

       (logic (let ((logic (assoc-keyword :logic kvl)))
                (if logic
                    (second logic)
                    (symbolicate$ pkg-witness name "$A"))))
       (stobj$a-property (stobj$a-property logic (w state)))
       ((unless (and stobj$a-property
                     (vector$a-property-p stobj$a-property)))
        (mv-er 2 hard 'defvector$abs
               "~x0 is not the name of a known logical vector interface."
               logic))
       (exec (let ((exec (assoc-keyword :exec kvl)))
               (if exec
                   (second exec)
                   (symbolicate$ pkg-witness name "$C"))))
       (stobj$c-property (stobj$c-property exec (w state)))
       ((unless (and stobj$c-property
                     (vector$c-property-p stobj$c-property)))
        (mv-er 2 hard 'defvector$abs
               "~x0 is not the name of a known concrete vector."
               exec))

       (element-type (access vector$a-property stobj$a-property :element-type))
       (element-stobj-property (and element-type
                                    (getpropc element-type 'acl2::stobj)))
       (element-absstobj-info (and element-stobj-property
                                   (getpropc element-type 'acl2::absstobj-info)))
       (element-stobj$abs-property (stobj$abs-property element-type (w state)))
       (element$a (access stobj$abs-property element-stobj$abs-property :name$a))
       (element-stobj$a-property (stobj$a-property element$a (w state)))
       (element-recognizer (if element-stobj$abs-property
                               (access stobj$abs-property element-stobj$abs-property :recognizer)
                               (access vector$a-property stobj$a-property :element-recognizer)))
       (element-creator (and element-stobj$abs-property
                             (access stobj$abs-property element-stobj$abs-property :creator)))
       (element-fixer (if element-stobj$abs-property
                          (access stobj$abs-property element-stobj$abs-property :fixer)
                          (access vector$a-property stobj$a-property :element-fixer)))
       (element-equiv (if element-stobj$abs-property
                          (access stobj$abs-property element-stobj$abs-property :equiv)
                          (access vector$a-property stobj$a-property :element-equiv)))
       (element-copy (and element-stobj$abs-property
                          (access stobj$abs-property element-stobj$abs-property :copy)))
       (element-export (and element-stobj$abs-property
                            (access stobj$abs-property element-stobj$abs-property :export)))
       (element-import (and element-stobj$abs-property
                            (access stobj$abs-property element-stobj$abs-property :import)))

       (%name (symbolicate$ pkg-witness "%" name)))

    (mv (list (cons :element-stobj-property element-stobj-property)
              (cons :element-absstobj-info element-absstobj-info)
              (cons :element-stobj$abs-property element-stobj$abs-property)
              (cons :element-stobj$a-property element-stobj$a-property)
              (cons :element-recognizer element-recognizer)
              (cons :element-creator element-creator)
              (cons :element-fixer element-fixer)
              (cons :element-equiv element-equiv)
              (cons :element-copy element-copy)
              (cons :element-export element-export)
              (cons :element-import element-import)
              (cons :executable executable)
              (cons :attachable attachable)
              (cons :debug debug)
              (cons :property$a stobj$a-property)
              (cons :property$c stobj$c-property)
              (cons :%name %name)
              (cons :%recognizer (symbolicate$ pkg-witness %name (make-predicate-suffix %name)))
              (cons :%creator (symbolicate$ pkg-witness "CREATE-" %name))
              (cons :%length (symbolicate$ pkg-witness %name "-LEN"))
              (cons :%resizer (symbolicate$ pkg-witness %name "-RSZ"))
              (cons :%accessor (symbolicate$ pkg-witness %name "-REF"))
              (cons :%updater (symbolicate$ pkg-witness %name "-SET")))
        (make vector$abs-property
              :name name
              :name$a logic
              :name$c exec
              :corr (symbolicate$ pkg-witness name "$CORR")
              :recognizer recognizer
              :creator creator
              :clear clear
              :fixer fixer
              :equiv equiv
              :length length
              :resizer resizer
              :accessor accessor
              :updater updater
              :copy copy
              :export export
              :import import

              :theory (symbolicate$ pkg-witness name "-THEORY")
              :pkg-witness pkg-witness))))


;;;; `DEFVECTOR$ABS/ELEMENT-CONSTRAINTS'
(defun defvector$abs/element-constraints (tmp property$c property$a property$abs)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (vector$c-property-p property$c)
                              (vector$a-property-p property$a)
                              (vector$abs-property-p property$abs)))
           (ignore property$c property$abs))
  (b* ((initial-element$a (access vector$a-property property$a :initial-element))
       (element-recognizer$a (access vector$a-property property$a :element-recognizer))
       (element-creator$a (access vector$a-property property$a :element-creator))
       (element-fixer$a (access vector$a-property property$a :element-fixer))
       (element-equiv$a (access vector$a-property property$a :element-equiv))
       (element-stobj$a-property (cdr (assoc :element-stobj$a-property tmp)))
       (element-copy$a (access stobj$a-property element-stobj$a-property :copy))
       (element-export-p$a (access stobj$a-property element-stobj$a-property :exportp))
       (element-export$a (access stobj$a-property element-stobj$a-property :export))
       (element-import$a (access stobj$a-property element-stobj$a-property :import)))
    (append
     '((local
         (defthm booleanp-of-natp
           (booleanp (natp x))
           :rule-classes :type-prescription))

       (local
         (defthm natp-of-nfix
           (natp (nfix x))
           :rule-classes
           ((:forward-chaining :trigger-terms ((nfix x))))))

       (local
         (defthm nfix-when-natp
           (implies (natp x)
                    (equal (nfix x)
                           x))))

       (local
         (defthm nat-equiv-rw
           (equal (nat-equiv x1 x2)
                  (equal (nfix x1)
                         (nfix x2)))))

       (local
         (defequiv nat-equiv)))

     (and element-recognizer$a
          element-fixer$a
          element-equiv$a
          `((local
              (defthm element-recognizer$a-of-initial-element$a
                (,element-recognizer$a ,(if element-creator$a
                                            `(,element-creator$a)
                                            initial-element$a))
                :rule-classes
                ,(and element-creator$a
                      `((:forward-chaining :trigger-terms ((,element-creator$a)))))))

            (local
              (defthm element-recognizer$a-of-element-fixer$a
                (,element-recognizer$a (,element-fixer$a element$a))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,element-fixer$a element$a))))))

            (local
              (defthm element-fixer$a-when-element-recognizer$a
                (implies (,element-recognizer$a element$a)
                         (equal (,element-fixer$a element$a)
                                element$a))))

            (local
              (defthm element-equiv$a-rw
                (equal (,element-equiv$a element$a1 element$a2)
                       (equal (,element-fixer$a element$a1)
                              (,element-fixer$a element$a2)))))

            (local
              (defequiv ,element-equiv$a))))

     (and element-copy$a
          element-fixer$a
          `((local
              (defthm element-copy$a-rw
                (equal (,element-copy$a element$a1 element$a2)
                       (,element-fixer$a element$a2))))))

     (and element-recognizer$a
          element-fixer$a
          element-equiv$a
          element-export-p$a
          element-export$a
          element-import$a
          `((local
              (defthm element-export-p$a-of-element-export$a
                (,element-export-p$a (,element-export$a element$a))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,element-export$a element$a))))))

            (local
              (defcong ,element-equiv$a equal (,element-export$a element$a) 1))

            (local
              (defthm element-recognizer$a-of-element-import$a
                (,element-recognizer$a (,element-import$a export element$a))
                :rule-classes
                ((:forward-chaining :trigger-terms ((,element-import$a export element$a))))))

            (local
              (defcong ,element-equiv$a equal (,element-import$a export element$a) 2))

            (local
              (defthm element-import$a-ignores-2
                (equal (,element-import$a export element$a)
                       (,element-import$a export :ignore))
                :rule-classes
                ((:rewrite :corollary (implies (syntaxp (not (equal element$a '':ignore)))
                                               (equal (,element-import$a export element$a)
                                                      (,element-import$a export :ignore)))))))

            (local
              (defthm element-export$a-of-element-import$a
                (implies (,element-export-p$a export)
                         (equal (,element-export$a (,element-import$a export element$a))
                                export))))

            (local
              (defthm element-import$a-of-element-export$a
                (equal (,element-import$a (,element-export$a element$a1) element$a2)
                       (,element-fixer$a element$a1)))))))))


;;;; `DEFVECTOR$ABS/MAKE-CORR'
(defun defvector$abs/make-corr (property$c property$a property$abs)
  (declare (xargs :mode :program
                  :guard (and (vector$c-property-p property$c)
                              (vector$a-property-p property$a)
                              (vector$abs-property-p property$abs))))
  (b* ((name$c (access vector$c-property property$c :name))
       (recognizer$c (access vector$c-property property$c :recognizer))
       (creator$c (access vector$c-property property$c :creator))
       (length$c (access vector$c-property property$c :length))
       (resizer$c (access vector$c-property property$c :resizer))
       (accessor$c (access vector$c-property property$c :accessor))
       (updater$c (access vector$c-property property$c :updater))

       (name$a (access vector$a-property property$a :name))
       (recognizer$a (access vector$a-property property$a :recognizer))
       (creator$a (access vector$a-property property$a :creator))
       (length$a (access vector$a-property property$a :length))
       (resizer$a (access vector$a-property property$a :resizer))
       (accessor$a (access vector$a-property property$a :accessor))
       (updater$a (access vector$a-property property$a :updater))
       (default-length (access vector$a-property property$a :default-length))
       (resizable (access vector$a-property property$a :resizable))
       (element-recognizer$a (access vector$a-property property$a :element-recognizer))

       (pkg-witness (access vector$abs-property property$abs :pkg-witness))
       (corr (access vector$abs-property property$abs :corr))
       (corr-contents (symbolicate$ pkg-witness corr "-CONTENTS"))
       (corr-wit (symbolicate$ pkg-witness corr "-WIT"))
       (corr-contents-necc (symbolicate$ pkg-witness corr-contents "-NECC"))

       (i (symbolicate$ pkg-witness "I")))

    `((defun-sk ,corr-contents (,name$c ,name$a)
        (declare (xargs :stobjs ,name$c
                        :guard (,recognizer$a ,name$a)))
        (forall ,i
          (if (and (natp ,i)
                   (< ,i (,length$c ,name$c))
                   (< ,i (,length$a ,name$a)))
              (non-exec (equal (,accessor$c ,i ,name$c)
                               (,accessor$a ,i ,name$a)))
              t))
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
          (implies (and (natp ,i)
                        (< ,i (,length$c ,name$c))
                        (,corr-contents ,name$c ,name$a)
                        (< ,i (,length$a ,name$a)))
                   (equal (,accessor$c ,i ,name$c)
                          (,accessor$a ,i ,name$a)))
          :rule-classes
          ((:rewrite :corollary (implies (and (natp ,i)
                                              (< ,i (,length$c ,name$c))
                                              (bind-free (find-match$corr ,name$c mfc state)
                                                         (,name$a))
                                              (,corr-contents ,name$c ,name$a)
                                              (< ,i (,length$a (double-rewrite ,name$a))))
                                         (equal (,accessor$c ,i ,name$c)
                                                (,accessor$a (double-rewrite ,i)
                                                             (double-rewrite ,name$a))))))
          :hints
          (("Goal"
            :use ,corr-contents-necc))))

      (defun ,corr (,name$c ,name$a)
        (declare (xargs :stobjs ,name$c
                        :guard (,recognizer$a ,name$a)))
        (and (,recognizer$c ,name$c)
             (,recognizer$a ,name$a)
             ;; This is a harmless condition for fixed-length vectors
             (equal (,length$c ,name$c)
                    (,length$a ,name$a))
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
        (defthm resizer{correspondence}-lemma
          (implies (and (,recognizer$c ,name$c)
                        (,recognizer$a ,name$a)
                        (equal (,length$c ,name$c)
                               (,length$a ,name$a))
                        (,corr-contents ,name$c ,name$a)
                        (natp i))
                   (,corr-contents (,resizer$c i ,name$c)
                                   (,resizer$a i ,name$a)))
          :hints
          (("Goal"
            :expand ((,corr-contents (,resizer$c i ,name$c)
                                     (,resizer$a i ,name$a)))))))

      (local
        (defthm updater{correspondence}-lemma
          (implies (and (,recognizer$c ,name$c)
                        (,recognizer$a ,name$a)
                        (equal (,length$c ,name$c)
                               (,length$a ,name$a))
                        (,corr-contents ,name$c ,name$a)
                        ,@(and element-recognizer$a
                               `((,element-recognizer$a v)))
                        (natp i)
                        (< i ,(if resizable
                                  `(,length$a ,name$a)
                                  default-length)))
                   (,corr-contents (,updater$c i v ,name$c)
                                   (,updater$a i v ,name$a)))
          :hints
          (("Goal"
            :expand ((,corr-contents (,updater$c i v ,name$c)
                                     (,updater$a i v ,name$a))))))))))


;;;; `DEFVECTOR$ABS/MAKE-DEFABSSTOBJ-FORM'
(defun defvector$abs/make-defabsstobj-form (tmp property$c property$a property$abs)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (vector$c-property-p property$c)
                              (vector$a-property-p property$a)
                              (vector$abs-property-p property$abs))))
  (b* ((name$c (access vector$c-property property$c :name))
       (recognizer$c (access vector$c-property property$c :recognizer))
       (creator$c (access vector$c-property property$c :creator))
       (length$c (access vector$c-property property$c :length))
       (resizer$c (access vector$c-property property$c :resizer))
       (accessor$c (access vector$c-property property$c :accessor))
       (updater$c (access vector$c-property property$c :updater))

       (recognizer$a (access vector$a-property property$a :recognizer))
       (creator$a (access vector$a-property property$a :creator))
       (length$a (access vector$a-property property$a :length))
       (resizer$a (access vector$a-property property$a :resizer))
       (accessor$a (access vector$a-property property$a :accessor))
       (updater$a (access vector$a-property property$a :updater))

       (name (access vector$abs-property property$abs :name))
       (corr (access vector$abs-property property$abs :corr))
       (recognizer (access vector$abs-property property$abs :recognizer))
       (creator (access vector$abs-property property$abs :creator))
       (length (access vector$abs-property property$abs :length))
       (resizer (access vector$abs-property property$abs :resizer))
       (accessor (access vector$abs-property property$abs :accessor))
       (updater (access vector$abs-property property$abs :updater))

       (%name (cdr (assoc :%name tmp)))
       (%recognizer (cdr (assoc :%recognizer tmp)))
       (%creator (cdr (assoc :%creator tmp)))
       (%length (cdr (assoc :%length tmp)))
       (%resizer (cdr (assoc :%resizer tmp)))
       (%accessor (cdr (assoc :%accessor tmp)))
       (%updater (cdr (assoc :%updater tmp)))
       (executable (cdr (assoc :executable tmp)))
       (attachable (cdr (assoc :attachable tmp)))
       (element-stobj-property (cdr (assoc :element-stobj-property tmp))))

    `((defabsstobj-events ,name
        :foundation ,name$c
        :recognizer (,recognizer :logic ,recognizer$a
                                 :exec ,recognizer$c)
        :creator (,creator :logic ,creator$a
                           :exec ,creator$c)
        :corr-fn ,corr
        :non-executable ,(not executable)
        :attachable ,attachable
        :exports ((,length :logic ,length$a
                           :exec ,length$c)
                  (,resizer :logic ,resizer$a
                            :exec ,resizer$c)
                  (,accessor :logic ,accessor$a
                             :exec ,accessor$c
                             ,@(and element-stobj-property
                                    `(:updater ,updater)))
                  (,updater :logic ,updater$a
                            :exec ,updater$c)))

      (defabsstobj ,%name
        :foundation ,name$c
        :recognizer (,%recognizer :logic ,recognizer$a
                                  :exec ,recognizer$c)
        :creator (,%creator :logic ,creator$a
                            :exec ,creator$c)
        :corr-fn ,corr
        :congruent-to ,name
        :non-executable t
        :exports ((,%length :logic ,length$a
                            :exec ,length$c)
                  (,%resizer :logic ,resizer$a
                             :exec ,resizer$c)
                  (,%accessor :logic ,accessor$a
                              :exec ,accessor$c
                              ,@(and element-stobj-property
                                     `(:updater ,%updater)))
                  (,%updater :logic ,updater$a
                             :exec ,updater$c))))))


;;;; `DEFVECTOR$ABS/MAKE-DEFUNS'
(defun defvector$abs/make-defuns (tmp property$c property$a property$abs)
  (declare (xargs :mode :program
                  :guard (and (alistp tmp)
                              (vector$c-property-p property$c)
                              (vector$a-property-p property$a)
                              (vector$abs-property-p property$abs)))
           (ignore property$c))
  (b* ((pkg-witness (access vector$abs-property property$abs :pkg-witness))
       (name (access vector$abs-property property$abs :name))
       (name1 (symbolicate$ pkg-witness name 1))
       (name2 (symbolicate$ pkg-witness name 2))
       (recognizer (access vector$abs-property property$abs :recognizer))
       (length (access vector$abs-property property$abs :length))
       (resizer (access vector$abs-property property$abs :resizer))
       (accessor (access vector$abs-property property$abs :accessor))
       (updater (access vector$abs-property property$abs :updater))

       (clear (access vector$abs-property property$abs :clear))
       (fixer (access vector$abs-property property$abs :fixer))
       (equiv (access vector$abs-property property$abs :equiv))
       (equiv-rec (symbolicate$ pkg-witness equiv "-REC"))
       (copy (access vector$abs-property property$abs :copy))
       (copy-rec (symbolicate$ pkg-witness copy "-REC"))
       (export (access vector$abs-property property$abs :export))
       (export-acc (symbolicate$ pkg-witness export "-ACC"))
       (import (access vector$abs-property property$abs :import))
       (import-rec (symbolicate$ pkg-witness import "-REC"))
       (import$inline (symbolicate$ pkg-witness import "$INLINE"))

       (%name (cdr (assoc :%name tmp)))

       (pkg-witness$a (access vector$a-property property$a :pkg-witness))
       (name$a (access vector$a-property property$a :name))
       (default-length (access vector$a-property property$a :default-length))
       (resizable (access vector$a-property property$a :resizable))
       (creator$a (access vector$a-property property$a :creator))
       (fixer$a (access vector$a-property property$a :fixer))
       (equiv$a (access vector$a-property property$a :equiv))
       (equiv-rec$a (symbolicate$ pkg-witness$a equiv$a "-REC"))
       (copy$a (access vector$a-property property$a :copy))
       (copy-rec$a (symbolicate$ pkg-witness$a copy$a "-REC"))
       (exportp$a (access vector$a-property property$a :exportp))
       (exportp-rec$a (symbolicate$ pkg-witness$a exportp$a "-REC"))
       (export$a (access vector$a-property property$a :export))
       (export-acc$a (symbolicate$ pkg-witness$a export$a "-ACC"))
       (import$a (access vector$a-property property$a :import))
       (import-rec$a (symbolicate$ pkg-witness$a import$a "-REC"))

       (element-stobj-property (cdr (assoc :element-stobj-property tmp)))
       (element-fixer (cdr (assoc :element-fixer tmp)))
       (element-equiv (cdr (assoc :element-equiv tmp)))
       (element-copy (cdr (assoc :element-copy tmp)))
       (element-export (cdr (assoc :element-export tmp)))
       (element-import (cdr (assoc :element-import tmp)))

       (import$a-ignores-2 (symbolicate$ pkg-witness$a import$a "-IGNORES-2"))

       (clear-rw (symbolicate$ pkg-witness clear "-RW"))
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

       (i (symbolicate$ pkg-witness "I"))
       (e (symbolicate$ pkg-witness "E"))
       (e1 (symbolicate$ pkg-witness e 1))
       (e2 (symbolicate$ pkg-witness e 2))
       (b (symbolicate$ pkg-witness "B"))
       (x (symbolicate$ pkg-witness "X"))
       (l (symbolicate$ pkg-witness "L"))
       (acc (symbolicate$ pkg-witness "ACC")))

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

      (defun ,equiv-rec (,b ,%name ,name)
        (declare (xargs :stobjs (,%name ,name)
                        :guard (and (natp ,b)
                                    (<= ,b ,(if resizable
                                                `(,length ,%name)
                                                default-length))
                                    (<= ,b ,(if resizable
                                                `(,length ,name)
                                                default-length)))
                        :type-prescription :none))
        (if (zp ,b)
            t
            (let ((,i (1- ,b)))
              (and (,(if element-stobj-property
                         element-equiv
                         'equal)
                     (,accessor ,i ,%name)
                     (,accessor ,i ,name))
                   (,equiv-rec ,i ,%name ,name)))))

      (defthm ,equiv-rec-rw
        (equal (,equiv-rec ,b ,name1 ,name2)
               (,equiv-rec$a ,b ,name1 ,name2))
        :hints
        (("Goal"
          :in-theory (enable ,equiv-rec$a))))

      (local
        (in-theory
          (disable ,equiv-rec)))

      (defun-inline ,equiv (,%name ,name)
        (declare (xargs :stobjs (,%name ,name)
                        :type-prescription :none))
        ,(if resizable
             `(and (equal (,length ,%name) (,length ,name))
                   (,equiv-rec (,length ,%name) ,%name ,name))
             `(,equiv-rec ,default-length ,%name ,name)))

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

      (defun ,copy-rec (,b ,%name ,name)
        (declare (xargs :stobjs (,%name ,name)
                        :guard (and (natp ,b)
                                    (<= ,b ,(if resizable
                                                `(,length ,%name)
                                                default-length))
                                    (<= ,b ,(if resizable
                                                `(,length ,name)
                                                default-length)))
                        :type-prescription :none))
        (if (zp ,b)
            (,fixer ,%name)
            (let* ((,i (1- ,b))
                   ,@(and element-copy
                          `((,e2 (,accessor ,i ,name))))
                   (,e2 (,accessor ,i ,name))
                   (,e1 ,(cond
                           (element-copy
                            `(,element-copy ,e1 ,e2))
                           (element-fixer
                            `(mbe :logic (,element-fixer ,e2)
                                  :exec ,e2))
                           (t
                            e2)))
                   (,%name (,updater ,i ,e1 ,%name)))
              (,copy-rec ,i ,%name ,name))))

      (defthm ,copy-rec-rw
        (implies (and (natp ,b)
                      (,recognizer ,name1))
                 (equal (,copy-rec ,b ,name1 ,name2)
                        (,copy-rec$a ,b ,name1 ,name2)))
        :rule-classes
        ((:rewrite :corollary (implies (and (natp ,b)
                                            (,recognizer ,name1))
                                       (equal (,copy-rec ,b ,name1 ,name2)
                                              (,copy-rec$a (double-rewrite ,b)
                                                           (double-rewrite ,name1)
                                                           (double-rewrite ,name2))))))
        :hints
        (("Goal"
          :induct (,copy-rec ,b ,name1 ,name2)
          :in-theory (enable ,copy-rec$a))
         ("Subgoal *1/2"
          :expand ((,copy-rec$a ,b ,name1 ,name2)))))

      (local
        (in-theory
          (disable ,copy-rec)))

      (defun-inline ,copy (,%name ,name)
        (declare (xargs :stobjs (,%name ,name)
                        :type-prescription :none))
        (let* ((,l ,(if resizable
                        `(,length ,name)
                        default-length))
               (,%name ,(if resizable
                            `(,resizer ,l ,%name)
                            `(,fixer ,%name))))
          (,copy-rec ,l ,%name ,name)))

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

      (defun ,export-acc (,b ,acc ,name)
        (declare (xargs :stobjs ,name
                        :guard (and (natp ,b)
                                    (true-listp ,acc)
                                    (,exportp-rec$a ,acc)
                                    (<= ,b ,(if resizable
                                                `(,length ,name)
                                                default-length)))
                        :verify-guards nil
                        :type-prescription :none))
        (if (zp ,b)
            (mbe :logic (true-list-fix ,acc)
                 :exec ,acc)
            (let* ((,i (1- ,b))
                   (,e (,accessor ,i ,name))
                   (,x ,(cond
                          (element-export
                           `(,element-export ,e))
                          (element-fixer
                           `(mbe :logic (,element-fixer ,e)
                                 :exec ,e))
                          (t
                           e))))
              (,export-acc ,i
                           (cons ,x ,acc)
                           ,name))))

      (defthm ,export-acc-rw
        (equal (,export-acc ,b ,acc ,name)
               (,export-acc$a ,b ,acc ,name))
        :hints
        (("Goal"
          :in-theory (enable ,export-acc$a))))

      (verify-guards ,export-acc
        :hints
        (("Goal"
          :in-theory (enable ,exportp-rec$a))))

      (local
        (in-theory
          (disable ,export-acc)))

      (defun-inline ,export (,name)
        (declare (xargs :stobjs ,name
                        :type-prescription :none))
        (cons ',name$a
              (,export-acc ,(if resizable
                                `(,length ,name)
                                default-length)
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

      (defun ,import-rec (,l ,i ,name)
        (declare (xargs :stobjs ,name
                        :guard (and (,exportp-rec$a ,l)
                                    (natp ,i)
                                    (<= (+ (len ,l) ,i) ,(if resizable
                                                             `(,length ,name)
                                                             default-length)))
                        :verify-guards nil
                        :type-prescription :none))
        (if (atom ,l)
            (,fixer ,name)
            (let* ((,i (mbe :logic (nfix ,i)
                            :exec ,i))
                   (,e ,(cond
                          (element-import
                           `(,element-import (car ,l)))
                          (element-fixer
                           `(mbe :logic (,element-fixer (car ,l))
                                 :exec (car ,l)))
                          (t
                           `(car ,l))))
                   (,name (,updater ,i ,e ,name)))
              (,import-rec (cdr ,l) (1+ ,i) ,name))))

      (defthm ,import-rec-rw
        (implies (and (,exportp-rec$a ,l)
                      (natp ,i)
                      (<= (+ (len ,l) ,i) ,(if resizable
                                               `(,length ,name)
                                               default-length))
                      (,recognizer ,name))
                 (equal (,import-rec ,l ,i ,name)
                        (,import-rec$a ,l ,i ,name)))
        :hints
        (("Goal"
          :in-theory (enable ,import-rec$a
                             ,exportp-rec$a))))

      (verify-guards ,import-rec
        :hints
        (("Goal"
          :in-theory (enable ,exportp-rec$a))))

      (local
        (in-theory
          (disable ,import-rec)))

      (defun-inline ,import (,x ,name)
        (declare (xargs :stobjs ,name
                        :guard (,exportp$a ,x)
                        :verify-guards nil
                        :type-prescription :none))
        (if (mbt (,exportp$a ,x))
            (let* ((,l (cdr ,x))
                   (,name ,(if resizable
                               `(,resizer (len ,l) ,name)
                               `(,fixer ,name))))
              (,import-rec ,l 0 ,name))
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

      (verify-guards ,import$inline
        :hints
        (("Goal"
          :in-theory (enable ,exportp$a))))

      (local
        (in-theory
          (disable ,import))))))


;;;; `DEFVECTOR$ABS-FN'
(defun defvector$abs-fn (form debug)
  (declare (xargs :mode :program
                  :guard (true-listp form)))
  `(with-output
     ,@(and (not debug)
            *constructor-output*)
     (make-event
       (b* (((mv tmp property$abs) (defvector$abs/parse-form ',form state))
            (property$a (cdr (assoc :property$a tmp)))
            (property$c (cdr (assoc :property$c tmp)))

            (name (access vector$abs-property property$abs :name))
            (pkg-witness (access vector$abs-property property$abs :pkg-witness))

            (begin-label (symbolicate$ pkg-witness name "-BEGIN"))
            (end-label (symbolicate$ pkg-witness name "-END"))
            (theory (access vector$abs-property property$abs :theory)))

         `(progn
            (deflabel ,begin-label)

            (encapsulate ()

              ,@(defvector$abs/element-constraints tmp property$c property$a property$abs)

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

              ,@(let ((element-absstobj-info (cdr (assoc :element-absstobj-info tmp))))
                  (and element-absstobj-info
                       `((local
                           (in-theory
                             (enable ,@(strip-cars (cdr element-absstobj-info))))))))

              (local
                (in-theory
                  (enable ,(access vector$a-property property$a :theory)
                          ,(access vector$c-property property$c :theory))))

              (local
                (in-theory
                  (e/d ()
                       (,@(let ((element-recognizer (access vector$a-property property$a :element-recognizer))
                                (element-fixer (access vector$a-property property$a :element-fixer))
                                (element-equiv (access vector$a-property property$a :element-equiv)))
                            (and element-recognizer
                                 element-fixer
                                 element-equiv
                                 (list element-recognizer
                                       element-fixer
                                       element-equiv)))))))

              ,@(defvector$abs/make-corr property$c property$a property$abs)

              ,@(defvector$abs/make-defabsstobj-form tmp property$c property$a property$abs)

              ,@(defvector$abs/make-defuns tmp property$c property$a property$abs))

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


;;;; `DEFVECTOR$ABS'
(defmacro defvector$abs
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
       (length 'nil)
       (resizer 'nil)
       (accessor 'nil)
       (updater 'nil)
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
                   length
                   resizer
                   accessor
                   updater
                   copy
                   export
                   import

                   executable
                   attachable

                   pkg-witness))
  (defvector$abs-fn form debug))
