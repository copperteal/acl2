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

#|
(include-book "../lemmas/vector-a")
(include-book "../lemmas/table-a")
|#

(include-book "std/omaps/core" :dir :system)

(include-book "../utilities/top")
(include-book "copy")


;;;; `MAKE-VECTOR-EXPORT-EVENTS'
(defun make-vector-export-events (vector pkg-witness state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (symbolp vector)
                              ;; (pkg-witness-p pkg-witness)
                              )
                  :verify-guards nil))
  (let* ((%vector (symbolicate$ pkg-witness "%" vector))

         (export (symbolicate$ pkg-witness vector "-EXPORT"))
         (export-begin (symbolicate$ pkg-witness export "-BEGIN"))
         (export-end (symbolicate$ pkg-witness export "-END"))
         (export-theory (symbolicate$ pkg-witness export "-THEORY"))
         (exportp (symbolicate$ pkg-witness export (make-predicate-suffix export)))
         (exportp-rec (symbolicate$ pkg-witness exportp "-REC"))
         (export-acc (symbolicate$ pkg-witness export "-ACC"))
         (import (symbolicate$ pkg-witness vector "-IMPORT"))
         (import-rec (symbolicate$ pkg-witness import "-REC"))

         (world (w state))
         (coupledp (cdr (assoc vector (table-alist 'coupledp world))))
         (coupledp-rec (and coupledp
                            (symbolicate$ coupledp coupledp "-REC")))

         (copy (cdr (assoc vector (table-alist 'copy world))))
         (copy-theory (symbolicate$ copy copy "-THEORY"))

         (stobj$a-property (stobj$a-property vector world))
         (vector$a (access vector$a-property stobj$a-property :name))
         (recognizer$a-aux (symbolicate$ vector$a vector$a "-AUX-P"))
         (vector$a-theory (symbolicate$ vector$a vector$a "-THEORY"))
         (vector$a-aggressive (symbolicate$ vector$a vector$a "-AGGRESSIVE"))
         (vector$a-constraints (symbolicate$ "ATOMIC-STOBJS" vector$a "-CONSTRAINTS"))
         (exportp-constraints (symbolicate$ "ATOMIC-STOBJS" exportp "-CONSTRAINTS"))
         (export-constraints (symbolicate$ "ATOMIC-STOBJS" export "-CONSTRAINTS"))
         (import-constraints (symbolicate$ "ATOMIC-STOBJS" import "-CONSTRAINTS"))
         (recognizer$a (access vector$a-property stobj$a-property :recognizer))
         (creator$a (access vector$a-property stobj$a-property :creator))
         (fixer$a (access vector$a-property stobj$a-property :fixer))
         (equiv$a (access vector$a-property stobj$a-property :equiv))
         (length$a (access vector$a-property stobj$a-property :length))
         (resizer$a (access vector$a-property stobj$a-property :resizer))
         (accessor$a (access vector$a-property stobj$a-property :accessor))
         (updater$a (access vector$a-property stobj$a-property :updater))

         (index (symbolicate$ pkg-witness "I"))
         (resizable (access vector$a-property stobj$a-property :resizable))
         (element (access vector$a-property stobj$a-property :element))
         (%element (symbolicate$ pkg-witness "%" element))
         (element-stobj-property (getpropc element 'acl2::stobj))
         (element-stobj$a-property (stobj$a-property element world))
         (initial-element-name (access vector$a-property stobj$a-property :initial-element))
         (element-creator (access stobj$a-property element-stobj$a-property :creator))
         (initial-element (if element-stobj-property
                              `(,element-creator)
                              initial-element-name))
         (default-length-name (access vector$a-property stobj$a-property :default-length))
         (element-recognizer (access vector$a-property stobj$a-property :element-recognizer))
         (element-fixer (access vector$a-property stobj$a-property :element-fixer))
         (element-equiv (access vector$a-property stobj$a-property :element-equiv))
         (exportp-rec (if element-recognizer
                          exportp-rec
                          'true-listp))

         (absstobj-info (getpropc vector 'acl2::absstobj-info))
         (creator (car (assoc-equal-cadr (access vector$a-property
                                                 stobj$a-property
                                                 :creator)
                                         (cdr absstobj-info))))
         (%creator (symbolicate$ %vector "%" creator))
         (the-vector (symbolicate$ vector "THE-" vector))
         (length (car (assoc-equal-cadr (access vector$a-property
                                                stobj$a-property
                                                :length)
                                        (cdr absstobj-info))))
         (resizer (car (assoc-equal-cadr (access vector$a-property
                                                 stobj$a-property
                                                 :resizer)
                                         (cdr absstobj-info))))
         (accessor (car (assoc-equal-cadr (access vector$a-property
                                                  stobj$a-property
                                                  :accessor)
                                          (cdr absstobj-info))))
         (updater (car (assoc-equal-cadr (access vector$a-property
                                                 stobj$a-property
                                                 :updater)
                                         (cdr absstobj-info))))

         (element-coupledp (cdr (assoc element (table-alist 'coupledp world))))
         (element-export-list (cdr (assoc element (table-alist 'export world))))
         (element-export-p (first element-export-list))
         (element-export (second element-export-list))
         (element-import (third element-export-list))

         ;; Theorem Names
         (element-recognizer-constraints (symbolicate$ "ATOMIC-STOBJS" element-recognizer "-CONSTRAINTS"))
         (element-fixer-constraints (symbolicate$ "ATOMIC-STOBJS" element-fixer "-CONSTRAINTS"))
         (element-equiv-constraints (symbolicate$ "ATOMIC-STOBJS" element-equiv "-CONSTRAINTS"))

         (exportp-tp (symbolicate$ pkg-witness exportp "-TP"))
         (exportp-cr (symbolicate$ pkg-witness exportp "-CR"))

         (export-tp (symbolicate$ pkg-witness export "-TP"))
         (exportp-of-export (symbolicate$ pkg-witness exportp "-OF-" export))
         (export-when-not-recognizer$a (symbolicate$ pkg-witness export "-WHEN-NOT-" recognizer$a))

         (import-tp (symbolicate$ pkg-witness import "-TP"))
         (recognizer$a-of-import (symbolicate$ pkg-witness recognizer$a "-OF-" import))
         (coupledp-constraints (symbolicate$ "ATOMIC-STOBJS" coupledp "-CONSTRAINTS"))
         (coupledp-of-import (symbolicate$ pkg-witness coupledp "-OF-" import))
         (import-when-not-exportp (symbolicate$ pkg-witness import "-WHEN-NOT-" exportp))
         (import-ignores-2 (symbolicate$ pkg-witness import "-IGNORES-2"))
         (length$a-of-import (symbolicate$ pkg-witness length$a "-OF-" import))
         (accessor$a-of-import (symbolicate$ pkg-witness accessor$a "-OF-" import))

         (export-of-import (symbolicate$ pkg-witness export "-OF-" import))
         (import-of-export (symbolicate$ pkg-witness import "-OF-" export))

         (fi-bindings
          (list `(lem-vector$a::element-recognizer ,(or element-recognizer
                                                        `(lambda (element)
                                                           t)))
                `(lem-vector$a::element-fixer ,(or element-fixer
                                                   'identity))
                `(lem-vector$a::element-equiv ,element-equiv)
                `(lem-vector$a::initial-element ,(if element-stobj$a-property
                                                     element-creator
                                                     `(lambda ()
                                                        ,initial-element-name)))
                `(lem-vector$a::element-coupledp ,(or element-coupledp
                                                      `(lambda (element)
                                                         t)))
                `(lem-vector$a::element-export ,(or element-export
                                                    element-fixer
                                                    'identity))
                `(lem-vector$a::element-import ,(cond
                                                  (element-import)
                                                  (element-fixer
                                                   `(lambda (export element)
                                                      (,element-fixer export)))
                                                  (t
                                                   `(lambda (export element)
                                                      export))))
                `(lem-vector$a::default-length (lambda ()
                                                 ,default-length-name))
                `(lem-vector$a::recognizer-aux ,(if element-recognizer
                                                    (if resizable
                                                        recognizer$a
                                                        recognizer$a-aux)
                                                    'true-listp))
                (if resizable
                    `(lem-vector$a::recognizer/resizable ,recognizer$a)
                    `(lem-vector$a::recognizer/fixed ,recognizer$a))
                `(lem-vector$a::creator ,creator$a)
                (if resizable
                    `(lem-vector$a::fixer/resizable ,fixer$a)
                    `(lem-vector$a::fixer/fixed ,fixer$a))
                (if resizable
                    `(lem-vector$a::equiv/resizable ,equiv$a)
                    `(lem-vector$a::equiv/fixed ,equiv$a))
                (if resizable
                    `(lem-vector$a::length/resizable ,length$a)
                    `(lem-vector$a::length/fixed ,length$a))
                (if resizable
                    `(lem-vector$a::resizer/resizable ,resizer$a)
                    `(lem-vector$a::resizer/fixed ,resizer$a))
                (if resizable
                    `(lem-vector$a::accessor/resizable ,accessor$a)
                    `(lem-vector$a::accessor/fixed ,accessor$a))
                (if resizable
                    `(lem-vector$a::updater/resizable ,updater$a)
                    `(lem-vector$a::updater/fixed ,updater$a))))

         (fi-bindings-with-exportp
          (list* `(lem-vector$a::element-export-p ,(or element-export-p
                                                       element-recognizer
                                                       `(lambda ()
                                                          t)))
                 `(lem-vector$a::name (lambda ()
                                        ',vector))
                 `(lem-vector$a::exportp-rec ,exportp-rec)
                 (if resizable
                     `(lem-vector$a::exportp/resizable ,exportp)
                     `(lem-vector$a::exportp/fixed ,exportp))
                 fi-bindings))

         (fi-bindings-with-export
          (list* (if resizable
                     `(lem-vector$a::export-acc/resizable ,export-acc)
                     `(lem-vector$a::export-acc/fixed ,export-acc))
                 (if resizable
                     `(lem-vector$a::export/resizable ,export)
                     `(lem-vector$a::export/fixed ,export))
                 fi-bindings-with-exportp))

         (fi-bindings-with-import
          (list* (if resizable
                     `(lem-vector$a::import-rec/resizable ,import-rec)
                     `(lem-vector$a::import-rec/fixed ,import-rec))
                 (if resizable
                     `(lem-vector$a::import/resizable ,import)
                     `(lem-vector$a::import/fixed ,import))
                 fi-bindings-with-export))

         (fi-bindings-with-coupledp
          (list* (if resizable
                     `(lem-vector$a::coupledp-rec/resizable ,(or coupledp-rec
                                                                 `(lambda (index vector)
                                                                    t)))
                     `(lem-vector$a::coupledp-rec/fixed ,(or coupledp-rec
                                                             `(lambda (index vector)
                                                                t))))
                 (if resizable
                     `(lem-vector$a::coupledp/resizable ,(or coupledp
                                                             `(lambda (vector)
                                                                t)))
                     `(lem-vector$a::coupledp/fixed ,(or coupledp
                                                         `(lambda (vector)
                                                            t))))
                 fi-bindings-with-import)))

    `(progn
       (deflabel ,export-begin)

       (encapsulate ()

         (local
           (deflabel prologue-begin))

         ,@(and element-fixer
                element-recognizer
                (not (eq element-equiv 'equal))
                `((local
                    (defthm ,element-recognizer-constraints
                      (and (booleanp (,element-recognizer ,element))
                           (,element-recognizer ,initial-element))
                      :rule-classes
                      ((:rewrite :corollary
                                 (booleanp (,element-recognizer ,element)))
                       ,@(and (not (equal initial-element initial-element-name))
                              `((:rewrite :corollary
                                          (,element-recognizer ,initial-element)))))))

                  (local
                    (defthm ,element-fixer-constraints
                      (equal (,element-fixer ,element)
                             (if (,element-recognizer ,element)
                                 ,element
                                 ,initial-element))))

                  (local
                    (defthm ,element-equiv-constraints
                      (equal (,element-equiv ,%element ,element)
                             (equal (,element-fixer ,%element)
                                    (,element-fixer ,element)))
                      :hints
                      (("Goal"
                        :in-theory (enable ,element-equiv)))))))

         (local
           (deflabel prologue-end))

         (local
           (include-book "projects/atomic-stobjs/lemmas/vector-a" :dir :system))

         (local
           (table acl2::theory-invariant-table nil nil :clear))

         (local
           (in-theory
             (union-theories (theory 'acl2::ground-zero)
                             (set-difference-theories (current-theory 'prologue-end)
                                                      (current-theory 'prologue-begin)))))

         ,@(and element-recognizer
                `((local
                    (in-theory
                      (disable ,element-recognizer)))))

         (local
           (in-theory
             (disable make-list-ac
                      (:e make-list-ac))))

         ,@(and element-recognizer
                `((local
                    (in-theory
                      (enable (:e ,element-recognizer))))))

         ,@(and element-stobj-property
                `((local
                    (in-theory
                      (enable ,@(strip-cars (cdr (getpropc element 'acl2::absstobj-info))))))))

         (local
           (in-theory
             (enable ,@(strip-cars (cdr (getpropc vector 'acl2::absstobj-info))))))

         (local
           (in-theory
             (enable ,@(strip-cars (cdr (getpropc %vector 'acl2::absstobj-info))))))

         ,@(and coupledp
                `((local
                    (in-theory
                      (enable ,copy-theory)))))

         ,@(and element-stobj-property
                `((local
                    (in-theory
                      (enable ,(symbolicate$ element element "-EXPORT-THEORY"))))))

         (local
           (defthm ,vector$a-constraints
             (and ,@(and (not resizable)
                         element-recognizer
                         `((equal (,recognizer$a-aux ,vector)
                                  (if (consp ,vector)
                                      (if (,element-recognizer (car ,vector))
                                          (,recognizer$a-aux (cdr ,vector))
                                          'nil)
                                      (null ,vector)))))
                  (equal (,creator$a)
                         (make-list-ac ,default-length-name ,initial-element 'nil))
                  (equal (,recognizer$a ,vector)
                         ,(cond
                            ((and (not resizable)
                                  element-recognizer)
                             `(if (equal (len ,vector) ,default-length-name)
                                  (,recognizer$a-aux ,vector)
                                  'nil))
                            ((not resizable)
                             `(if (equal (len ,vector) ,default-length-name)
                                  (true-listp ,vector)
                                  'nil))
                            (element-recognizer
                             `(if (consp ,vector)
                                  (if (,element-recognizer (car ,vector))
                                      (,recognizer$a (cdr ,vector))
                                      'nil)
                                  (null ,vector)))
                            (t
                             `(true-listp ,vector))))
                  (equal (,fixer$a ,vector)
                         (if (,recognizer$a ,vector)
                             ,vector
                             (,creator$a)))
                  (equal (,equiv$a ,%vector ,vector)
                         (equal (,fixer$a ,%vector)
                                (,fixer$a ,vector)))
                  (equal (,length$a ,vector)
                         ,(if resizable
                              `(len (,fixer$a ,vector))
                              default-length-name))
                  (equal (,resizer$a length ,vector)
                         ,(if resizable
                              `((lambda (length ,vector)
                                  (resize-list ,vector length ,initial-element))
                                (nfix length)
                                (,fixer$a ,vector))
                              `(,fixer$a ,vector)))
                  (equal (,accessor$a ,index ,vector)
                         ((lambda (,index ,vector)
                            (if (< ,index ,(if resizable
                                               `(,length$a ,vector)
                                               default-length-name))
                                ,(if element-fixer
                                     `(,element-fixer (nth ,index ,vector))
                                     `(nth ,index ,vector))
                                ,initial-element))
                          (nfix ,index)
                          (,fixer$a ,vector)))
                  (equal (,updater$a ,index ,element ,vector)
                         ((lambda (,index ,element ,vector)
                            (if (< ,index ,(if resizable
                                               `(,length$a ,vector)
                                               default-length-name))
                                (update-nth ,index ,element ,vector)
                                ,vector))
                          (nfix ,index)
                          ,(if element-fixer
                               `(,element-fixer ,element)
                               element)
                          (,fixer$a ,vector))))
             :rule-classes ()
             :hints
             (("Goal"
               :do-not-induct t
               :in-theory (enable ,@(and (not resizable)
                                         element-recognizer
                                         `((:d ,recognizer$a-aux)))
                                  (:d ,recognizer$a)
                                  (:d ,creator$a)
                                  (:d ,fixer$a)
                                  (:d ,equiv$a)
                                  (:d ,length$a)
                                  (:d ,resizer$a)
                                  (:d ,accessor$a)
                                  (:d ,updater$a))
               :use (:functional-instance
                     ,(if resizable
                          'lem-vector$a::vector-constraints/resizable
                          'lem-vector$a::vector-constraints/fixed)
                     ,@fi-bindings)))))

         ,@(and element-recognizer
                `((defun ,exportp-rec (list)
                    (declare (xargs :guard t))
                    (if (consp list)
                        (and (,(or element-export-p
                                   element-recognizer)
                               (car list))
                             (,exportp-rec (cdr list)))
                        (null list)))))

         (defun ,exportp (export)
           (declare (xargs :guard t))
           (and (consp export)
                (equal (car export) ',vector)
                (,exportp-rec (cdr export))
                ,@(and (not resizable)
                       `((= (len (cdr export)) ,default-length-name)))))

         (local
           (defthm ,exportp-constraints
             (and (equal (,exportp-rec list)
                         (if (consp list)
                             (if (,(or element-export-p
                                       element-recognizer)
                                   (car list))
                                 (,exportp-rec (cdr list))
                                 'nil)
                             (null list)))
                  (equal (,exportp export)
                         (if (consp export)
                             (if (equal (car export) ',vector)
                                 ,(if resizable
                                      `(,exportp-rec (cdr export))
                                      `(if (,exportp-rec (cdr export))
                                           (equal (len (cdr export))
                                                  ,default-length-name)
                                           'nil))
                                 'nil)
                             'nil)))
             :rule-classes ()
             :hints
             (("Goal"
               :use (:functional-instance
                     ,(if resizable
                          'lem-vector$a::exportp-constraints/resizable
                          'lem-vector$a::exportp-constraints/fixed)
                     ,@fi-bindings-with-exportp)))))

         (local
           (in-theory
             (disable ,exportp-rec
                      ,exportp)))

         (defthm ,exportp-tp
           (booleanp (,exportp export))
           :rule-classes :type-prescription
           :hints
           (("Goal"
             :by (:functional-instance
                  ,(if resizable
                       'lem-vector$a::exportp/resizable-tp
                       'lem-vector$a::exportp/fixed-tp)
                  ,@fi-bindings-with-exportp))))

         (defthm ,exportp-cr
           (implies (,exportp export)
                    (and (consp export)
                         (true-listp export)))
           :rule-classes :compound-recognizer
           :hints
           (("Goal"
             :by (:functional-instance
                  ,(if resizable
                       'lem-vector$a::exportp/resizable-cr
                       'lem-vector$a::exportp/fixed-cr)
                  ,@fi-bindings-with-exportp))))

         (defun ,export-acc (,index acc ,vector)
           (declare (xargs :stobjs ,vector
                           :guard (and (natp ,index)
                                       (,exportp-rec acc)
                                       (<= ,index ,(if resizable
                                                       `(,length ,vector)
                                                       default-length-name)))
                           :guard-hints
                           (("Goal"
                             :in-theory (enable ,exportp-rec)))))
           (if (zp ,index)
               (mbe :logic (true-list-fix acc)
                    :exec acc)
               ,(if element-export
                    `(let ((,index (1- ,index)))
                       (stobj-let ((,element (,accessor ,index ,vector) ,updater))
                                  (export)
                                  (,element-export ,element)
                         (,export-acc ,index (cons export acc) ,vector)))
                    `(let* ((,index (1- ,index))
                            (,element (,accessor ,index ,vector)))
                       (,export-acc ,index (cons ,element acc) ,vector)))))

         (defun ,export (,vector)
           (declare (xargs :stobjs ,vector))
           (cons ',vector
                 (,export-acc ,(if resizable
                                   `(,length ,vector)
                                   default-length-name)
                              ()
                              ,vector)))

         (local
           (defthm ,export-constraints
             (and (equal (,export-acc ,index acc ,vector)
                         (if (zp ,index)
                             (true-list-fix acc)
                             ((lambda (,index acc ,vector)
                                ((lambda (,element ,index acc ,vector)
                                   ((lambda (export ,vector acc ,index)
                                      (,export-acc ,index (cons export acc)
                                                   ,vector))
                                    (,(or element-export
                                          element-fixer
                                          'identity)
                                      ,element)
                                    ,vector acc ,index))
                                 (,accessor$a ,index ,vector)
                                 ,index acc ,vector))
                              (1- ,index)
                              acc ,vector)))
                  (equal (,export ,vector)
                         (cons ',vector
                               (,export-acc ,(if resizable
                                                 `(,length$a ,vector)
                                                 default-length-name)
                                            'nil
                                            ,vector))))
             :rule-classes ()
             :hints
             (("Goal"
               :use (:functional-instance
                     ,(if resizable
                          'lem-vector$a::export-constraints/resizable
                          'lem-vector$a::export-constraints/fixed)
                     ,@fi-bindings-with-export)))))

         (local
           (in-theory
             (disable ,export-acc
                      ,export)))

         (defthm ,export-tp
           (and (consp (,export ,vector))
                (true-listp (,export ,vector)))
           :rule-classes :type-prescription
           :hints
           (("Goal"
             :by (:functional-instance
                  ,(if resizable
                       'lem-vector$a::export/resizable-tp
                       'lem-vector$a::export/fixed-tp)
                  ,@fi-bindings-with-export))))

         (defthm ,exportp-of-export
           (,exportp (,export ,vector))
           :hints
           (("Goal"
             :by (:functional-instance
                  ,(if resizable
                       'lem-vector$a::exportp/resizable-of-export/resizable
                       'lem-vector$a::exportp/fixed-of-export/fixed)
                  ,@fi-bindings-with-export))))

         (defthm ,export-when-not-recognizer$a
           (implies (not (,recognizer$a ,vector))
                    (equal (,export ,vector)
                           (,export (,creator$a))))
           :rule-classes
           ((:rewrite :corollary
                      (implies (and (syntaxp (not (and (consp ,vector)
                                                       (eq (car ,vector) ',creator$a))))
                                    (not (,recognizer$a ,vector)))
                               (equal (,export ,vector)
                                      (,export (,creator$a))))))
           :hints
           (("Goal"
             :by (:functional-instance
                  ,(if resizable
                       'lem-vector$a::export/resizable-when-not-recognizer/resizable
                       'lem-vector$a::export/fixed-when-not-recognizer/fixed)
                  ,@fi-bindings-with-export))))

         (defun ,import-rec (list ,index ,vector)
           (declare (xargs :stobjs ,vector
                           :guard (and (,exportp-rec list)
                                       (natp ,index)
                                       (<= (+ (len list) ,index) ,(if resizable
                                                                      `(,length ,vector)
                                                                      default-length-name)))
                           :guard-hints
                           (("Goal"
                             :in-theory (enable ,exportp-rec
                                                ,vector$a-theory)))))
           (if (consp list)
               ,(if element-import
                    `(stobj-let ((,element (,accessor ,index ,vector) ,updater))
                                (,element)
                                (,element-import (car list) ,element)
                       (,import-rec (cdr list)
                                    (1+ (mbe :logic (nfix ,index)
                                             :exec ,index))
                                    ,vector))
                    `(let ((,vector (,updater ,index (car list) ,vector)))
                       (,import-rec (cdr list)
                                    (1+ (mbe :logic (nfix ,index)
                                             :exec ,index))
                                    ,vector)))
               (,the-vector ,vector)))

         (defun ,import (export ,vector)
           (declare (xargs :stobjs ,vector
                           :guard (,exportp export)
                           :guard-hints
                           (("Goal"
                             :in-theory (enable ,exportp
                                                ,vector$a-theory)))))
           (if (mbt (,exportp export))
               (let* ((list (cdr export))
                      ,@(and resizable
                             `((,vector (,resizer (len list) ,vector))))
                      (,vector (,import-rec list 0 ,vector)))
                 ,vector)
               (with-local-stobj ,%vector
                 (mv-let (,vector ,%vector)
                         (swap-stobjs ,vector ,%vector)
                   ,vector)
                 ,%creator)))

         (local
           (defthm ,import-constraints
             (and (equal (,import-rec list ,index ,vector)
                         (if (consp list)
                             ((lambda (,index list ,vector)
                                ((lambda (,element ,index ,vector list)
                                   ((lambda (,element list ,vector ,index)
                                      ((lambda (,vector ,index list)
                                         (,import-rec (cdr list)
                                                      (1+ ,index)
                                                      ,vector))
                                       (,updater$a ,index ,element ,vector)
                                       ,index list))
                                    (,(cond
                                        (element-import)
                                        (element-fixer
                                         `(lambda (export element)
                                            (declare (ignorable element))
                                            (,element-fixer export)))
                                        (t
                                         `(lambda (export element)
                                            (declare (ignorable element))
                                            export)))
                                      (car list) ,element)
                                    list ,vector ,index))
                                 (,accessor$a ,index ,vector)
                                 ,index ,vector list))
                              (nfix ,index)
                              list ,vector)
                             (,fixer$a ,vector)))
                  (equal (,import export ,vector)
                         (if (,exportp export)
                             (,import-rec (cdr export)
                                          0
                                          ,(if resizable
                                               `(,resizer$a (len (cdr export)) ,vector)
                                               vector))
                             (,creator))))
             :rule-classes ()
             :hints
             (("Goal"
               :do-not-induct t
               :in-theory (enable ,vector$a-theory
                                  ,vector$a-aggressive)
               :use (:functional-instance
                     ,(if resizable
                          'lem-vector$a::import-constraints/resizable
                          'lem-vector$a::import-constraints/fixed)
                     ,@fi-bindings-with-import)))))

         (local
           (in-theory
             (disable ,import-rec
                      ,import)))

         (defthm ,import-tp
           (true-listp (,import export ,vector))
           :rule-classes :type-prescription
           :hints
           (("Goal"
             :by (:functional-instance
                  ,(if resizable
                       'lem-vector$a::import/resizable-tp
                       'lem-vector$a::import/fixed-tp)
                  ,@fi-bindings-with-import))))

         (defthm ,recognizer$a-of-import
           (,recognizer$a (,import export ,vector))
           :hints
           (("Goal"
             :by (:functional-instance
                  ,(if resizable
                       'lem-vector$a::recognizer/resizable-of-import/resizable
                       'lem-vector$a::recognizer/fixed-of-import/fixed)
                  ,@fi-bindings-with-import))))

         ,@(and coupledp
                `((local
                    (defthm ,coupledp-constraints
                      (and (equal (,coupledp-rec ,index ,vector)
                                  (if (zp ,index)
                                      (zp ,index)
                                      ((lambda (,index ,vector)
                                         (if (,element-coupledp (,accessor$a ,index ,vector))
                                             (,coupledp-rec ,index ,vector)
                                             'nil))
                                       (1- ,index)
                                       ,vector)))
                           (equal (,coupledp ,vector)
                                  (,coupledp-rec ,(if resizable
                                                      `(,length$a ,vector)
                                                      default-length-name)
                                                 ,vector)))
                      :rule-classes ()
                      :hints
                      (("Goal"
                        :do-not-induct t
                        :in-theory (enable ,coupledp
                                           ,coupledp-rec)
                        :use (:functional-instance
                              ,(if resizable
                                   'lem-vector$a::coupledp-constraints/resizable
                                   'lem-vector$a::coupledp-constraints/fixed)
                              ,@fi-bindings-with-coupledp)))))

                  (defthm ,coupledp-of-import
                    (,coupledp (,import export ,vector))
                    :hints
                    (("Goal"
                      :by (:functional-instance
                           ,(if resizable
                                'lem-vector$a::coupledp/resizable-of-import/resizable
                                'lem-vector$a::coupledp/fixed-of-import/fixed)
                           ,@fi-bindings-with-coupledp))))))

         (defthm ,import-when-not-exportp
           (implies (not (,exportp export))
                    (equal (,import export ,vector)
                           (,creator$a)))
           :hints
           (("Goal"
             :by (:functional-instance
                  ,(if resizable
                       'lem-vector$a::import/resizable-when-not-exportp/resizable
                       'lem-vector$a::import/fixed-when-not-exportp/fixed)
                  ,@fi-bindings-with-import))))

         (defthm ,import-ignores-2
           (equal (,import export ,vector)
                  (,import export (,creator$a)))
           :rule-classes
           ((:rewrite :corollary
                      (implies (syntaxp (not (and (consp ,vector)
                                                  (eq (car ,vector) ',creator$a))))
                               (equal (,import export ,vector)
                                      (,import export (,creator$a))))))
           :hints
           (("Goal"
             :by (:functional-instance
                  ,(if resizable
                       'lem-vector$a::import/resizable-ignores-2
                       'lem-vector$a::import/fixed-ignores-2)
                  ,@fi-bindings-with-import))))

         ,@(and resizable
                `((defthm ,length$a-of-import
                    (equal (,length$a (,import export ,vector))
                           (if (,exportp export)
                               (1- (len export))
                               ,default-length-name))
                    :rule-classes
                    ((:rewrite :corollary
                               (equal (,length$a (,import export ,vector))
                                      (if (,exportp export)
                                          (1- (len (double-rewrite export)))
                                          ,default-length-name))))
                    :hints
                    (("Goal"
                      :by (:functional-instance
                           lem-vector$a::length/resizable-of-import/resizable
                           ,@fi-bindings-with-import))))))

         (defthm ,accessor$a-of-import
           (equal (,accessor$a ,index (,import export ,vector))
                  (if (and (,exportp export)
                           ,(if resizable
                                `(< (1+ (nfix ,index)) (len export))
                                `(< (nfix ,index) ,default-length-name)))
                      ,@(cond
                          (element-import
                           `((,element-import (nth (1+ (nfix ,index)) export)
                                              (,element-creator))
                             (,element-creator)))
                          (element-fixer
                           `((,element-fixer (nth (1+ (nfix ,index)) export))
                             ,initial-element-name))
                          (t
                           `((nth (1+ (nfix ,index)) export)
                             ,initial-element-name)))))
           :rule-classes
           ((:rewrite :corollary
                      (equal (,accessor$a ,index (,import export vector))
                             (if (and (,exportp export)
                                      ,(if resizable
                                           `(< (1+ (nfix ,index)) (len (double-rewrite export)))
                                           `(< (nfix ,index) ,default-length-name)))
                                 ,@(cond
                                     (element-import
                                      `((,element-import (nth (1+ (nfix ,index)) (double-rewrite export))
                                                         (,element-creator))
                                        (,element-creator)))
                                     (element-fixer
                                      `((,element-fixer (nth (1+ (nfix ,index)) (double-rewrite export)))
                                        ,initial-element-name))
                                     (t
                                      `((nth (1+ (nfix ,index)) (double-rewrite export))
                                        ,initial-element-name)))))))
           :hints
           (("Goal"
             :by (:functional-instance
                  ,(if resizable
                       'lem-vector$a::accessor/resizable-of-import/resizable
                       'lem-vector$a::accessor/fixed-of-import/fixed)
                  ,@fi-bindings-with-import))))

         ;; Composition Theorems
         (defthm ,export-of-import
           (implies (,exportp export)
                    (equal (,export (,import export ,vector))
                           export))
           :hints
           (("Goal"
             :by (:functional-instance
                  ,(if resizable
                       'lem-vector$a::export/resizable-of-import/resizable
                       'lem-vector$a::export/fixed-of-import/fixed)
                  ,@fi-bindings-with-import))))

         (defthm ,import-of-export
           ;; TODO: Remove hypothesis and rewrite to copy of `%VECTOR'
           ,(if coupledp
                `(implies (,coupledp ,%vector)
                          (equal (,import (,export ,%vector) ,vector)
                                 (,fixer$a ,%vector)))
                `(equal (,import (,export ,%vector) ,vector)
                        (,fixer$a ,%vector)))
           :rule-classes
           ((:rewrite :corollary
                      ,(if coupledp
                           `(implies (,coupledp ,%vector)
                                     (equal (,import (,export ,%vector) ,vector)
                                            (,fixer$a (double-rewrite ,%vector))))
                           `(equal (,import (,export ,%vector) ,vector)
                                   (,fixer$a (double-rewrite ,%vector))))))
           :hints
           (("Goal"
             :by (:functional-instance
                  ,(if resizable
                       'lem-vector$a::import/resizable-of-export/resizable
                       'lem-vector$a::import/fixed-of-export/fixed)
                  ,@fi-bindings-with-coupledp)))))

       (deflabel ,export-end)

       (table export ',vector ',(list exportp
                                      export
                                      import))

       (deftheory-static ,export-theory
         (set-difference-theories
          (set-difference-theories (current-theory ',export-end)
                                   (current-theory ',export-begin))
          '(,@(and element-recognizer
                   `(,exportp-rec))
            ,exportp
            ,export-acc
            ,export
            ,import-rec
            ,import)))

       (in-theory
         (union-theories (current-theory ',export-begin)
                         (theory ',export-theory))))))


;;;; `MAKE-TABLE-EXPORT-EVENTS'
(defun make-table-export-events (table pkg-witness state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (symbolp table)
                              ;; (pkg-witness-p pkg-witness)
                              )
                  :verify-guards nil))
  (let* ((%table (symbolicate$ pkg-witness "%" table))
         (contents (symbolicate$ table table "-CONTENTS"))
         (set (symbolicate$ pkg-witness "SET"))
         (%set (symbolicate$ pkg-witness "%SET"))

         (export (symbolicate$ pkg-witness table "-EXPORT"))
         (export-begin (symbolicate$ pkg-witness export "-BEGIN"))
         (export-end (symbolicate$ pkg-witness export "-END"))
         (export-theory (symbolicate$ pkg-witness export "-THEORY"))
         (exportp (symbolicate$ pkg-witness export (make-predicate-suffix export)))
         (exportp-rec (symbolicate$ pkg-witness exportp "-REC"))
         (export-acc (symbolicate$ pkg-witness export "-ACC"))
         (import (symbolicate$ pkg-witness table "-IMPORT"))
         (import-rec (symbolicate$ pkg-witness import "-REC"))

         (world (w state))
         (coupledp (cdr (assoc table (table-alist 'coupledp world))))
         (coupledp-rec (symbolicate$ coupledp coupledp "-REC"))

         (copy (cdr (assoc table (table-alist 'copy world))))
         (copy-theory (symbolicate$ copy copy "-THEORY"))

         (stobj$a-property (stobj$a-property table world))
         (table$a (access table$a-property stobj$a-property :name))
         (table$a-theory (symbolicate$ table$a table$a "-THEORY"))
         (table$a-aggressive (symbolicate$ table$a table$a "-AGGRESSIVE"))
         (recognizer$a (access table$a-property stobj$a-property :recognizer))
         (creator$a (access table$a-property stobj$a-property :creator))
         (fixer$a (access table$a-property stobj$a-property :fixer))
         (equiv$a (access table$a-property stobj$a-property :equiv))
         (accessor$a (access table$a-property stobj$a-property :accessor))
         (updater$a (access table$a-property stobj$a-property :updater))
         (boundp$a (access table$a-property stobj$a-property :boundp))
         (getp$a (access table$a-property stobj$a-property :getp))
         (remover$a (access table$a-property stobj$a-property :remover))
         (count$a (access table$a-property stobj$a-property :count))
         (clear$a (access table$a-property stobj$a-property :clear))
         (init$a (access table$a-property stobj$a-property :init))
         (keys$a (first (access table$a-property stobj$a-property :keys)))
         (keys$a-set (second (access table$a-property stobj$a-property :keys)))
         (keys$ap (third (access table$a-property stobj$a-property :keys)))
         (keys$a-fix (fourth (access table$a-property stobj$a-property :keys)))
         (keys$a-equiv (fifth (access table$a-property stobj$a-property :keys)))

         (contents$a (symbolicate$ table$a table$a "-CONTENTS"))
         (contents-recognizer$a (symbolicate$ table$a contents$a "-P"))
         (contents-creator$a (symbolicate$ table$a "CREATE-" contents$a))
         (contents-fixer$a (symbolicate$ table$a contents$a "-FIX"))
         (contents-accessor$a (symbolicate$ table$a contents$a "-GET"))
         (contents-updater$a (symbolicate$ table$a contents$a "-PUT"))
         (contents-boundp$a (symbolicate$ table$a contents$a "-BNDP"))
         (contents-getp$a (symbolicate$ table$a contents$a "-GETP"))
         (contents-remover$a (symbolicate$ table$a contents$a "-REM"))
         (contents-count$a (symbolicate$ table$a contents$a "-CNT"))
         (contents-clear$a (symbolicate$ table$a contents$a "-CLR"))
         (contents-init$a (symbolicate$ table$a contents$a "-INIT"))

         (key (access table$a-property stobj$a-property :key))
         (%key (symbolicate$ key "%" key))
         (key-recognizer (access table$a-property stobj$a-property :key-recognizer))
         (default-key-name (access table$a-property stobj$a-property :default-key))
         (key-fixer (access table$a-property stobj$a-property :key-fixer))
         (key-equiv (access table$a-property stobj$a-property :key-equiv))

         (val (access table$a-property stobj$a-property :val))
         (%val (symbolicate$ val "%" val))
         (val-stobj-property (getpropc val 'acl2::stobj))
         (val-stobj$a-property (stobj$a-property val world))
         (val-creator (access stobj$a-property val-stobj$a-property :creator))
         (val-recognizer (access table$a-property stobj$a-property :val-recognizer))
         (default-val-name (access table$a-property stobj$a-property :default-val))
         (default-val (if val-stobj-property
                          `(,val-creator)
                          default-val-name))
         (val-fixer (access table$a-property stobj$a-property :val-fixer))
         (val-equiv (access table$a-property stobj$a-property :val-equiv))
         (exportp-rec (if (or key-recognizer
                              val-recognizer)
                          exportp-rec
                          'omap::mapp))

         (absstobj-info (getpropc table 'acl2::absstobj-info))
         (creator (car (assoc-equal-cadr (access table$a-property
                                                 stobj$a-property
                                                 :creator)
                                         (cdr absstobj-info))))
         (%creator (symbolicate$ %table "%" creator))
         (the-table (symbolicate$ table "THE-" table))
         (accessor (car (assoc-equal-cadr (access table$a-property
                                                  stobj$a-property
                                                  :accessor)
                                          (cdr absstobj-info))))
         (updater (car (assoc-equal-cadr (access table$a-property
                                                 stobj$a-property
                                                 :updater)
                                         (cdr absstobj-info))))
         (init (car (assoc-equal-cadr (access table$a-property
                                              stobj$a-property
                                              :init)
                                      (cdr absstobj-info))))
         (keys (car (assoc-equal-cadr (first (access table$a-property
                                                     stobj$a-property
                                                     :keys))
                                      (cdr absstobj-info))))
         (keys-set (car (assoc-equal-cadr (second (access table$a-property
                                                          stobj$a-property
                                                          :keys))
                                          (cdr absstobj-info))))

         (val-coupledp (cdr (assoc val (table-alist 'coupledp world))))
         (val-export-list (cdr (assoc val (table-alist 'export world))))
         (val-export-p (first val-export-list))
         (val-export (second val-export-list))
         (val-import (third val-export-list))

         ;; Theorem Names
         (key-recognizer-constraints (symbolicate$ "ATOMIC-STOBJS" key-recognizer "-CONSTRAINT-1"))
         (key-fixer-constraints (symbolicate$ "ATOMIC-STOBJS" key-fixer "-CONSTRAINT-1"))
         (key-equiv-constraints (symbolicate$ "ATOMIC-STOBJS" key-equiv "-CONSTRAINT-1"))

         (val-recognizer-constraints (symbolicate$ "ATOMIC-STOBJS" val-recognizer "-CONSTRAINT-2"))
         (val-fixer-constraints (symbolicate$ "ATOMIC-STOBJS" val-fixer "-CONSTRAINT-2"))
         (val-equiv-constraints (symbolicate$ "ATOMIC-STOBJS" val-equiv "-CONSTRAINT-2"))

         (table$a-constraints/unique (symbolicate$ "ATOMIC-STOBJS" table$a "-CONSTRAINTS/UNIQUE"))
         (table$a-constraints/copyable (symbolicate$ "ATOMIC-STOBJS" table$a "-CONSTRAINTS/COPYABLE"))

         (exportp-constraints (symbolicate$ "ATOMIC-STOBJS" exportp "-CONSTRAINTS"))
         (exportp-rec-tp (symbolicate$ "ATOMIC-STOBJS" exportp-rec "-TP"))
         (exportp-rec-cr (symbolicate$ "ATOMIC-STOBJS" exportp-rec "-CR"))
         (exportp-tp (symbolicate$ pkg-witness exportp "-TP"))
         (exportp-cr (symbolicate$ pkg-witness exportp "-CR"))
         (mapp-when-exportp-rec (symbolicate$ "ATOMIC-STOBJS" "MAPP-WHEN-" exportp-rec))
         (key-recognizer-head-when-exportp-rec (symbolicate$ "ATOMIC-STOBJS" key-recognizer "-HEAD-WHEN-" exportp-rec "-1"))
         (val-export-p-head-when-exportp-rec (symbolicate$ "ATOMIC-STOBJS"
                                                           (or val-export-p
                                                               val-recognizer)
                                                           "-HEAD-WHEN-"
                                                           exportp-rec
                                                           "-2"))
         (exportp-rec-of-tail (symbolicate$ "ATOMIC-STOBJS" exportp-rec "-OF-TAIL"))
         (exportp-rec-of-update (symbolicate$ "ATOMIC-STOBJS" exportp-rec "-OF-UPDATE"))
         (keysp-of-keys-when-exportp-rec (symbolicate$ "ATOMIC-STOBJS" keys$ap "-OF-KEYS-WHEN-" exportp-rec))

         (export-constraints (symbolicate$ "ATOMIC-STOBJS" export "-CONSTRAINTS"))
         (export-tp (symbolicate$ pkg-witness export "-TP"))
         (exportp-of-export (symbolicate$ pkg-witness exportp "-OF-" export))
         (export-when-not-recognizer$a (symbolicate$ pkg-witness export "-WHEN-NOT-" recognizer$a))

         (import-constraints (symbolicate$ "ATOMIC-STOBJS" import "-CONSTRAINTS"))
         (import-tp (symbolicate$ pkg-witness import "-TP"))
         (recognizer$a-of-import (symbolicate$ pkg-witness recognizer$a "-OF-" import))
         (coupledp-of-import (symbolicate$ pkg-witness coupledp "-OF-" import))
         (import-when-not-exportp (symbolicate$ pkg-witness import "-WHEN-NOT-" exportp))
         (import-ignores-2 (symbolicate$ pkg-witness import "-IGNORES-2"))
         (keys$a-of-import (symbolicate$ pkg-witness keys$a "-OF-" import))
         (boundp$a-of-import (symbolicate$ pkg-witness boundp$a "-OF-" import))
         (accessor$a-of-import (symbolicate$ pkg-witness accessor$a "-OF-" import))
         (count$a-of-import (symbolicate$ pkg-witness count$a "-OF-" import))

         (export-of-import (symbolicate$ pkg-witness export "-OF-" import))
         (import-of-export (symbolicate$ pkg-witness import "-OF-" export))

         (fi-bindings
          (list `(lem-table$a::key-recognizer ,(or key-recognizer
                                                   `(lambda (key)
                                                      t)))
                `(lem-table$a::default-key (lambda ()
                                             ,default-key-name))
                `(lem-table$a::key-fixer ,(or key-fixer
                                              'identity))
                `(lem-table$a::key-equiv ,(or key-equiv
                                              'equal))

                `(lem-table$a::val-recognizer ,(or val-recognizer
                                                   `(lambda (val)
                                                      t)))
                `(lem-table$a::default-val ,(if val-stobj$a-property
                                                val-creator
                                                `(lambda ()
                                                   ,default-val-name)))
                `(lem-table$a::val-fixer ,(or val-fixer
                                              'identity))
                `(lem-table$a::val-equiv ,val-equiv)

                `(lem-table$a::val-coupledp ,(or val-coupledp
                                                 `(lambda (val)
                                                    t)))

                `(lem-table$a::keysp ,keys$ap)
                `(lem-table$a::keys-fix ,keys$a-fix)
                `(lem-table$a::keys-equiv ,keys$a-equiv)
                `(lem-table$a::recognizer/unique ,contents-recognizer$a)
                `(lem-table$a::creator/unique ,contents-creator$a)
                `(lem-table$a::fixer/unique ,contents-fixer$a)
                `(lem-table$a::equiv/unique (lambda (%c c)
                                              (equal (,contents-fixer$a %c)
                                                     (,contents-fixer$a c))))
                `(lem-table$a::accessor/unique ,contents-accessor$a)
                `(lem-table$a::updater/unique ,contents-updater$a)
                `(lem-table$a::boundp/unique ,contents-boundp$a)
                `(lem-table$a::getp/unique ,contents-getp$a)
                `(lem-table$a::remover/unique ,contents-remover$a)
                `(lem-table$a::count/unique ,contents-count$a)
                `(lem-table$a::clear/unique ,contents-clear$a)
                `(lem-table$a::init/unique ,contents-init$a)

                `(lem-table$a::recognizer/copyable ,recognizer$a)
                `(lem-table$a::creator/copyable ,creator$a)
                `(lem-table$a::fixer/copyable ,fixer$a)
                `(lem-table$a::equiv/copyable ,equiv$a)
                `(lem-table$a::accessor/copyable ,accessor$a)
                `(lem-table$a::updater/copyable ,updater$a)
                `(lem-table$a::boundp/copyable ,boundp$a)
                `(lem-table$a::getp/copyable ,getp$a)
                `(lem-table$a::remover/copyable ,remover$a)
                `(lem-table$a::count/copyable ,count$a)
                `(lem-table$a::clear/copyable ,clear$a)
                `(lem-table$a::init/copyable ,init$a)
                `(lem-table$a::keys ,keys$a)
                `(lem-table$a::keys-set ,keys$a-set)))

         (fi-bindings-post-exportp
          (list* `(lem-table$a::val-export-p ,(or val-export-p
                                                  val-recognizer
                                                  `(lambda (val)
                                                     t)))
                 `(lem-table$a::val-export ,(or val-export
                                                val-fixer
                                                'identity))
                 `(lem-table$a::val-import ,(cond
                                              (val-import)
                                              (val-fixer
                                               `(lambda (export val)
                                                  (,val-fixer export)))
                                              (t
                                               `(lambda (export val)
                                                  export))))
                 `(lem-table$a::name (lambda ()
                                       ',table))
                 `(lem-table$a::exportp-rec ,exportp-rec)
                 `(lem-table$a::exportp ,exportp)
                 fi-bindings))

         (fi-bindings-post-export
          (list* `(lem-table$a::export-acc ,export-acc)
                 `(lem-table$a::export ,export)
                 fi-bindings-post-exportp))

         (fi-bindings-post-import
          (list* `(lem-table$a::coupledp-rec ,coupledp-rec)
                 `(lem-table$a::coupledp ,coupledp)

                 `(lem-table$a::import-rec ,import-rec)
                 `(lem-table$a::import ,import)

                 fi-bindings-post-export)))

    `(progn
       (deflabel ,export-begin)

       (encapsulate ()

         (local
           (deflabel prologue-begin))

         ,@(and key-fixer
                key-recognizer
                (not (eq key-equiv 'equal))
                `((local
                    (defthm ,key-recognizer-constraints
                      (and (booleanp (,key-recognizer ,key))
                           (,key-recognizer ,default-key-name))
                      :rule-classes
                      ((:rewrite :corollary
                                 (booleanp (,key-recognizer ,key))))))

                  (local
                    (defthm ,key-fixer-constraints
                      (equal (,key-fixer ,key)
                             (if (,key-recognizer ,key)
                                 ,key
                                 ,default-key-name))))

                  (local
                    (defthm ,key-equiv-constraints
                      (equal (,key-equiv ,%key ,key)
                             (equal (,key-fixer ,%key)
                                    (,key-fixer ,key)))
                      :hints
                      (("Goal"
                        :in-theory (enable ,key-equiv)))))))

         ,@(and val-fixer
                val-recognizer
                (not (eq val-equiv 'equal))
                `((local
                    (defthm ,val-recognizer-constraints
                      (and (booleanp (,val-recognizer ,val))
                           (,val-recognizer ,default-val))
                      :rule-classes
                      ((:rewrite :corollary
                                 (booleanp (,val-recognizer ,val)))
                       ,@(and (not (equal default-val default-val-name))
                              `((:rewrite :corollary
                                          (,val-recognizer ,default-val)))))
                      :hints
                      (("Goal"
                        :in-theory (enable ,val-equiv)))))

                  (local
                    (defthm ,val-fixer-constraints
                      (equal (,val-fixer ,val)
                             (if (,val-recognizer ,val)
                                 ,val
                                 ,default-val))))

                  (local
                    (defthm ,val-equiv-constraints
                      (equal (,val-equiv ,%val ,val)
                             (equal (,val-fixer ,%val)
                                    (,val-fixer ,val)))
                      :hints
                      (("Goal"
                        :in-theory (enable ,val-equiv)))))))

         (local
           (deflabel prologue-end))

         (local
           (include-book "projects/atomic-stobjs/lemmas/table-a" :dir :system))

         (local
           (table acl2::theory-invariant-table nil nil :clear))

         (local
           (in-theory
             (union-theories (theory 'acl2::ground-zero)
                             (set-difference-theories (current-theory 'prologue-end)
                                                      (current-theory 'prologue-begin)))))

         ,@(and key-recognizer
                `((local
                    (in-theory
                      (disable ,key-recognizer)))))

         ,@(and (not val-stobj-property)
                val-recognizer
                `((local
                    (in-theory
                      (disable ,val-recognizer)))))

         (local
           (in-theory
             (e/d ((:e set::emptyp)
                   set::never-in-empty
                   set::setp-type
                   set::sets-are-true-lists-compound-recognizer
                   (:e omap::emptyp)
                   omap::mfix-when-mapp
                   omap::mapp-non-nil-implies-not-emptyp
                   (:e set::cardinality))
                  (mv-nth))))

         ,@(and key-recognizer
                `((local
                    (in-theory
                      (enable (:e ,key-recognizer))))))

         ,@(and val-recognizer
                `((local
                    (in-theory
                      (enable (:e ,val-recognizer))))))

         ,@(and val-stobj-property
                `((local
                    (in-theory
                      (enable ,@(strip-cars (cdr (getpropc val 'acl2::absstobj-info))))))))

         (local
           (in-theory
             (enable ,@(strip-cars (cdr (getpropc table 'acl2::absstobj-info))))))

         (local
           (in-theory
             (enable ,@(strip-cars (cdr (getpropc %table 'acl2::absstobj-info))))))

         ,@(and coupledp
                `((local
                    (in-theory
                      (enable ,copy-theory)))))

         ,@(and val-stobj-property
                `((local
                    (in-theory
                      (enable ,(symbolicate$ val val "-EXPORT-THEORY"))))))

         (local
           (defthm ,table$a-constraints/unique
             (and (equal (,contents-recognizer$a ,contents)
                         (if (consp ,contents)
                             (if (consp (car ,contents))
                                 ,(cond
                                    ((and key-recognizer
                                          val-recognizer)
                                     `(if (,key-recognizer (car (car ,contents)))
                                          (if (,val-recognizer (cdr (car ,contents)))
                                              (if (null (cdr ,contents))
                                                  (null (cdr ,contents))
                                                  (if (consp (cdr ,contents))
                                                      (if (consp (car (cdr ,contents)))
                                                          (if (<< (car (car ,contents))
                                                                  (car (car (cdr ,contents))))
                                                              (,contents-recognizer$a (cdr ,contents))
                                                              nil)
                                                          nil)
                                                      nil))
                                              nil)
                                          nil))
                                    (key-recognizer
                                     `(if (,key-recognizer (car (car ,contents)))
                                          (if (null (cdr ,contents))
                                              (null (cdr ,contents))
                                              (if (consp (cdr ,contents))
                                                  (if (consp (car (cdr ,contents)))
                                                      (if (<< (car (car ,contents))
                                                              (car (car (cdr ,contents))))
                                                          (,contents-recognizer$a (cdr ,contents))
                                                          nil)
                                                      nil)
                                                  nil))
                                          nil))
                                    (val-recognizer
                                     `(if (,val-recognizer (cdr (car ,contents)))
                                          (if (null (cdr ,contents))
                                              (null (cdr ,contents))
                                              (if (consp (cdr ,contents))
                                                  (if (consp (car (cdr ,contents)))
                                                      (if (<< (car (car ,contents))
                                                              (car (car (cdr ,contents))))
                                                          (,contents-recognizer$a (cdr ,contents))
                                                          nil)
                                                      nil)
                                                  nil))
                                          nil))
                                    (t
                                     `(if (null (cdr ,contents))
                                          (null (cdr ,contents))
                                          (if (consp (cdr ,contents))
                                              (if (consp (car (cdr ,contents)))
                                                  (if (<< (car (car ,contents))
                                                          (car (car (cdr ,contents))))
                                                      (,contents-recognizer$a (cdr ,contents))
                                                      nil)
                                                  nil)
                                              nil))))
                                 nil)
                             (null ,contents)))
                  (equal (,contents-creator$a)
                         nil)
                  (equal (,contents-fixer$a ,contents)
                         (if (,contents-recognizer$a ,contents)
                             ,contents
                             (,contents-creator$a)))
                  (equal (,contents-accessor$a ,key ,contents)
                         ((lambda (,key ,contents)
                            (if (if (endp ,contents)
                                    (endp ,contents)
                                    (<< ,key (car (car ,contents))))
                                ,default-val
                                (if (equal ,key (car (car ,contents)))
                                    ,(if val-fixer
                                         `(,val-fixer (cdr (car ,contents)))
                                         `(cdr (car ,contents)))
                                    (,contents-accessor$a ,key (cdr ,contents)))))
                          ,(if key-fixer
                               `(,key-fixer ,key)
                               key)
                          (,contents-fixer$a ,contents)))
                  (equal (,contents-updater$a ,key ,val ,contents)
                         ((lambda (,key ,val ,contents)
                            (if (endp ,contents)
                                (cons (cons ,key ,val) nil)
                                (if (<< ,key (car (car ,contents)))
                                    (cons (cons ,key ,val) ,contents)
                                    (if (equal ,key (car (car ,contents)))
                                        (cons (cons ,key ,val) (cdr ,contents))
                                        (cons (car ,contents)
                                              (,contents-updater$a ,key ,val (cdr ,contents)))))))
                          ,(if key-fixer
                               `(,key-fixer ,key)
                               key)
                          ,(if val-fixer
                               `(,val-fixer ,val)
                               val)
                          (,contents-fixer$a ,contents)))
                  (equal (,contents-boundp$a ,key ,contents)
                         ((lambda (,key ,contents)
                            (if (if (endp ,contents)
                                    (endp ,contents)
                                    (<< ,key (car (car ,contents))))
                                nil
                                (if (equal ,key (car (car ,contents)))
                                    t
                                    (,contents-boundp$a ,key (cdr ,contents)))))
                          ,(if key-fixer
                               `(,key-fixer ,key)
                               key)
                          (,contents-fixer$a ,contents)))
                  (equal (,contents-getp$a ,key ,contents)
                         ((lambda (,key ,contents)
                            (cons (,contents-accessor$a ,key ,contents)
                                  (cons (,contents-boundp$a ,key ,contents)
                                        nil)))
                          ,(if key-fixer
                               `(,key-fixer ,key)
                               key)
                          (,contents-fixer$a ,contents)))
                  (equal (,contents-remover$a ,key ,contents)
                         ((lambda (,key ,contents)
                            (if (endp ,contents)
                                nil
                                (if (<< ,key (car (car ,contents)))
                                    ,contents
                                    (if (equal ,key (car (car ,contents)))
                                        (cdr ,contents)
                                        (cons (car ,contents)
                                              (,contents-remover$a ,key (cdr ,contents)))))))
                          ,(if key-fixer
                               `(,key-fixer ,key)
                               key)
                          (,contents-fixer$a ,contents)))
                  (equal (,contents-count$a ,contents)
                         ((lambda (,contents)
                            (if (consp ,contents)
                                (1+ (,contents-count$a (cdr ,contents)))
                                0))
                          (,contents-fixer$a ,contents)))
                  (equal (,contents-clear$a ,contents)
                         (,contents-creator$a))
                  (equal (,contents-init$a ht-size rehash-size rehash-threshold ,contents)
                         (,contents-creator$a)))
             :rule-classes ()
             :hints
             (("Goal"
               :do-not-induct t
               :in-theory (enable (:d ,contents-recognizer$a)
                                  (:d ,contents-creator$a)
                                  (:d ,contents-fixer$a)
                                  (:d ,equiv$a)
                                  (:d ,contents-accessor$a)
                                  (:d ,contents-updater$a)
                                  (:d ,contents-boundp$a)
                                  (:d ,contents-getp$a)
                                  (:d ,contents-remover$a)
                                  (:d ,contents-count$a)
                                  (:d ,contents-clear$a)
                                  (:d ,contents-init$a))
               :use (:instance (:functional-instance
                                lem-table$a::table-constraints/unique
                                ,@fi-bindings)
                               (lem-table$a::table ,contents)
                               (lem-table$a::key ,key)
                               (lem-table$a::val ,val))))))

         (local
           (defthm ,table$a-constraints/copyable
             (and (equal (,keys$ap ,set)
                         (if (consp ,set)
                             ,(if key-recognizer
                                  `(if (,key-recognizer (car ,set))
                                       (if (null (cdr ,set))
                                           (null (cdr ,set))
                                           (if (consp (cdr ,set))
                                               (if (<< (car ,set) (car (cdr ,set)))
                                                   (,keys$ap (cdr ,set))
                                                   'nil)
                                               'nil))
                                       'nil)
                                  `(if (null (cdr ,set))
                                       (null (cdr ,set))
                                       (if (consp (cdr ,set))
                                           (if (<< (car ,set) (car (cdr ,set)))
                                               (,keys$ap (cdr ,set))
                                               'nil)
                                           'nil)))
                             (null ,set)))
                  (equal (,keys$a-fix ,set)
                         (if (,keys$ap ,set) ,set 'nil))
                  (equal (,keys$a-equiv ,%set ,set)
                         (equal (,keys$a-fix ,%set) (,keys$a-fix ,set)))
                  (equal (,recognizer$a ,table)
                         (if (consp ,table)
                             (if (,keys$ap (car ,table))
                                 (,contents-recognizer$a (cdr ,table))
                                 'nil)
                             'nil))
                  (equal (,creator$a)
                         (cons 'nil (,contents-creator$a)))
                  (equal (,fixer$a ,table)
                         (if (,recognizer$a ,table)
                             ,table
                             (,creator$a)))
                  (equal (,equiv$a ,%table ,table)
                         (equal (,fixer$a ,%table)
                                (,fixer$a ,table)))
                  (equal (,accessor$a ,key ,table)
                         ((lambda (,key ,table)
                            (,contents-accessor$a ,key (cdr ,table)))
                          ,(if key-fixer
                               `(,key-fixer ,key)
                               key)
                          (,fixer$a ,table)))
                  (equal (,updater$a ,key ,val ,table)
                         ((lambda (,key ,val ,table)
                            (cons (car ,table)
                                  (,contents-updater$a ,key ,val (cdr ,table))))
                          ,(if key-fixer
                               `(,key-fixer ,key)
                               key)
                          ,(if val-fixer
                               `(,val-fixer ,val)
                               val)
                          (,fixer$a ,table)))
                  (equal (,boundp$a ,key ,table)
                         ((lambda (,key ,table)
                            (,contents-boundp$a ,key (cdr ,table)))
                          ,(if key-fixer
                               `(,key-fixer ,key)
                               key)
                          (,fixer$a ,table)))
                  (equal (,getp$a ,key ,table)
                         ((lambda (,key ,table)
                            (,contents-getp$a ,key (cdr ,table)))
                          ,(if key-fixer
                               `(,key-fixer ,key)
                               key)
                          (,fixer$a ,table)))
                  (equal (,remover$a ,key ,table)
                         ((lambda (,key ,table)
                            (cons (car ,table)
                                  (,contents-remover$a ,key (cdr ,table))))
                          ,(if key-fixer
                               `(,key-fixer ,key)
                               key)
                          (,fixer$a ,table)))
                  (equal (,count$a ,table)
                         ((lambda (,table)
                            (,contents-count$a (cdr ,table)))
                          (,fixer$a ,table)))
                  (equal (,clear$a ,table)
                         (,creator$a))
                  (equal (,init$a ht-size rehash-size rehash-threshold ,table)
                         (,creator$a))
                  (equal (,keys$a ,table)
                         ((lambda (,table) (car ,table))
                          (,fixer$a ,table)))
                  (equal (,keys$a-set ,set ,table)
                         ((lambda (,set ,table)
                            (cons ,set (cdr ,table)))
                          (,keys$a-fix ,set)
                          (,fixer$a ,table))))
             :rule-classes ()
             :hints
             (("Goal"
               :do-not-induct t
               :in-theory (enable set::equiv
                                  set::sets-are-true-lists-compound-recognizer
                                  (:e set::setp)
                                  (:d ,recognizer$a)
                                  (:d ,creator$a)
                                  (:d ,fixer$a)
                                  (:d ,equiv$a)
                                  (:d ,accessor$a)
                                  (:d ,updater$a)
                                  (:d ,boundp$a)
                                  (:d ,getp$a)
                                  (:d ,remover$a)
                                  (:d ,count$a)
                                  (:d ,clear$a)
                                  (:d ,init$a)
                                  (:d ,keys$ap)
                                  (:d ,keys$a-fix)
                                  (:d ,keys$a-equiv)
                                  (:d ,keys$a)
                                  (:d ,keys$a-set)
                                  acl2::fast-<<-is-<<
                                  set::emptyp)
               :use (:instance (:functional-instance
                                lem-table$a::table-constraints/copyable
                                ,@fi-bindings)
                               (lem-table$a::%table ,%table)
                               (lem-table$a::table ,table)
                               (lem-table$a::key ,key)
                               (lem-table$a::val ,val)
                               (lem-table$a::set ,set)
                               (lem-table$a::%set ,%set))))))

         ,@(and (or key-recognizer
                    val-recognizer)
                `((defun ,exportp-rec (map)
                    (declare (xargs :guard t))
                    (if (consp map)
                        (and (consp (car map))
                             ,@(and key-recognizer
                                    `((,key-recognizer (caar map))))
                             ,@(cond
                                 (val-export-p
                                  `((,val-export-p (cdar map))))
                                 (val-recognizer
                                  `((,val-recognizer (cdar map)))))
                             (or (null (cdr map))
                                 (and (consp (cdr map))
                                      (consp (cadr map))
                                      (<< (caar map) (caadr map))
                                      (,exportp-rec (cdr map)))))
                        (null map)))))

         (defun ,exportp (export)
           (declare (xargs :guard t))
           (and (consp export)
                (equal (car export) ',table)
                (,exportp-rec (cdr export))))

         (local
           (defthm ,exportp-constraints
             (and (equal (,exportp-rec map)
                         (if (consp map)
                             (if (consp (car map))
                                 ,(cond
                                    ((and key-recognizer
                                          val-recognizer)
                                     `(if (,key-recognizer (car (car map)))
                                          (if (,(or val-export-p
                                                    val-recognizer)
                                                (cdr (car map)))
                                              (if (null (cdr map))
                                                  (null (cdr map))
                                                  (if (consp (cdr map))
                                                      (if (consp (car (cdr map)))
                                                          (if (<< (car (car map))
                                                                  (car (car (cdr map))))
                                                              (,exportp-rec (cdr map))
                                                              nil)
                                                          nil)
                                                      nil))
                                              nil)
                                          nil))
                                    (key-recognizer
                                     `(if (,key-recognizer (car (car map)))
                                          (if (null (cdr map))
                                              (null (cdr map))
                                              (if (consp (cdr map))
                                                  (if (consp (car (cdr map)))
                                                      (if (<< (car (car map))
                                                              (car (car (cdr map))))
                                                          (,exportp-rec (cdr map))
                                                          nil)
                                                      nil)
                                                  nil))
                                          nil))
                                    (val-recognizer
                                     `(if (,(or val-export-p
                                                val-recognizer)
                                            (cdr (car map)))
                                          (if (null (cdr map))
                                              (null (cdr map))
                                              (if (consp (cdr map))
                                                  (if (consp (car (cdr map)))
                                                      (if (<< (car (car map))
                                                              (car (car (cdr map))))
                                                          (,exportp-rec (cdr map))
                                                          nil)
                                                      nil)
                                                  nil))
                                          nil))
                                    (t
                                     `(if (null (cdr map))
                                          (null (cdr map))
                                          (if (consp (cdr map))
                                              (if (consp (car (cdr map)))
                                                  (if (<< (car (car map))
                                                          (car (car (cdr map))))
                                                      (,exportp-rec (cdr map))
                                                      nil)
                                                  nil)
                                              nil))))
                                 nil)
                             (null map)))
                  (equal (,exportp export)
                         (if (consp export)
                             (if (equal (car export) ',table)
                                 (,exportp-rec (cdr export))
                                 nil)
                             nil)))
             :rule-classes ()
             :hints
             (("Goal"
               :do-not-induct t
               :use (:functional-instance
                     lem-table$a::exportp-constraints
                     ,@fi-bindings-post-exportp)))))

         (local
           (in-theory
             (disable ,exportp-rec
                      ,exportp)))

         (local
           (defthm ,exportp-rec-tp
             (booleanp (,exportp-rec map))
             :rule-classes :type-prescription
             :hints
             (("Goal"
               :by (:functional-instance
                    lem-table$a::exportp-rec-tp
                    ,@fi-bindings-post-exportp)))))

         (local
           (defthm ,exportp-rec-cr
             (implies (,exportp-rec map)
                      (true-listp map))
             :rule-classes :compound-recognizer
             :hints
             (("Goal"
               :by (:functional-instance
                    lem-table$a::exportp-rec-cr
                    ,@fi-bindings-post-exportp)))))

         (defthm ,exportp-tp
           (booleanp (,exportp export))
           :rule-classes :type-prescription
           :hints
           (("Goal"
             :by (:functional-instance
                  lem-table$a::exportp-tp
                  ,@fi-bindings-post-exportp))))

         (defthm ,exportp-cr
           (implies (,exportp export)
                    (and (consp export)
                         (true-listp export)))
           :rule-classes :compound-recognizer
           :hints
           (("Goal"
             :by (:functional-instance
                  lem-table$a::exportp-cr
                  ,@fi-bindings-post-exportp))))

         (local
           (defthm ,mapp-when-exportp-rec
             (implies (,exportp-rec map)
                      (omap::mapp map))
             :hints
             (("Goal"
               :by (:functional-instance
                    lem-table$a::mapp-when-exportp-rec
                    ,@fi-bindings-post-exportp)))))

         ,@(and key-recognizer
                `((local
                    (defthm ,key-recognizer-head-when-exportp-rec
                      (implies (and (not (omap::emptyp map))
                                    (,exportp-rec map))
                               (,key-recognizer (mv-nth 0 (omap::head map))))
                      :hints
                      (("Goal"
                        :by (:functional-instance
                             lem-table$a::key-recognizer-head-when-exportp-rec
                             ,@fi-bindings-post-exportp)))))))

         ,@(and val-recognizer
                `((local
                    (defthm ,val-export-p-head-when-exportp-rec
                      (implies (and (not (omap::emptyp map))
                                    (,exportp-rec map))
                               (,(or val-export-p
                                     val-recognizer)
                                 (mv-nth 1 (omap::head map))))
                      :hints
                      (("Goal"
                        :by (:functional-instance
                             lem-table$a::val-export-p-head-when-exportp-rec
                             ,@fi-bindings-post-exportp)))))))

         (local
           (defthm ,exportp-rec-of-tail
             (implies (,exportp-rec map)
                      (,exportp-rec (omap::tail map)))
             :hints
             (("Goal"
               :by (:functional-instance
                    lem-table$a::exportp-rec-of-tail
                    ,@fi-bindings-post-exportp)))))

         (local
           (defthm ,exportp-rec-of-update
             (implies (and (,exportp-rec map)
                           ,@(and key-recognizer
                                  `((,key-recognizer key)))
                           ,@(cond
                               (val-export-p
                                `((,val-export-p val)))
                               (val-recognizer
                                `((,val-recognizer val)))))
                      (,exportp-rec (omap::update key val map)))
             :hints
             (("Goal"
               :by (:functional-instance
                    lem-table$a::exportp-rec-of-update
                    ,@fi-bindings-post-exportp)))))

         ,@(and key-recognizer
                `((local
                    (defthm ,keysp-of-keys-when-exportp-rec
                      (implies (,exportp-rec map)
                               (,keys$ap (omap::keys map)))
                      :hints
                      (("Goal"
                        :by (:functional-instance
                             lem-table$a::keysp-of-keys-when-exportp-rec
                             ,@fi-bindings-post-exportp)))))))

         (defun ,export-acc (set acc ,table)
           (declare (xargs :stobjs ,table
                           :guard (and (,keys$ap set)
                                       (,exportp-rec acc))
                           :guard-hints
                           (("Goal"
                             :in-theory (enable ,table$a-theory
                                                set::emptyp)))
                           :measure (set::cardinality set)
                           :hints
                           (("Goal"
                             :in-theory (enable set::cardinality)))))
           (if (mbe :logic (or (set::emptyp set)
                               (not (,keys$ap set)))
                    :exec (endp set))
               (mbe :logic (omap::mfix acc)
                    :exec acc)
               ,(if val-export
                    `(let ((,key (set::head set)))
                       (stobj-let ((,val (,accessor ,key ,table) ,updater))
                                  (export)
                                  (,val-export ,val)
                         (,export-acc (set::tail set) (omap::update ,key export acc) ,table)))
                    `(let* ((,key (set::head set))
                            (,val (,accessor ,key ,table)))
                       (,export-acc (set::tail set) (omap::update ,key ,val acc) ,table)))))

         (defun ,export (,table)
           (declare (xargs :stobjs ,table))
           (cons ',table
                 (,export-acc (,keys ,table) () ,table)))

         (local
           (defthm ,export-constraints
             (and (equal (,export-acc ,set acc ,table)
                         (if (if (set::emptyp ,set)
                                 (set::emptyp ,set)
                                 (not (,keys$ap ,set)))
                             (omap::mfix acc)
                             ((lambda (,key acc ,set ,table)
                                ((lambda (,val ,set ,key acc ,table)
                                   ((lambda (,export ,table acc ,key ,set)
                                      (,export-acc (set::tail ,set)
                                                   (omap::update ,key ,export acc)
                                                   ,table))
                                    (,(or val-export
                                          val-fixer
                                          'identity)
                                      ,val)
                                    ,table acc ,key ,set))
                                 (,accessor$a ,key ,table)
                                 ,set ,key acc ,table))
                              (set::head ,set)
                              acc ,set ,table)))
                  (equal (,export ,table)
                         (cons ',table
                               (,export-acc (,keys$a ,table)
                                            nil
                                            ,table))))
             :rule-classes ()
             :hints
             (("Goal"
               :do-not-induct t
               :use (:functional-instance
                     lem-table$a::export-constraints
                     ,@fi-bindings-post-export)))))

         (defthm ,export-tp
           (and (consp (,export ,table))
                (true-listp (,export ,table)))
           :rule-classes :type-prescription
           :hints
           (("Goal"
             :by (:functional-instance
                  lem-table$a::export-tp
                  ,@fi-bindings-post-export))))

         (defthm ,exportp-of-export
           (,exportp (,export ,table))
           :hints
           (("Goal"
             :by (:functional-instance
                  lem-table$a::exportp-of-export
                  ,@fi-bindings-post-export))))

         (defthm ,export-when-not-recognizer$a
           (implies (not (,recognizer$a ,table))
                    (equal (,export ,table)
                           (,export (,creator$a))))
           :rule-classes
           ((:rewrite :corollary
                      (implies (and (syntaxp (not (and (consp ,table)
                                                       (eq (car ,table) ',creator$a))))
                                    (not (,recognizer$a ,table)))
                               (equal (,export ,table)
                                      (,export (,creator$a))))))
           :hints
           (("Goal"
             :in-theory (enable ,table$a-aggressive)
             :by (:functional-instance
                  lem-table$a::export-when-not-recognizer/copyable
                  ,@fi-bindings-post-export))))

         (defun ,import-rec (map ,table)
           (declare (xargs :stobjs ,table
                           :guard (,exportp-rec map)
                           :guard-hints
                           (("Goal"
                             :in-theory (enable ,table$a-theory
                                                set::emptyp)))
                           :measure (omap::size map)
                           :hints
                           (("Goal"
                             :in-theory (enable omap::size)))))
           (if (mbe :logic (or (omap::emptyp map)
                               (not (,exportp-rec map)))
                    :exec (endp map))
               (,the-table ,table)
               (mv-let (,key val-export)
                       (omap::head map)
                 ,(if val-import
                      `(stobj-let ((,val (,accessor ,key ,table) ,updater))
                                  (,val)
                                  (,val-import val-export ,val)
                         (,import-rec (omap::tail map) ,table))
                      `(let ((,table (,updater ,key val-export ,table)))
                         (,import-rec (omap::tail map) ,table))))))

         (defun ,import (export ,table)
           (declare (xargs :stobjs ,table
                           :guard (,exportp export)
                           :guard-hints
                           (("Goal"
                             :in-theory (enable ,exportp)))))
           (if (mbt (,exportp export))
               (let* ((map (cdr export))
                      (count (omap::size map))
                      (,table (,init count nil nil ,table))
                      (,table (,import-rec map ,table))
                      (,table (,keys-set (omap::keys map) ,table)))
                 ,table)
               (with-local-stobj ,%table
                 (mv-let (,table ,%table)
                         (swap-stobjs ,table ,%table)
                   ,table)
                 ,%creator)))

         (local
           (defthm ,import-constraints
             (and (equal (,import-rec map ,table)
                         (if (if (omap::emptyp map)
                                 (omap::emptyp map)
                                 (not (,exportp-rec map)))
                             (,fixer$a ,table)
                             ((lambda (mv map ,table)
                                ((lambda (,key val-export map ,table)
                                   ((lambda (,val ,key ,table map val-export)
                                      ((lambda (,val map ,table ,key)
                                         ((lambda (,table map)
                                            (,import-rec (omap::tail map)
                                                         ,table))
                                          (,updater$a ,key ,val ,table)
                                          map))
                                       (,(cond
                                           (val-import)
                                           (val-fixer
                                            `(lambda (export val)
                                               (declare (ignorable val))
                                               (,val-fixer export)))
                                           (t
                                            `(lambda (export val)
                                               (declare (ignorable val))
                                               export)))
                                         val-export ,val)
                                       map ,table ,key))
                                    (,accessor$a ,key ,table)
                                    ,key ,table map val-export))
                                 (mv-nth 0 mv)
                                 (mv-nth 1 mv)
                                 map ,table))
                              (omap::head map)
                              map ,table)))
                  (equal (,import ,export ,table)
                         (if (,exportp ,export)
                             ((lambda (map ,table)
                                ((lambda (count map ,table)
                                   ((lambda (,table map)
                                      ((lambda (,table map)
                                         ((lambda (,table) ,table)
                                          (,keys$a-set (omap::keys map) ,table)))
                                       (,import-rec map ,table)
                                       map))
                                    (,init$a count nil nil ,table)
                                    map))
                                 (omap::size map)
                                 map ,table))
                              (cdr ,export)
                              ,table)
                             (,creator$a))))
             :rule-classes ()
             :hints
             (("Goal"
               :do-not-induct t
               :use (:functional-instance
                     lem-table$a::import-constraints
                     ,@fi-bindings-post-import)))))

         (defthm ,import-tp
           (and (consp (,import export ,table))
                (true-listp (,import export ,table)))
           :rule-classes :type-prescription
           :hints
           (("Goal"
             :by (:functional-instance
                  lem-table$a::import-tp
                  ,@fi-bindings-post-import))))

         (defthm ,recognizer$a-of-import
           (,recognizer$a (,import export ,table))
           :hints
           (("Goal"
             :by (:functional-instance
                  lem-table$a::recognizer/copyable-of-import
                  ,@fi-bindings-post-import))))

         (defthm ,coupledp-of-import
           (,coupledp (,import export ,table))
           :hints
           (("Goal"
             :do-not-induct t
             :by (:functional-instance
                  lem-table$a::coupledp-of-import
                  ,@fi-bindings-post-import)
             :expand ((,coupledp lem-table$a::table)))))

         (defthm ,import-when-not-exportp
           (implies (not (,exportp export))
                    (equal (,import export ,table)
                           (,creator$a)))
           :hints
           (("Goal"
             :by (:functional-instance
                  lem-table$a::import-when-not-exportp
                  ,@fi-bindings-post-import))))

         (defthm ,import-ignores-2
           (equal (,import export ,table)
                  (,import export (,creator$a)))
           :rule-classes
           ((:rewrite :corollary
                      (implies (syntaxp (not (and (consp ,table)
                                                  (eq (car ,table) ',creator$a))))
                               (equal (,import export ,table)
                                      (,import export (,creator$a))))))
           :hints
           (("Goal"
             :by (:functional-instance
                  lem-table$a::import-ignores-2
                  ,@fi-bindings-post-import))))

         (defthm ,keys$a-of-import
           (equal (,keys$a (,import export ,table))
                  (and (,exportp export)
                       (omap::keys (cdr export))))
           :hints
           (("Goal"
             :by (:functional-instance
                  lem-table$a::keys-of-import
                  ,@fi-bindings-post-import))))

         (defthm ,boundp$a-of-import
           (equal (,boundp$a ,key (,import export ,table))
                  (and (omap::assoc ,(if key-fixer `(,key-fixer ,key) key)
                                    (cdr export))
                       (,exportp export)))
           :hints
           (("Goal"
             :do-not-induct t
             :by (:functional-instance
                  lem-table$a::boundp/copyable-of-import
                  ,@fi-bindings-post-import))))

         (defthm ,accessor$a-of-import
           (equal (,accessor$a ,key (,import export ,table))
                  (let ((pair (omap::assoc ,(if key-fixer `(,key-fixer ,key) key)
                                           (cdr export))))
                    ,(cond
                       (val-import
                        `(if (and (,exportp export)
                                  pair)
                             (,val-import (cdr pair) (,val-creator))
                             (,val-creator)))
                       (val-fixer
                        `(if (and (,exportp export)
                                  pair)
                             (,val-fixer (cdr pair))
                             ,default-val-name))
                       (t
                        `(if (and (,exportp export)
                                  pair)
                             (cdr pair)
                             ,default-val-name)))))
           :hints
           (("Goal"
             :by (:functional-instance
                  lem-table$a::accessor/copyable-of-import
                  ,@fi-bindings-post-import))))

         (defthm ,count$a-of-import
           (equal (,count$a (,import export ,table))
                  (if (,exportp export)
                      (omap::size (cdr export))
                      0))
           :hints
           (("Goal"
             :by (:functional-instance
                  lem-table$a::count/copyable-of-import
                  ,@fi-bindings-post-import))))

         ;; Composition Theorems
         (defthm ,export-of-import
           (implies (,exportp export)
                    (equal (,export (,import export ,table))
                           export))
           :hints
           (("Goal"
             :by (:functional-instance
                  lem-table$a::export-of-import
                  ,@fi-bindings-post-import))))

         (defthm ,import-of-export
           ;; TODO: Remove hypothesis and rewrite to copy of `%TABLE'
           (implies (,coupledp ,%table)
                    (equal (,import (,export ,%table) ,table)
                           (,fixer$a ,%table)))
           :rule-classes
           ((:rewrite :corollary
                      (implies (,coupledp (double-rewrite ,%table))
                               (equal (,import (,export ,%table) ,table)
                                      (,fixer$a (double-rewrite ,%table))))))
           :hints
           (("Goal"
             :by (:functional-instance
                  lem-table$a::import-of-export
                  ,@fi-bindings-post-import)))))

       (deflabel ,export-end)

       (table export ',table ',(list exportp
                                     export
                                     import))

       (deftheory-static ,export-theory
         (set-difference-theories
          (set-difference-theories (current-theory ',export-end)
                                   (current-theory ',export-begin))
          '(,@(and (or key-recognizer
                       val-recognizer)
                   `(,exportp-rec))
            ,exportp
            ,export-acc
            ,export
            ,import-rec
            ,import)))

       (in-theory
         (union-theories (current-theory ',export-begin)
                         (theory ',export-theory))))))


;;;; `MAKE-STRUCT-EXPORT-EVENTS'
(defun make-struct-export-events (struct pkg-witness state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (symbolp struct)
                              ;; (pkg-witness-p pkg-witness)
                              )
                  :verify-guards nil))
  (let* ((%struct (symbolicate$ pkg-witness "%" struct))

         (export (symbolicate$ pkg-witness struct "-EXPORT"))
         (export-begin (symbolicate$ pkg-witness export "-BEGIN"))
         (export-end (symbolicate$ pkg-witness export "-END"))
         (export-theory (symbolicate$ pkg-witness export "-THEORY"))
         (exportp (symbolicate$ pkg-witness export (make-predicate-suffix export)))
         (import (symbolicate$ pkg-witness struct "-IMPORT"))

         (world (w state))
         (stobj$a-property (stobj$a-property struct world))
         (struct$a (access struct$a-property stobj$a-property :name))
         (struct$a-equal (cdr (assoc struct$a (table-alist 'equality world))))
         (%struct$a (car (getpropc struct$a-equal 'acl2::formals)))
         (struct$a-theory (symbolicate$ struct$a struct$a "-THEORY"))
         (struct$a-aggressive (symbolicate$ struct$a struct$a "-AGGRESSIVE"))
         (recognizer$a (access struct$a-property stobj$a-property :recognizer))
         (creator$a (access struct$a-property stobj$a-property :creator))
         (fixer$a (access struct$a-property stobj$a-property :fixer))

         (fields (access struct$a-property stobj$a-property :fields))
         (%fields (loop$ :for field :in fields
                        :collect (symbolicate$ pkg-witness "%" field)))
         (stobjs (access struct$a-property stobj$a-property :stobjs))
         (stobj-property-list (loop$ :for stobj :in stobjs
                                    :collect (and (symbolp stobj)
                                                  (getprop stobj
                                                           'acl2::stobj
                                                           nil
                                                           'acl2::current-acl2-world
                                                           world))))
         (absstobj-info-list (loop$ :for stobj :in stobjs
                                   :collect (and (symbolp stobj)
                                                 (getprop stobj
                                                          'acl2::absstobj-info
                                                          nil
                                                          'acl2::current-acl2-world
                                                          world))))
         (stobj$a-property-list (loop$ :for stobj :in stobjs
                                      :collect (and (symbolp stobj)
                                                    (stobj$a-property stobj world))))
         (recognizers$a (access struct$a-property stobj$a-property :recognizers))
         (initial-element-names (access struct$a-property stobj$a-property :initial-elements))
         (creators$a (loop$ :for stobj$a-property :in stobj$a-property-list
                           :collect (and stobj$a-property
                                         (access stobj$a-property stobj$a-property :creator))))
         (initial-elements (loop$ :for stobj-property :in stobj-property-list
                                 :as stobj$a-property :in stobj$a-property-list
                                 :as initial-element-name :in initial-element-names
                                 :as creator$a :in creators$a
                                 :collect (if stobj-property
                                              `(,creator$a)
                                              initial-element-name)))
         (fixers$a (access struct$a-property stobj$a-property :fixers))
         (equivs$a (access struct$a-property stobj$a-property :equivs))
         (accessors$a (access struct$a-property stobj$a-property :accessors))

         (absstobj-info (getpropc struct 'acl2::absstobj-info))
         (creator (car (assoc-equal-cadr (access struct$a-property
                                                 stobj$a-property
                                                 :creator)
                                         (cdr absstobj-info))))
         (%creator (symbolicate$ %struct "%" creator))
         (the-struct (symbolicate$ struct "THE-" struct))
         (accessors (loop$ :for accessor$a :in (access struct$a-property
                                                       stobj$a-property
                                                       :accessors)
                          :collect (car (assoc-equal-cadr accessor$a
                                                          (cdr absstobj-info)))))
         (updaters (loop$ :for updater$a :in (access struct$a-property
                                                     stobj$a-property
                                                     :updaters)
                         :collect (car (assoc-equal-cadr updater$a
                                                         (cdr absstobj-info)))))

         (export-alist (table-alist 'export world))
         (export-list (loop$ :for stobj :in stobjs
                            :collect (and stobj
                                          (cdr (assoc stobj export-alist)))))
         (coupledp (cdr (assoc struct (table-alist 'coupledp world))))

         (copy (cdr (assoc struct (table-alist 'copy world))))
         (copy-theory (symbolicate$ copy copy "-THEORY"))

         ;; Theorem Names
         (len-of-cons (symbolicate$ "ATOMIC-STOBJS" "LEN-OF-CONS"))
         (nth-of-cons (symbolicate$ "ATOMIC-STOBJS" "NTH-OF-CONS"))

         (exportp-tp (symbolicate$ pkg-witness exportp "-TP"))
         (exportp-cr (symbolicate$ pkg-witness exportp "-CR"))

         (export-tp (symbolicate$ pkg-witness export "-TP"))
         (exportp-of-export (symbolicate$ pkg-witness exportp "-OF-" export))
         (export-when-not-recognizer$a (symbolicate$ pkg-witness export "-WHEN-NOT-" recognizer$a))

         (import-tp (symbolicate$ pkg-witness import "-TP"))
         (recognizer$a-of-import (symbolicate$ pkg-witness recognizer$a "-OF-" import))
         (coupledp-of-import (symbolicate$ pkg-witness coupledp "-OF-" import))
         (import-when-not-exportp (symbolicate$ pkg-witness import "-WHEN-NOT-" exportp))
         (import-ignores-2 (symbolicate$ pkg-witness import "-IGNORES-2"))

         (export-of-import (symbolicate$ pkg-witness export "-OF-" import))
         (import-of-export (symbolicate$ pkg-witness import "-OF-" export)))

    `(progn
       (deflabel ,export-begin)

       (encapsulate ()

         (local
           (deflabel prologue-begin))

         (local
           (defthm ,len-of-cons
             (equal (len (cons a d))
                    (1+ (len d)))))

         (local
           (defthm ,nth-of-cons
             (equal (nth n (cons a d))
                    (if (zp n)
                        a
                        (nth (1- n) d)))))

         ,@(loop$ :for fixer$a :in fixers$a
                 :as recognizer$a :in recognizers$a
                 :as equiv$a :in equivs$a
                 :as initial-element :in initial-elements
                 :as initial-element-name :in initial-element-names
                 :as field :in fields
                 :as %field :in %fields
                 :as i :from 1 :to (len fields)
                 :when (and fixer$a
                            recognizer$a
                            (not (eq equiv$a 'equal)))
                 :append `((local
                             (defthm ,(symbolicate$ "ATOMIC-STOBJS" recognizer$a "-CONSTRAINT-" i)
                               (and (booleanp (,recognizer$a ,field))
                                    (,recognizer$a ,initial-element))
                               :rule-classes
                               ((:rewrite :corollary
                                          (booleanp (,recognizer$a ,field)))
                                ,@(and (not (equal initial-element initial-element-name))
                                       `((:rewrite :corollary
                                                   (,recognizer$a ,initial-element)))))))

                           (local
                             (defthm ,(symbolicate$ "ATOMIC-STOBJS" fixer$a "-CONSTRAINT-" i)
                               (and (,recognizer$a (,fixer$a ,field))
                                    (implies (,recognizer$a ,field)
                                             (equal (,fixer$a ,field)
                                                    ,field))
                                    (implies (not (,recognizer$a ,field))
                                             (equal (,fixer$a ,field)
                                                    ,initial-element)))))

                           (local
                             (defthm ,(symbolicate$ "ATOMIC-STOBJS" equiv$a "-CONSTRAINT-" i)
                               (equal (,equiv$a ,%field ,field)
                                      (equal (,fixer$a ,%field)
                                             (,fixer$a ,field)))
                               :hints
                               (("Goal"
                                 :in-theory (enable ,equiv$a)))))))

         (local
           (deflabel prologue-end))

         (local
           (include-book "std/lists/nth" :dir :system))

         (local
           (table acl2::theory-invariant-table nil nil :clear))

         (local
           (in-theory
             (union-theories
              (union-theories (theory 'acl2::ground-zero)
                              (theory ',struct$a-theory))
              (set-difference-theories (current-theory 'prologue-end)
                                       (current-theory 'prologue-begin)))))

         ,@(loop$ :for recognizer$a :in recognizers$a
                 :when recognizer$a
                 :collect `(local
                             (in-theory
                               (e/d ((:e ,recognizer$a))
                                    (,recognizer$a)))))

         ,@(loop$ :for absstobj-info :in absstobj-info-list
                 :when absstobj-info
                 :collect `(local
                             (in-theory
                               (enable ,@(strip-cars (cdr absstobj-info))))))

         (local
           (in-theory
             (enable ,@(strip-cars (cdr (getpropc struct 'acl2::absstobj-info))))))

         (local
           (in-theory
             (enable ,@(strip-cars (cdr (getpropc %struct 'acl2::absstobj-info))))))

         ,@(and coupledp
                `((local
                    (in-theory
                      (enable ,copy-theory)))))

         ,@(loop$ :for stobj :in stobjs
                 :when stobj
                 :collect `(local
                             (in-theory
                               (enable ,(symbolicate$ stobj stobj "-EXPORT-THEORY")))))

         ;; `EXPORTP'
         (defun ,exportp (export)
           (declare (xargs :guard t))
           (and (consp export)
                (equal (car export) ',struct)
                (true-listp export)
                (= (len export) ,(1+ (* 2 (len fields))))
                ,@(loop$ :for field :in fields
                        :as recognizer$a :in recognizers$a
                        :as export :in export-list
                        :as i :from 1 :to (len fields)
                        :append `((eq ,(intern (symbol-name field) "KEYWORD")
                                      (nth ,(1- (* 2 i)) export))
                                  (,(or (first export) recognizer$a)
                                    (nth ,(* 2 i) export))))))

         (defthm ,exportp-tp
           (booleanp (,exportp export))
           :rule-classes :type-prescription)

         (defthm ,exportp-cr
           (implies (,exportp export)
                    (and (consp export)
                         (true-listp export)))
           :rule-classes :compound-recognizer)

         ;; `EXPORT'
         (defun ,export (,struct)
           (declare (xargs :stobjs ,struct))
           (list ',struct
                 ,@(loop$ :for field :in fields
                         :as accessor :in accessors
                         :as updater :in updaters
                         :as export :in export-list
                         :as stobj :in stobjs
                         :append `(,(intern (symbol-name field) "KEYWORD")
                                    ,(if stobj
                                         `(stobj-let ((,stobj (,accessor ,struct) ,updater))
                                                     (export)
                                                     (,(second export) ,stobj)
                                            export)
                                         `(,accessor ,struct))))))

         (defthm ,export-tp
           (and (consp (,export ,struct))
                (true-listp (,export ,struct)))
           :rule-classes :type-prescription)

         (defthm ,exportp-of-export
           (,exportp (,export ,struct)))

         (defthm ,export-when-not-recognizer$a
           (implies (not (,recognizer$a ,struct))
                    (equal (,export ,struct)
                           (,export (,creator$a))))
           :rule-classes
           ((:rewrite :corollary
                      (implies (and (syntaxp (not (and (consp ,struct)
                                                       (eq (car ,struct) ',creator$a))))
                                    (not (,recognizer$a ,struct)))
                               (equal (,export ,struct)
                                      (,export (,creator$a))))))
           :hints
           (("Goal"
             :in-theory (enable ,struct$a-aggressive))))

         ;; `IMPORT'
         (defun ,import (export ,struct)
           (declare (xargs :stobjs ,struct
                           :guard (,exportp export)))
           (if (mbt (,exportp export))
               ,(loop$ :with body := `(,the-struct ,struct)
                      :with fields := (reverse fields)
                      :with stobjs := (reverse stobjs)
                      :with export-list := (reverse export-list)
                      :with accessors := (reverse accessors)
                      :with updaters := (reverse updaters)
                      :with i := (* 2 (len fields))
                      :do
                      (progn
                        (cond
                          ((endp stobjs)
                           (return body))
                          ((car stobjs)
                           (setq body (let ((stobj (car stobjs))
                                            (import (third (car export-list)))
                                            (accessor (car accessors))
                                            (updater (car updaters)))
                                        `(stobj-let ((,stobj (,accessor ,struct) ,updater))
                                                    (,stobj)
                                                    (,import (nth ,i export) ,stobj)
                                           ,body))))
                          (t
                           (setq body `(let* ((,(car fields) (nth ,i export))
                                              (,struct (,(car updaters) ,(car fields) ,struct)))
                                         ,body))))
                        (setq fields (cdr fields))
                        (setq stobjs (cdr stobjs))
                        (setq export-list (cdr export-list))
                        (setq accessors (cdr accessors))
                        (setq updaters (cdr updaters))
                        (setq i (- i 2))))
               (with-local-stobj ,%struct
                 (mv-let (,struct ,%struct)
                         (swap-stobjs ,struct ,%struct)
                   ,struct)
                 ,%creator)))

         (defthm ,import-tp
           ,(if (consp fields)
                `(and (consp (,import export ,struct))
                      (true-listp (,import export ,struct)))
                `(null (,import export ,struct)))
           :rule-classes :type-prescription)

         (defthm ,recognizer$a-of-import
           (,recognizer$a (,import export ,struct)))

         ,@(and coupledp
                `((defthm ,coupledp-of-import
                    (,coupledp (,import export ,struct)))))

         (defthm ,import-when-not-exportp
           (implies (not (,exportp export))
                    (equal (,import export ,struct)
                           (,creator$a))))

         (defthm ,import-ignores-2
           (equal (,import export ,struct)
                  (,import export (,creator$a)))
           :rule-classes
           ((:rewrite :corollary
                      (implies (syntaxp (not (and (consp ,struct)
                                                  (eq (car ,struct) ',creator$a))))
                               (equal (,import export ,struct)
                                      (,import export (,creator$a)))))))

         ,@(loop$ :for field :in fields
                 :as creator$a :in creators$a
                 :as i :from 1 :to (len fields)
                 :as initial-element-name :in initial-element-names
                 :as accessor$a :in accessors$a
                 :as export :in export-list
                 :as stobj :in stobjs
                 :collect `(defthm ,(symbolicate$ pkg-witness accessor$a "-OF-" import)
                             (equal (,accessor$a (,import export ,struct))
                                    ,(if stobj
                                         `(if (,exportp export)
                                              (,(third export)
                                                (nth ,(* 2 i) export)
                                                (,creator$a))
                                              (,creator$a))
                                         `(if (,exportp export)
                                              (nth ,(* 2 i) export)
                                              ,initial-element-name)))
                             :rule-classes
                             ((:rewrite :corollary
                                        (equal (,accessor$a (,import export ,struct))
                                               ,(if stobj
                                                    `(if (,exportp export)
                                                         (,(third export)
                                                           (nth ,(* 2 i) (double-rewrite export))
                                                           (,creator$a))
                                                         (,creator$a))
                                                    `(if (,exportp export)
                                                         (nth ,(* 2 i) (double-rewrite export))
                                                         ,initial-element-name)))))))

         ;; Composition Theorems
         (defthm ,export-of-import
           (implies (,exportp export)
                    (equal (,export (,import export ,struct))
                           export))
           :hints
           ((acl2::equal-by-nths-hint)))

         (defthm ,import-of-export
           ;; TODO: Remove hypothesis and rewrite to copy of `%STRUCT'
           ,(if coupledp
                `(implies (,coupledp ,%struct)
                          (equal (,import (,export ,%struct) ,struct)
                                 (,fixer$a ,%struct)))
                `(equal (,import (,export ,%struct) ,struct)
                        (,fixer$a ,%struct)))
           :rule-classes
           ((:rewrite :corollary
                      ,(if coupledp
                           `(implies (,coupledp (double-rewrite ,%struct))
                                     (equal (,import (,export ,%struct) ,struct)
                                            (,fixer$a (double-rewrite ,%struct))))
                           `(equal (,import (,export ,%struct) ,struct)
                                   (,fixer$a (double-rewrite ,%struct))))))
           :hints
           (("Goal"
             :use ((:instance ,struct$a-equal
                              (,%struct$a (,import (,export ,%struct) ,struct))
                              (,struct$a (,fixer$a ,%struct))))))))

       (deflabel ,export-end)

       (table export ',struct ',(list exportp
                                      export
                                      import))

       (deftheory-static ,export-theory
         (set-difference-theories
          (set-difference-theories (current-theory ',export-end)
                                   (current-theory ',export-begin))
          '(,exportp
            ,export
            ,import)))

       (in-theory
         (union-theories (current-theory ',export-begin)
                         (theory ',export-theory))))))


;;;; `DEFINE-EXPORT'
(defmacro define-export (stobj &key
                                 (pkg-witness 'nil pkg-witness-supplied-p)
                                 (debug 'nil))
  (declare (xargs :guard (and (symbolp stobj)
                              (booleanp debug)
                              ;; (pkg-witness-p pkg-witness)
                              )))
  `(with-output
     ,@(and (not debug)
            *constructor-output*)

     (make-event
       (let* ((stobj ',stobj)
              (world (w state))
              (pkg-witness-lookup (cdr (assoc stobj (table-alist 'pkg-witness world))))
              (pkg-witness (pkg-witness-fix (cond
                                              (',pkg-witness-supplied-p
                                               ',pkg-witness)
                                              (pkg-witness-lookup)
                                              (t
                                               (current-package state)))))
              (stobj$a-property (stobj$a-property stobj world)))
         (case (access stobj$a-property stobj$a-property :type)
           (vector$a-property
            (make-vector-export-events stobj pkg-witness state))
           (table$a-property
            (make-table-export-events stobj pkg-witness state))
           (struct$a-property
            (make-struct-export-events stobj pkg-witness state))
           (t
            (er hard 'define-export "Bad stobj$a-property: ~x0" stobj$a-property)))))))
