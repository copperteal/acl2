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


;;;; Prologue
(in-package "ATOMIC-STOBJS")
(set-verify-guards-eagerness 2)

#|
(include-book "std/lists/top" :dir :system)
|#

(include-book "projects/type-spec/top" :dir :system)

(include-book "../utilities/top")
(include-book "struct-c")
(include-book "struct-a")
(include-book "struct-abs")


;;;; Constants
(defconst *field-keywords*
  '(:element-type :recognizer :fixer :equiv
    :initial-element :accessor :updater))

(defconst *body-keywords*
  '(:inline :memoizable :executable
    :recognizer :creator :fixer
    :logic :exec :pkg-witness :debug))


;;;; `DEFSTRUCT' Predicates
(defun struct-descriptor-p (descriptor)
  (declare (xargs :guard t))
  (and (consp descriptor)
       (let ((name (car descriptor))
             (kvl (cdr descriptor)))
         (and (symbolp name)
              (keyword-value-listp kvl)
              (subsetp (evens kvl) *field-keywords* :test 'eq)
              (let ((element-type (assoc-keyword :element-type kvl))
                    (recognizer (cadr (assoc-keyword :recognizer kvl)))
                    (fixer (cadr (assoc-keyword :fixer kvl)))
                    (equiv (cadr (assoc-keyword :equiv kvl)))
                    (initial-element (cadr (assoc-keyword :initial-element kvl)))
                    (accessor (cadr (assoc-keyword :accessor kvl)))
                    (updater (cadr (assoc-keyword :updater kvl))))
                (and (or (not element-type)
                         (let ((element-type (cadr element-type)))
                           (if (acl2-type-spec-p element-type)
                               (typep$ initial-element element-type)
                               (symbolp element-type))))
                     (symbolp recognizer)
                     (symbolp fixer)
                     (symbolp equiv)
                     (or (and (not recognizer)
                              (not fixer)
                              (not equiv))
                         (and recognizer
                              fixer
                              equiv))
                     (symbolp accessor)
                     (symbolp updater)))))))

(defun struct-descriptor-list-p (fds)
  (declare (xargs :guard t))
  (if (atom fds)
      (null fds)
      (and (struct-descriptor-p (car fds))
           (struct-descriptor-list-p (cdr fds)))))

(defun struct-body-p (body)
  (declare (xargs :guard t))
  (and (true-listp body)
       (if (consp (car body))
           (and (struct-descriptor-p (car body))
                (struct-body-p (cdr body)))
           (and (keyword-value-listp body)
                (subsetp (evens body) *body-keywords* :test 'eq)
                (let ((inline (cadr (assoc-keyword :inline body)))
                      (memoizable (cadr (assoc-keyword :memoizable body)))
                      (executable (cadr (assoc-keyword :executable body)))
                      (recognizer (cadr (assoc-keyword :recognizer body)))
                      (creator (cadr (assoc-keyword :creator body)))
                      (fixer (cadr (assoc-keyword :fixer body)))
                      (logic (cadr (assoc-keyword :logic body)))
                      (exec (cadr (assoc-keyword :exec body)))
                      (pkg-witness (pkg-witness-fix (cadr (assoc-keyword :pkg-witness body))))
                      (debug (cadr (assoc-keyword :debug body))))
                  (and (booleanp inline)
                       (booleanp memoizable)
                       (booleanp executable)
                       (symbolp recognizer)
                       (symbolp creator)
                       (symbolp fixer)
                       (symbolp logic)
                       (symbolp exec)
                       (pkg-witness-p pkg-witness)
                       (booleanp debug)))))))

(defthm struct-body-p-when-struct-descriptor-list-p
  (implies (struct-descriptor-list-p fds)
           (struct-body-p fds))
  :hints
  (("Goal"
    :induct (len fds))))

(defun struct-form-p (form)
  (declare (xargs :guard t))
  (and (true-listp form)
       (eq (car form) 'defstruct)
       (symbolp (cadr form))
       (struct-body-p (cddr form))))


;;;; `DEFSTRUCT' Parser
(with-books (("std/lists/rev" :dir :system))
  (defun split-body (fds body)
    (declare (xargs :guard (and (struct-descriptor-list-p fds)
                                (struct-body-p body))))
    (if (or (endp body)
            (atom (car body)))
        (mv (reverse fds) body)
        (split-body (cons (car body) fds) (cdr body))))

  (local
    (defthm struct-descriptor-list-p-of-rev
      (implies (struct-descriptor-list-p fds)
               (struct-descriptor-list-p (acl2::rev fds)))
      :hints
      (("Goal"
        :in-theory (disable struct-descriptor-p)))))

  (defthm split-body-values
    (implies (and (struct-descriptor-list-p fds)
                  (struct-body-p body))
             (mv-let (fds kvl)
                     (split-body fds body)
               (and (struct-descriptor-list-p fds)
                    (struct-body-p kvl)
                    (keyword-value-listp kvl))))))

(defun parse-fds (fds fields element-types element-type-supplies
                  recognizers fixers equivs
                  initial-elements initial-element-supplies
                  accessors updaters)
  (declare (xargs :guard (and (struct-descriptor-list-p fds)
                              (symbol-listp fields)
                              (true-listp element-types)
                              (boolean-listp element-type-supplies)
                              (symbol-listp recognizers)
                              (symbol-listp fixers)
                              (symbol-listp equivs)
                              (true-listp initial-elements)
                              (boolean-listp initial-element-supplies)
                              (symbol-listp accessors)
                              (symbol-listp updaters))))
  (if (endp fds)
      (mv (reverse fields)
          (reverse element-types)
          (reverse element-type-supplies)
          (reverse recognizers)
          (reverse fixers)
          (reverse equivs)
          (reverse initial-elements)
          (reverse initial-element-supplies)
          (reverse accessors)
          (reverse updaters))
      (let* ((descriptor (car fds))
             (field (car descriptor))
             (kvl (cdr descriptor))
             (element-type (assoc-keyword :element-type kvl))
             (element-type-supplied-p (and element-type
                                           t))
             (element-type (if element-type
                               (cadr element-type)
                               't))
             (recognizer (cadr (assoc-keyword :recognizer kvl)))
             (fixer (cadr (assoc-keyword :fixer kvl)))
             (equiv (cadr (assoc-keyword :equiv kvl)))
             (initial-element (assoc-keyword :initial-element kvl))
             (initial-element-supplied-p (and initial-element
                                              t))
             (initial-element (cadr initial-element))
             (accessor (cadr (assoc-keyword :accessor kvl)))
             (updater (cadr (assoc-keyword :updater kvl))))
        (parse-fds (cdr fds)
                   (cons field fields)
                   (cons element-type element-types)
                   (cons element-type-supplied-p element-type-supplies)
                   (cons recognizer recognizers)
                   (cons fixer fixers)
                   (cons equiv equivs)
                   (cons initial-element initial-elements)
                   (cons initial-element-supplied-p initial-element-supplies)
                   (cons accessor accessors)
                   (cons updater updaters)))))

(defun parse-kvl (kvl)
  (declare (xargs :guard (and (struct-body-p kvl)
                              (keyword-value-listp kvl))))
  (let* ((inline-supplied-p (assoc-keyword :inline kvl))
         (inline (if inline-supplied-p
                     (cadr inline-supplied-p)
                     t))
         (inline-supplied-p (and inline-supplied-p
                                 t))
         (memoizable (cadr (assoc-keyword :memoizable kvl)))
         (executable (cadr (assoc-keyword :executable kvl)))
         (recognizer (cadr (assoc-keyword :recognizer kvl)))
         (creator (cadr (assoc-keyword :creator kvl)))
         (fixer (cadr (assoc-keyword :fixer kvl)))
         (logic (cadr (assoc-keyword :logic kvl)))
         (exec (cadr (assoc-keyword :exec kvl)))
         (pkg-witness-supplied-p (assoc-keyword :pkg-witness kvl))
         (pkg-witness (cadr pkg-witness-supplied-p))
         (pkg-witness-supplied-p (and pkg-witness-supplied-p
                                      t))
         (debug (cadr (assoc-keyword :debug kvl))))
    (mv inline inline-supplied-p memoizable executable
        recognizer creator fixer
        logic exec
        pkg-witness pkg-witness-supplied-p debug)))

(defun parse-form (form)
  (declare (xargs :guard (struct-form-p form)))
  (let ((body (cddr form)))
    (mv-let (fds kvl)
            (split-body () body)
      (mv-let (fields element-types element-type-supplies
                      recognizers fixers equivs
                      initial-elements initial-element-supplies
                      accessors updaters)
              (parse-fds fds () () () () () () () () () ())
        (mv-let (inline inline-supplied-p memoizable executable
                        recognizer creator fixer
                        logic exec
                        pkg-witness pkg-witness-supplied-p debug)
                (parse-kvl kvl)
          (mv fields element-types element-type-supplies
              recognizers fixers equivs
              initial-elements initial-element-supplies
              accessors updaters
              inline inline-supplied-p memoizable executable
              recognizer creator fixer
              logic exec
              pkg-witness pkg-witness-supplied-p debug))))))


;;;; `DEFSTRUCT'
(defmacro defstruct (&whole form struct &body body)
  (declare (xargs :guard (struct-form-p form))
           (ignore body))
  (mv-let (fields element-types element-type-supplies
                  recognizers fixers equivs
                  initial-elements initial-element-supplies
                  accessors updaters
                  inline inline-supplied-p memoizable executable
                  recognizer creator fixer
                  logic exec
                  pkg-witness pkg-witness-supplied-p debug)
          (parse-form form)

    `(with-output
       ,@(and (not debug)
              *constructor-output*)

       (make-event
         (let* ((struct ',struct)
                (logic ',logic)
                (exec ',exec)
                (pkg-witness (pkg-witness-fix (if ',pkg-witness-supplied-p
                                                  ',pkg-witness
                                                  (current-package state))))
                (fields ',fields)
                (element-types ',element-types)
                (element-type-supplies ',element-type-supplies)
                (world (w state))
                (stobj-property-list (loop$ :for element-type :in element-types
                                           :collect (and (symbolp element-type)
                                                         (getprop element-type
                                                                  'acl2::stobj
                                                                  nil
                                                                  'acl2::current-acl2-world
                                                                  world))))
                (recognizers ',recognizers)
                (fixers ',fixers)
                (equivs ',equivs)
                (initial-elements ',initial-elements)
                (initial-element-supplies ',initial-element-supplies)

                (inline ',inline)
                (memoizable ',memoizable)
                (executable ',executable)

                (recognizer ',recognizer)
                (creator ',creator)
                (fixer ',fixer)
                (accessors ',accessors)
                (updaters ',updaters)

                (debug ',debug)

                (struct$a (or logic
                              (symbolicate$ pkg-witness struct "$A")))
                (struct$c (or exec
                              (symbolicate$ pkg-witness struct "$C")))
                (recognizer (or recognizer
                                (symbolicate$ pkg-witness struct (make-predicate-suffix struct))))
                (creator (or creator
                             (symbolicate$ pkg-witness "CREATE-" struct)))
                (fixer (or fixer
                           (symbolicate$ pkg-witness struct "-FIX"))))

           `(progn
              (defstruct$c ,struct$c
                ,@(loop$ :for field :in fields
                        :as element-type :in element-types
                        :as element-type-supplied-p :in element-type-supplies
                        :as initial-element :in initial-elements
                        :as initial-element-supplied-p :in initial-element-supplies
                        :collect `(,field ,@(and element-type-supplied-p
                                                 `(:element-type ,element-type))
                                          ,@(and initial-element-supplied-p
                                                 `(:initial-element ,initial-element))))
                ,@(and ,inline-supplied-p
                       `(:inline ,inline))
                ,@(and memoizable
                       `(:memoizable ,memoizable))
                ,@(and executable
                       `(:executable ,executable))
                ,@(and ,pkg-witness-supplied-p
                       `(:pkg-witness ,pkg-witness))
                :debug ,debug)

              (defstruct$a ,struct$a
                ,@(loop$ :for field :in fields
                        :as recognizer :in recognizers
                        :as fixer :in fixers
                        :as equiv :in equivs
                        :as element-type :in element-types
                        :as stobj-property :in stobj-property-list
                        :as initial-element :in initial-elements
                        :as initial-element-supplied-p :in initial-element-supplies
                        :collect `(,field ,@(and recognizer
                                                 `(:recognizer ,recognizer))
                                          ,@(and fixer
                                                 `(:fixer ,fixer))
                                          ,@(and equiv
                                                 `(:equiv ,equiv))
                                          ,@(and stobj-property
                                                 `(:stobj ,element-type))
                                          ,@(and initial-element-supplied-p
                                                 `(:initial-element ,initial-element))))
                ,@(and ,pkg-witness-supplied-p
                       `(:pkg-witness ,pkg-witness))
                :debug ,debug)

              (defstruct$corr ,struct
                :logic ,struct$a
                :exec ,struct$c
                ,@(and ,pkg-witness-supplied-p
                       `(:pkg-witness ,pkg-witness))
                :debug ,debug)

              (defstruct$abs ,struct
                ,@(loop$ :for field :in fields
                        :as accessor :in accessors
                        :as updater :in updaters
                        :as element-type :in element-types
                        :as stobj-property :in stobj-property-list
                        :collect `(,field ,@(and accessor
                                                 `(:accessor ,accessor))
                                          ,@(and updater
                                                 `(:updater ,updater))
                                          ,@(and stobj-property
                                                 `(:stobj ,element-type))))
                :logic ,struct$a
                :exec ,struct$c
                :recognizer ,recognizer
                :creator ,creator
                :fixer ,fixer
                ,@(and executable
                       `(:executable ,executable))
                ,@(and ,pkg-witness-supplied-p
                       `(:pkg-witness ,pkg-witness))
                :debug ,debug)

              (defmacro ,(symbolicate$ pkg-witness "THE-" struct) (,struct)
                (declare (xargs :guard (symbolp ,struct)))
                `(mbe :logic ,(list ',fixer ,struct)
                      :exec ,,struct))

              (in-theory
                (disable ,(symbolicate$ (if ,pkg-witness-supplied-p
                                            pkg-witness
                                            struct$c)
                                        struct$c
                                        "-THEORY")))))))))
