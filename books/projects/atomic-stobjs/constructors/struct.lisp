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

(include-book "std/util/bstar" :dir :system)

(include-book "../utilities/top")
(include-book "struct-c")
(include-book "struct-a")
(include-book "struct-abs")


;;;; Constants
(defconst *defstruct/field-keywords*
  '(:field-type :initial-value
    :recognizer :fixer :equiv :accessor :updater))

(defconst *defstruct/body-keywords*
  '(:logic :exec
    :recognizer :creator :clear :fixer :equiv :view
    :copy :exportp :export :import
    :inline :memoizable :executable :attachable
    :pkg-witness :debug))


;;;; `DEFSTRUCT/PARSE-FIELD-DESCRIPTOR'
(defun defstruct/parse-field-descriptor (form name pkg-witness state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (consp form)
                              (legal-variablep name)
                              (pkg-witness-p pkg-witness)))
           (ignore name pkg-witness state))
  (b* (((cons field-name kvl) form)
       ((unless (and (keyword-value-listp kvl)
                     (subsetp (evens kvl) *defstruct/field-keywords* :test 'eq)))
        (mv-er 8 hard 'defstruct
               "Invalid field descriptor: ~x0.~%~
                The valid field keywords are ~x1"
               form *defstruct/field-keywords*))

       (field-type (assoc-keyword :field-type kvl))
       (initial-value (assoc-keyword :initial-value kvl))
       (recognizer (assoc-keyword :recognizer kvl))
       (fixer (assoc-keyword :fixer kvl))
       (equiv (assoc-keyword :equiv kvl))
       (accessor (assoc-keyword :accessor kvl))
       (updater (assoc-keyword :updater kvl)))
    (mv field-name field-type initial-value
        recognizer fixer equiv accessor updater)))


;;;; `DEFSTRUCT/PARSE-FIELD-DESCRIPTORS-ACC'
(defun defstruct/parse-field-descriptors-acc
    ;; NOTE: This function returns its values reversed relative to FDS.
    (fds name pkg-witness state
     field-names field-types initial-values
     recognizers fixers equivs accessors updaters)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (alistp fds)
                              (legal-variablep name)
                              (pkg-witness-p pkg-witness)
                              (true-listp field-names)
                              (true-listp field-types)
                              (true-listp initial-values)
                              (true-listp recognizers)
                              (true-listp fixers)
                              (true-listp equivs)
                              (true-listp accessors)
                              (true-listp updaters))))
  (b* (((when (or (endp fds)
                  (atom (car fds))))
        (mv field-names field-types initial-values
            recognizers fixers equivs accessors updaters))
       ((mv field-name field-type initial-value
            recognizer fixer equiv accessor updater)
        (defstruct/parse-field-descriptor (car fds) name pkg-witness state)))
    (defstruct/parse-field-descriptors-acc
        (cdr fds) name pkg-witness state
        (cons field-name field-names)
        (cons field-type field-types)
        (cons initial-value initial-values)
        (cons recognizer recognizers)
        (cons fixer fixers)
        (cons equiv equivs)
        (cons accessor accessors)
        (cons updater updaters))))


;;;; `DEFSTRUCT/PARSE-FIELD-DESCRIPTORS'
(defun defstruct/parse-field-descriptors (fds name pkg-witness state)
  ;; NOTE: This function returns its values reversed relative to FDS.
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (and (alistp fds)
                              (legal-variablep name)
                              (pkg-witness-p pkg-witness))))
  (defstruct/parse-field-descriptors-acc
      fds name pkg-witness state
      () () () ()
      () () () ()))


;;;; `DEFSTRUCT/SPLIT-BODY-ACC'
(defun defstruct/split-body-acc (body kvl fds)
  ;; NOTE: This function returns its values reversed relative to BODY.
  (declare (xargs :mode :program
                  :guard (and (true-listp body)
                              (keyword-value-listp kvl)
                              (alistp fds))))
  (cond
    ((endp body)
     (mv kvl fds))
    ((atom (car body))
     (defstruct/split-body-acc
         (cddr body) (list* (first body) (second body) kvl) fds))
    (t
     (defstruct/split-body-acc
         (cdr body) kvl (cons (car body) fds)))))


;;;; `DEFSTRUCT/SPLIT-BODY'
(defun defstruct/split-body (body)
  ;; NOTE: This function returns its values reversed relative to BODY.
  (declare (xargs :mode :program
                  :guard (true-listp body)))
  (defstruct/split-body-acc body () ()))


;;;; `DEFSTRUCT/PARSE-FORM'
(defun defstruct/parse-form (form state)
  (declare (xargs :mode :program
                  :stobjs state
                  :guard (true-listp form)))
  (b* (((list* & name body) form)
       ((mv kvl fds) (defstruct/split-body body))
       ((unless (and (keyword-value-listp kvl)
                     (subsetp (evens kvl) *defstruct/body-keywords* :test 'eq)))
        (mv-er 26 hard 'defstruct
               "Invalid form: ~x0.~%~
                The valid body keywords are ~x1"
               form *defstruct/body-keywords*))

       (pkg-witness (let ((suppliedp (assoc-keyword :pkg-witness kvl)))
                      (pkg-witness-fix (if suppliedp
                                           (second suppliedp)
                                           (current-package state)))))

       (name$c (let ((exec (assoc-keyword :logic kvl)))
                 (if exec
                     (second exec)
                     (symbolicate$ pkg-witness name "$C"))))
       (name$a (let ((exec (assoc-keyword :logic kvl)))
                 (if exec
                     (second exec)
                     (symbolicate$ pkg-witness name "$A"))))

       (recognizer (assoc-keyword :recognizer kvl))
       (creator (assoc-keyword :creator kvl))
       (clear (assoc-keyword :clear kvl))
       (fixer (assoc-keyword :fixer kvl))
       (equiv (assoc-keyword :equiv kvl))
       (view (assoc-keyword :view kvl))
       (copy (assoc-keyword :copy kvl))
       (export (assoc-keyword :export kvl))
       (import (assoc-keyword :import kvl))

       (inline (assoc-keyword :inline kvl))
       (memoizable (assoc-keyword :memoizable kvl))
       (executable (assoc-keyword :executable kvl))
       (attachable (assoc-keyword :attachable kvl))

       (debug (assoc-keyword :debug kvl))

       ((mv field-names field-types initial-values
            recognizers fixers equivs accessors updaters)
        (defstruct/parse-field-descriptors fds name pkg-witness state)))

    (mv name name$c name$a
        recognizer creator clear fixer equiv view
        field-names field-types initial-values
        recognizers fixers equivs accessors updaters
        copy export import
        inline memoizable executable attachable
        pkg-witness debug)))


;;;; `DEFSTRUCT'
(defmacro defstruct
    (&whole form
       name
     &body body)
  (declare (xargs :guard t)
           (ignore name))
  (b* (((mv kvl &)
        (defstruct/split-body body))
       (debug (let ((debug (assoc-keyword :debug kvl)))
                (and debug
                     (second debug)))))
    `(with-output
       ,@(and (not debug)
              *constructor-output*)

       (make-event
         (b* (((mv name name$c name$a
                   recognizer creator clear fixer equiv view
                   field-names field-types initial-values
                   recognizers fixers equivs accessors updaters
                   copy export import
                   inline memoizable executable attachable
                   pkg-witness debug)
               (defstruct/parse-form ',form state))
              (world (w state))
              (field-types$a (loop$ :for field-type :in field-types
                                   :collect (and field-type
                                                 (symbolp (second field-type))
                                                 (getprop (second field-type) 'acl2::stobj
                                                          nil 'current-acl2-world
                                                          world)
                                                 (access stobj$abs-property field-type :name$a)))))

           `(progn
              (defstruct$c ,name$c
                ,@(loop$ :for name :in field-names
                        :as type :in field-types
                        :as value :in initial-values
                        :collect `(,name ,@(and type
                                                `(:element-type ,(second type)))
                                         ,@(and value
                                                `(:initial-value ,(second value)))))
                ,@(and inline
                       `(:inline ,(second inline)))
                ,@(and memoizable
                       `(:memoizable ,(second memoizable)))
                :pkg-witness ,pkg-witness
                ,@(and debug
                       `(:debug ,(second debug))))

              (defstruct$a ,name$a
                ,@(loop$ :for name :in field-names
                        :as type$a :in field-types$a
                        :as value :in initial-values
                        :as recognizer :in recognizers
                        :as fixer :in fixers
                        :as equiv :in equivs
                        :collect `(,name ,@(and type$a
                                                `(:field-type ,type$a))
                                         ,@(and value
                                                `(:initial-value ,(second value)))
                                         ,@(and recognizer
                                                `(:recognizer ,(second recognizer)))
                                         ,@(and fixer
                                                `(:fixer ,(second fixer)))
                                         ,@(and equiv
                                                `(:equiv ,(second equiv)))))
                :pkg-witness ,pkg-witness
                ,@(and debug
                       `(:debug ,(second debug))))

              (defstruct$abs ,name
                :logic ,name$a
                :exec ,name$c
                ,@(loop$ :for name :in field-names
                        :as type$a :in field-types$a
                        :as value :in initial-values
                        :as accessor :in accessors
                        :as updater :in updaters
                        :as fixer :in fixers
                        :as equiv :in equivs
                        :collect `(,name ,@(and accessor
                                                `(:accessor ,(second accessor)))
                                         ,@(and updater
                                                `(:updater ,(second updater)))))
                ,@(and recognizer
                       `(:recognizer ,(second recognizer)))
                ,@(and creator
                       `(:creator ,(second creator)))
                ,@(and clear
                       `(:clear ,(second clear)))
                ,@(and fixer
                       `(:fixer ,(second fixer)))
                ,@(and equiv
                       `(:equiv ,(second equiv)))
                ,@(and view
                       `(:view ,(second view)))
                ,@(and copy
                       `(:copy ,(second copy)))
                ,@(and export
                       `(:export ,(second export)))
                ,@(and import
                       `(:import ,(second import)))
                ,@(and executable
                       `(:executable ,(second executable)))
                ,@(and attachable
                       `(:attachable ,(second attachable)))
                ,@(and pkg-witness
                       `(:pkg-witness ,pkg-witness))
                ,@(and debug
                       `(:debug ,(second debug))))))))))
