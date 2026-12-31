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

(include-book "../utilities/top")


;;;; `DEFCONGRUENT/VECTOR-EXPORTS'
(defun defcongruent/vector-exports (%name pkg-witness
                                    vector$c-property vector$a-property)
  (declare (xargs :mode :program
                  :guard (and (legal-variablep %name)
                              (pkg-witness-p pkg-witness)
                              (vector$c-property-p vector$c-property)
                              (vector$a-property-p vector$a-property))))
  (b* ((length$c (access vector$c-property vector$c-property :length))
       (resizer$c (access vector$c-property vector$c-property :resizer))
       (accessor$c (access vector$c-property vector$c-property :accessor))
       (updater$c (access vector$c-property vector$c-property :updater))

       (length$a (access vector$a-property vector$a-property :length))
       (resizer$a (access vector$a-property vector$a-property :resizer))
       (accessor$a (access vector$a-property vector$a-property :accessor))
       (updater$a (access vector$a-property vector$a-property :updater))

       (length (symbolicate$ pkg-witness %name "-LEN"))
       (resizer (symbolicate$ pkg-witness %name "-RSZ"))
       (accessor (symbolicate$ pkg-witness %name "-REF"))
       (updater (symbolicate$ pkg-witness %name "-SET"))

       (element-type$a (access vector$a-property vector$a-property :element-type)))
    `((,length :logic ,length$a
               :exec ,length$c)
      (,resizer :logic ,resizer$a
                :exec ,resizer$c)
      (,accessor :logic ,accessor$a
                 :exec ,accessor$c
                 ,@(and element-type$a
                        `(:updater ,updater)))
      (,updater :logic ,updater$a
                :exec ,updater$c))))


;;;; `DEFCONGRUENT/TABLE-EXPORTS'
(defun defcongruent/table-exports (%name pkg-witness
                                   table$c-property table$a-property)
  (declare (xargs :mode :program
                  :guard (and (legal-variablep %name)
                              (pkg-witness-p pkg-witness)
                              (table$c-property-p table$c-property)
                              (table$a-property-p table$a-property))))
  (b* ((accessor$c (access table$c-property table$c-property :accessor))
       (updater$c (access table$c-property table$c-property :updater))
       (boundp$c (access table$c-property table$c-property :boundp))
       (getp$c (access table$c-property table$c-property :getp))
       (remover$c (access table$c-property table$c-property :remover))
       (count$c (access table$c-property table$c-property :count))
       (keys$c (access table$c-property table$c-property :keys))
       (clear$c (access table$c-property table$c-property :clear))
       (init$c (access table$c-property table$c-property :init))

       (accessor$a (access table$a-property table$a-property :accessor))
       (updater$a (access table$a-property table$a-property :updater))
       (boundp$a (access table$a-property table$a-property :boundp))
       (getp$a (access table$a-property table$a-property :getp))
       (remover$a (access table$a-property table$a-property :remover))
       (count$a (access table$a-property table$a-property :count))
       (keys$a (access table$a-property table$a-property :keys))
       (clear$a (access table$a-property table$a-property :clear))
       (init$a (access table$a-property table$a-property :init))

       (accessor (symbolicate$ pkg-witness %name "-GET"))
       (updater (symbolicate$ pkg-witness %name "-PUT"))
       (boundp (symbolicate$ pkg-witness %name "-BNDP"))
       (getp (symbolicate$ pkg-witness %name "-GETP"))
       (remover (symbolicate$ pkg-witness %name "-REM"))
       (count (symbolicate$ pkg-witness %name "-CNT"))
       (keys (symbolicate$ pkg-witness %name "-KEYS"))
       (clear (symbolicate$ pkg-witness %name "-CLR"))
       (init (symbolicate$ pkg-witness %name "-INIT"))

       (val-type$a (access table$a-property table$a-property :val-type)))
    `((,accessor :logic ,accessor$a
                 :exec ,accessor$c
                 ,@(and val-type$a
                        `(:updater ,updater)))
      (,updater :logic ,updater$a
                :exec ,updater$c)
      (,boundp :logic ,boundp$a
               :exec ,boundp$c)
      (,getp :logic ,getp$a
             :exec ,getp$c)
      (,remover :logic ,remover$a
                :exec ,remover$c)
      (,count :logic ,count$a
              :exec ,count$c)
      (,keys :logic ,keys$a
             :exec ,keys$c)
      (,clear :logic ,clear$a
              :exec ,clear$c)
      (,init :logic ,init$a
             :exec ,init$c))))


;;;; `DEFCONGRUENT/STRUCT-EXPORTS'
(defun defcongruent/struct-exports (%name pkg-witness
                                    struct$c-property struct$a-property)
  (declare (xargs :mode :program
                  :guard (and (legal-variablep %name)
                              (pkg-witness-p pkg-witness)
                              (struct$c-property-p struct$c-property)
                              (struct$a-property-p struct$a-property))))
  (b* ((accessors$c (access struct$c-property struct$c-property :accessors))
       (updaters$c (access struct$c-property struct$c-property :updaters))

       (accessors$a (access struct$a-property struct$a-property :accessors))
       (updaters$a (access struct$a-property struct$a-property :updaters))

       (fields (access struct$c-property struct$c-property :fields))
       (accessors (loop$ :for field :in fields
                        :collect (symbolicate$ pkg-witness %name "-" field)))
       (updaters (loop$ :for accessor :in accessors
                       :collect (symbolicate$ pkg-witness accessor "-SET")))

       (field-types$a (access struct$a-property struct$a-property :field-types)))
    (append
     (loop$ :for accessor :in accessors
           :as accessor$c :in accessors$c
           :as accessor$a :in accessors$a
           :as field-type$a :in field-types$a
           :as updater :in updaters
           :collect `(,accessor :logic ,accessor$a
                                :exec ,accessor$c
                                ,@(and field-type$a
                                       `(:updater ,updater))))
     (loop$ :for updater :in updaters
           :as updater$c :in updaters$c
           :as updater$a :in updaters$a
           :collect `(,updater :logic ,updater$a
                               :exec ,updater$c)))))


;;;; `DEFCONGRUENT'
(defmacro defcongruent (%name name
                        &key
                          (executable 'nil)
                          (attachable 'nil)
                          (pkg-witness 'nil pkg-witness-supplied-p)
                          (debug 'nil))
  (declare (xargs :guard (and (legal-variablep %name)
                              (legal-variablep name)
                              (booleanp executable)
                              (booleanp attachable)
                              (or (symbolp pkg-witness)
                                  (stringp pkg-witness))
                              (booleanp debug))))

  `(with-output
     ,@(and (not debug)
            *constructor-output*)

     (make-event
       (b* ((%name ',%name)
            (name ',name)
            (executable ',executable)
            (attachable ',attachable)
            (pkg-witness (pkg-witness-fix (if ',pkg-witness-supplied-p
                                              ',pkg-witness
                                              (current-package state))))
            (debug ',debug)
            (stobj-property (getpropc name 'acl2::stobj))
            ((unless stobj-property)
             (prog2$
               (er hard 'defcongruent
                   "~x0 is not a stobj." name)
               (mv t nil state)))
            (world (w state))
            (stobj$abs-property (stobj$abs-property name world))
            ((unless stobj$abs-property)
             (prog2$
               (er hard 'defcongruent
                   "ATOMIC-STOBJS::DEFCONGRUENT only supports cloning ~
                    abstract stobjs constructed using the atomic-stobjs ~
                    library. ~x0 is not one of them.  Consider using ~
                    STOBJS::DEFSTOBJ-CLONE instead."
                   name)
               (mv t nil state)))
            (name$c (access stobj$abs-property stobj$abs-property :name$c))
            (stobj$c-property (stobj$c-property name$c world))
            (recognizer$c (access stobj$c-property stobj$c-property :recognizer))
            (creator$c (access stobj$c-property stobj$c-property :creator))
            (name$a (access stobj$abs-property stobj$abs-property :name$a))
            (stobj$a-property (stobj$a-property name$a world))
            (recognizer$a (access stobj$a-property stobj$a-property :recognizer))
            (creator$a (access stobj$a-property stobj$a-property :creator))
            (recognizer (symbolicate$ pkg-witness %name (make-predicate-suffix %name)))
            (creator (symbolicate$ pkg-witness "CREATE-" %name))
            (exports (case (access stobj$abs-property stobj$abs-property :type)
                       (vector$abs-property
                        (defcongruent/vector-exports %name pkg-witness
                          stobj$c-property stobj$a-property))
                       (table$abs-property
                        (defcongruent/table-exports %name pkg-witness
                          stobj$c-property stobj$a-property))
                       (struct$abs-property
                        (defcongruent/struct-exports %name pkg-witness
                          stobj$c-property stobj$a-property))
                       (t
                        (illegal 'defcongruent
                                 "~x0 is not an instance of ~x1."
                                 stobj$abs-property 'stobj$abs-property)))))
         `(defabsstobj ,%name
            :foundation ,name$c
            :congruent-to ,name
            :recognizer (,recognizer :logic ,recognizer$a
                                     :exec ,recognizer$c)
            :creator (,creator :logic ,creator$a
                               :exec ,creator$c)
            :non-executable ,(not executable)
            :attachable ,attachable
            :exports ,exports)))))
