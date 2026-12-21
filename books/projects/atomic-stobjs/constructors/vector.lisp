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
(include-book "vector-c")
(include-book "vector-a")
(include-book "vector-abs")


;;;; `DEFVECTOR'
(defmacro defvector
    (name dimensions
     &key
       (logic 'nil)
       (exec 'nil)

       (element-type 't element-type-supplied-p)
       (initial-element 'nil initial-element-supplied-p)
       (weaken-element-type 'nil weaken-element-type-supplied-p)
       (element-recognizer 'nil element-recognizer-supplied-p)
       (element-fixer 'nil element-fixer-supplied-p)
       (element-equiv 'nil element-equiv-supplied-p)
       (resizable 't resizable-supplied-p)

       (inline 't inline-supplied-p)
       (memoizable 'nil memoizable-supplied-p)
       (executable 'nil executable-supplied-p)
       (attachable 'nil attachable-supplied-p)

       (recognizer 'nil recognizer-supplied-p)
       (creator 'nil creator-supplied-p)
       (clear 'nil clear-supplied-p)
       (fixer 'nil fixer-supplied-p)
       (equiv 'nil equiv-supplied-p)
       (length 'nil length-supplied-p)
       (resizer 'nil resizer-supplied-p)
       (accessor 'nil accessor-supplied-p)
       (updater 'nil updater-supplied-p)
       (copy 'nil copy-supplied-p)
       (export 'nil export-supplied-p)
       (import 'nil import-supplied-p)

       (pkg-witness 'nil pkg-witness-supplied-p)
       (debug 'nil debug-supplied-p))

  (declare (xargs :guard t))
  `(with-output
     ,@(and (not debug)
            *constructor-output*)

     (make-event
       (b* ((pkg-witness (pkg-witness-fix (if (and ',pkg-witness-supplied-p
                                                   (symbolp ',pkg-witness))
                                              ',pkg-witness
                                              (current-package state))))
            (name ',name)
            (name$c (or ',exec
                        (symbolicate$ pkg-witness name "$C")))
            (name$a (or ',logic
                        (symbolicate$ pkg-witness name "$A")))
            (dimensions ',dimensions)

            (recognizer ',recognizer)
            (creator ',creator)
            (clear ',clear)
            (fixer ',fixer)
            (equiv ',equiv)
            (length ',length)
            (resizer ',resizer)
            (accessor ',accessor)
            (updater ',updater)
            (copy ',copy)
            (export ',export)
            (import ',import)

            (resizable ',resizable)
            (inline ',inline)
            (memoizable ',memoizable)
            (executable ',executable)
            (attachable ',attachable)

            (element-type ',element-type)
            (element-type$a (and (symbolp element-type)
                                 (getpropc element-type 'acl2::stobj)
                                 (access stobj$abs-property element-type :name$a)))
            (initial-element ',initial-element)
            (weaken-element-type ',weaken-element-type)
            (element-recognizer ',element-recognizer)
            (element-fixer ',element-fixer)
            (element-equiv ',element-equiv)

            (debug ',debug))

         `(progn
            (defvector$c ,name$c ,dimensions
              ,@(and ,element-type-supplied-p
                     `(:element-type ,element-type))
              ,@(and ,weaken-element-type-supplied-p
                     `(:weaken-element-type ,weaken-element-type))
              ,@(and ,initial-element-supplied-p
                     `(:initial-element ,initial-element))
              ,@(and ,resizable-supplied-p
                     `(:resizable ,resizable))
              ,@(and ,inline-supplied-p
                     `(:inline ,inline))
              ,@(and ,memoizable-supplied-p
                     `(:memoizable ,memoizable))
              ,@(and ,pkg-witness-supplied-p
                     `(:pkg-witness ,pkg-witness))
              ,@(and ,debug-supplied-p
                     `(:debug ,debug)))

            (defvector$a ,name$a ,dimensions
              ,@(and ,element-type-supplied-p
                     element-type$a
                     `(:element-type ,element-type$a))
              ,@(and ,initial-element-supplied-p
                     `(:initial-element ,initial-element))
              ,@(and ,element-recognizer-supplied-p
                     `(:element-recognizer ,element-recognizer))
              ,@(and ,element-fixer-supplied-p
                     `(:element-fixer ,element-fixer))
              ,@(and ,element-equiv-supplied-p
                     `(:element-equiv ,element-equiv))
              ,@(and ,resizable-supplied-p
                     `(:resizable ,resizable))
              ,@(and ,pkg-witness-supplied-p
                     `(:pkg-witness ,pkg-witness))
              ,@(and ,debug-supplied-p
                     `(:debug ,debug)))

            (defvector$abs ,name
              :logic ,name$a
              :exec ,name$c
              ,@(and ,recognizer-supplied-p
                     `(:recognizer ,recognizer))
              ,@(and ,creator-supplied-p
                     `(:creator ,creator))
              ,@(and ,clear-supplied-p
                     `(:clear ,clear))
              ,@(and ,fixer-supplied-p
                     `(:fixer ,fixer))
              ,@(and ,equiv-supplied-p
                     `(:equiv ,equiv))
              ,@(and ,length-supplied-p
                     `(:length ,length))
              ,@(and ,resizer-supplied-p
                     `(:resizer ,resizer))
              ,@(and ,accessor-supplied-p
                     `(:accessor ,accessor))
              ,@(and ,updater-supplied-p
                     `(:updater ,updater))
              ,@(and ,copy-supplied-p
                     `(:copy ,copy))
              ,@(and ,export-supplied-p
                     `(:export ,export))
              ,@(and ,import-supplied-p
                     `(:import ,import))
              ,@(and ,executable-supplied-p
                     `(:executable ,executable))
              ,@(and ,attachable-supplied-p
                     `(:attachable ,attachable))
              ,@(and ,pkg-witness-supplied-p
                     `(:pkg-witness ,pkg-witness))
              ,@(and ,debug-supplied-p
                     `(:debug ,debug))))))))
