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
(include-book "table-c")
(include-book "table-a")
(include-book "table-abs")


;;;; `DEFTABLE'
(defmacro deftable
    (name test
     &key
       (logic 'nil)
       (exec 'nil)

       (size 'nil size-supplied-p)

       (key-recognizer 'nil key-recognizer-supplied-p)
       (key-fixer 'nil key-fixer-supplied-p)
       (key-equiv 'nil key-equiv-supplied-p)

       (keys-recognizer 'nil keys-recognizer-supplied-p)
       (keys-fixer 'nil keys-fixer-supplied-p)
       (keys-equiv 'nil keys-equiv-supplied-p)

       (val-type 't val-type-supplied-p)
       (default-val 'nil default-val-supplied-p)
       (val-recognizer 'nil val-recognizer-supplied-p)
       (val-fixer 'nil val-fixer-supplied-p)
       (val-equiv 'nil val-equiv-supplied-p)

       (inline 't inline-supplied-p)
       (memoizable 'nil memoizable-supplied-p)
       (executable 'nil executable-supplied-p)
       (attachable 'nil attachable-supplied-p)

       (recognizer 'nil recognizer-supplied-p)
       (creator 'nil creator-supplied-p)
       (clear 'nil clear-supplied-p)
       (fixer 'nil fixer-supplied-p)
       (equiv 'nil equiv-supplied-p)
       (accessor 'nil accessor-supplied-p)
       (updater 'nil updater-supplied-p)
       (boundp 'nil boundp-supplied-p)
       (getp 'nil getp-supplied-p)
       (remover 'nil remover-supplied-p)
       (count 'nil count-supplied-p)
       (keys 'nil keys-supplied-p)
       (init 'nil init-supplied-p)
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
            (test ',test)
            (size ',size)

            (recognizer ',recognizer)
            (creator ',creator)
            (clear ',clear)
            (fixer ',fixer)
            (equiv ',equiv)
            (accessor ',accessor)
            (updater ',updater)
            (boundp ',boundp)
            (getp ',getp)
            (remover ',remover)
            (count ',count)
            (keys ',keys)
            (init ',init)
            (copy ',copy)
            (export ',export)
            (import ',import)

            (inline ',inline)
            (memoizable ',memoizable)
            (executable ',executable)
            (attachable ',attachable)

            (key-recognizer ',key-recognizer)
            (key-fixer ',key-fixer)
            (key-equiv ',key-equiv)

            (keys-recognizer ',keys-recognizer)
            (keys-fixer ',keys-fixer)
            (keys-equiv ',keys-equiv)

            (val-type ',val-type)
            (val-type$a (and (symbolp val-type)
                             (getpropc val-type 'acl2::stobj)
                             (access stobj$abs-property val-type :name$a)))
            (default-val ',default-val)
            (val-recognizer ',val-recognizer)
            (val-fixer ',val-fixer)
            (val-equiv ',val-equiv)

            (debug ',debug))

         `(progn
            (deftable$c ,name$c ,test
              ,@(and ,size-supplied-p
                     `(:size ,size))
              ,@(and ,val-type-supplied-p
                     `(:element-type ,val-type))
              ,@(and ,default-val-supplied-p
                     `(:default-value ,default-val))
              ,@(and ,inline-supplied-p
                     `(:inline ,inline))
              ,@(and ,memoizable-supplied-p
                     `(:memoizable ,memoizable))
              ,@(and ,pkg-witness-supplied-p
                     `(:pkg-witness ,pkg-witness))
              ,@(and ,debug-supplied-p
                     `(:debug ,debug)))

            (deftable$a ,name$a
              ,@(and ,key-recognizer-supplied-p
                     `(:key-recognizer ,key-recognizer))
              ,@(and ,key-fixer-supplied-p
                     `(:key-fixer ,key-fixer))
              ,@(and ,key-equiv-supplied-p
                     `(:key-equiv ,key-equiv))
              ,@(and ,keys-recognizer-supplied-p
                     `(:keys-recognizer ,keys-recognizer))
              ,@(and ,keys-fixer-supplied-p
                     `(:keys-fixer ,keys-fixer))
              ,@(and ,keys-equiv-supplied-p
                     `(:keys-equiv ,keys-equiv))
              ,@(and ,val-type-supplied-p
                     val-type$a
                     `(:val-type ,val-type$a))
              ,@(and ,default-val-supplied-p
                     `(:default-val ,default-val))
              ,@(and ,val-recognizer-supplied-p
                     `(:val-recognizer ,val-recognizer))
              ,@(and ,val-fixer-supplied-p
                     `(:val-fixer ,val-fixer))
              ,@(and ,val-equiv-supplied-p
                     `(:val-equiv ,val-equiv))
              ,@(and ,pkg-witness-supplied-p
                     `(:pkg-witness ,pkg-witness))
              ,@(and ,debug-supplied-p
                     `(:debug ,debug)))

            (deftable$abs ,name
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
                ,@(and ,accessor-supplied-p
                       `(:accessor ,accessor))
                ,@(and ,updater-supplied-p
                       `(:updater ,updater))
                ,@(and ,boundp-supplied-p
                       `(:boundp ,boundp))
                ,@(and ,getp-supplied-p
                       `(:getp ,getp))
                ,@(and ,remover-supplied-p
                       `(:remover ,remover))
                ,@(and ,count-supplied-p
                       `(:count ,count))
                ,@(and ,keys-supplied-p
                       `(:keys ,keys))
                ,@(and ,init-supplied-p
                       `(:init ,init))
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
