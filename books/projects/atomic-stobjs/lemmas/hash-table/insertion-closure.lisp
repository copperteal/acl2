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


(in-package "SET")
(set-verify-guards-eagerness 2)

(include-book "std/osets/top" :dir :system)


(defstub ic-eltp (*) => *)

(defun ic-setp (x)
  (declare (xargs :guard (setp x)))
  (if (emptyp x)
      t
      (and (ic-eltp (head x))
           (ic-setp (tail x)))))

(encapsulate (((ic-prop *) => *))
  (local
    (defun ic-prop (x)
      (declare (xargs :guard t
                      :verify-guards nil)
               (ignore x))
      t))

  (defthm ic-prop-when-emptyp
    (implies (emptyp x)
             (ic-prop x)))

  (defthm ic-prop-of-insert
    (implies (and (ic-eltp a)
                  (ic-prop x))
             (ic-prop (insert a x)))))

(local
  (defthm insertion-closure-lemma-1
    (implies (and (not (emptyp x))
                  (ic-eltp (head x))
                  (ic-prop (tail x))
                  (ic-setp (tail x)))
             (ic-prop x))
    :hints
    (("Goal"
      :in-theory (disable ic-prop-of-insert)
      :use ((:instance ic-prop-of-insert
                       (a (head x))
                       (x (tail x))))))))

(local
  (defthm insertion-closure-lemma-2
    (implies (ic-setp x)
             (ic-prop x))
    :rule-classes nil))

(defstub ic-set () => *)

(defthm insertion-closure
  (implies (ic-setp (ic-set))
           (ic-prop (ic-set)))
  :hints
  (("Goal"
    :use ((:instance insertion-closure-lemma-2
                     (x (ic-set)))))))
