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


(in-package "ACL2")

(encapsulate ()
  (local
    (include-book "std/lists/nthcdr" :dir :system))

  (local
    (include-book "std/lists/update-nth" :dir :system))

  (local
    (include-book "std/lists/nth" :dir :system))

  (local
    (include-book "std/util/defredundant" :dir :system))

  (make-event
    `(std::defredundant
       :names (rest-n
               nthcdr-of-update-nth
               nth-when-too-large))))


(defun nth-without-guard (n l)
  (declare (xargs :guard (natp n)))
  (if (atom l)
      nil
      (if (zp n)
          (car l)
          (nth-without-guard (- n 1) (cdr l)))))

(defthm nth-without-guard-rw
  (equal (nth-without-guard n l)
         (nth n l)))

(in-theory
  (disable nth-without-guard))


(defun update-nth-without-guard (key val l)
  (declare (type (integer 0 *) key))
  (let ((l (and (consp l) l)))
    (cond
      ((zp key)
       (cons val
             (cdr l)))
      (t (cons (car l)
               (update-nth-without-guard (1- key)
                                         val
                                         (cdr l)))))))

(defthm update-nth-without-guard-rw
  (equal (update-nth-without-guard key val l)
         (update-nth key val l)))

(in-theory
  (disable update-nth-without-guard))
