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

(include-book "oset-defuns")

(encapsulate ()
  (local
    (include-book "kestrel/fty/set" :dir :system))

  (local
    (include-book "std/util/defredundant" :dir :system))

  (make-event
    `(std::defredundant
       :names (sfix-produces-set
               sfix-set-identity)))

  (defthm sfix-when-not-setp
    (implies (not (setp x))
             (equal (sfix x) ())))

  (defthm sequiv-when-equal-sfix
    (implies (equal (sfix x) (sfix y))
             (sequiv x y)))

  (defthm sequiv-when-setp
    (implies (and (setp x)
                  (setp y))
             (equal (sequiv x y)
                    (equal x y))))

  (make-event
    `(std::defredundant
       :names (sequiv-implies-equal-sfix-1
               sfix-under-sequiv)))

  (defthm emptyp-when-not-setp
    (implies (not (setp x))
             (emptyp x))
    :rule-classes
    ((:rewrite :corollary (implies (not (setp x))
                                   (equal (emptyp x) t)))
     :forward-chaining))

  (defthm sequiv-when-emptyp
    (and (implies (emptyp x)
                  (sequiv x ()))
         (implies (emptyp y)
                  (sequiv () y)))
    :rule-classes
    ((:forward-chaining :corollary (implies (emptyp x)
                                            (sequiv x ())))
     (:forward-chaining :corollary (implies (emptyp y)
                                            (sequiv () y)))))

  (defthm sequiv-nil-when-setp
    (and (implies (and (sequiv x ())
                       (setp x))
                  (equal x ()))
         (implies (and (sequiv () y)
                       (setp y))
                  (equal y ())))
    :rule-classes
    ((:forward-chaining :corollary (implies (and (sequiv x ())
                                                 (setp x))
                                            (equal x ())))
     (:forward-chaining :corollary (implies (and (sequiv () y)
                                                 (setp y))
                                            (equal y ()))))))

(in-theory
  (acl2::disable setp
                 sfix
                 sequiv
                 emptyp))
