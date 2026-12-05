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

(include-book "nat-defuns")

(encapsulate ()
  (local
    (include-book "std/basic/nfix" :dir :system))

  (local
    (include-book "std/basic/arith-equiv-defs" :dir :system))

  (local
    (include-book "std/util/defredundant" :dir :system))

  (make-event
    `(std::defredundant
       :names (natp-of-nfix
               nfix-when-natp)))

  (defthm nfix-when-not-natp
    (implies (not (natp x))
             (equal (nfix x) 0)))

  (defthm nat-equiv-when-equal-nfix
    (implies (equal (nfix x) (nfix y))
             (nat-equiv x y)))

  (defthm nat-equiv-when-natp
    (implies (and (natp x)
                  (natp y))
             (equal (nat-equiv x y)
                    (equal x y))))

  (make-event
    `(std::defredundant
       :names (nat-equiv-implies-equal-nfix-1
               nfix-under-nat-equiv
               nat-equiv-implies-equal-zp-1)))

  (defthm zp-when-not-natp
    (implies (not (natp x))
             (zp x))
    :rule-classes
    ((:rewrite :corollary (implies (not (natp x))
                                   (equal (zp x) t)))
     :forward-chaining))

  (defthm nat-equiv-when-zp
    (and (implies (zp x)
                  (nat-equiv x 0))
         (implies (zp y)
                  (nat-equiv 0 y)))
    :rule-classes
    ((:forward-chaining :corollary (implies (zp x)
                                            (nat-equiv x 0)))
     (:forward-chaining :corollary (implies (zp y)
                                            (nat-equiv 0 y)))))

  (defthm nat-equiv-0-when-natp
    (and (implies (and (nat-equiv x 0)
                       (natp x))
                  (equal x 0))
         (implies (and (nat-equiv 0 y)
                       (natp y))
                  (equal y 0)))
    :rule-classes
    ((:forward-chaining :corollary (implies (and (nat-equiv x 0)
                                                 (natp x))
                                            (equal x 0)))
     (:forward-chaining :corollary (implies (and (nat-equiv 0 y)
                                                 (natp y))
                                            (equal y 0))))))

(defcong nat-equiv equal (nth n l) 1)

(in-theory
  (disable natp
           nfix
           nat-equiv
           zp))
