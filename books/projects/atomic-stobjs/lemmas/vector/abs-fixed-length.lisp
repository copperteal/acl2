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


(in-package "LEM/VECTOR$ABS")
(set-verify-guards-eagerness 2)

(include-book "c-fixed-length")
(include-book "a-theory-fixed-length")


;;;; `VECTOR$CORR-CONTENTS'
(defun-sk vector$corr-contents (vector$c vector$a)
  (declare (xargs :guard t
                  :verify-guards nil
                  :type-prescription :none))
  (forall index
    (implies (and (natp index)
                  (< index (lem/vector$c::length vector$c)))
             (equal (lem/vector$c::accessor index vector$c)
                    (lem/vector$a::accessor index vector$a))))
  :rewrite :direct)

(defthm vector$corr-contents-tp
  (booleanp (vector$corr-contents vector$c vector$a))
  :rule-classes :type-prescription)


;;;; `VECTOR$CORR'
(defun-nx vector$corr (vector$c vector$a)
  (declare (xargs :guard t
                  :verify-guards nil
                  :type-prescription :none))
  (and (lem/vector$c::recognizer vector$c)
       (lem/vector$a::recognizer vector$a)
       (equal (lem/vector$c::length vector$c)
              (lem/vector$a::length vector$a))
       (vector$corr-contents vector$c vector$a)))

(defthm vector$corr-tp
  (booleanp (vector$corr vector$c vector$a))
  :rule-classes :type-prescription)


;;;; Theorems
(defthm creator{correspondence}
  (implies (and (equal (lem/vector$c::initial-element)
                       (lem/vector$a::initial-element))
                (equal (lem/vector$c::default-length)
                       (lem/vector$a::default-length)))
           (vector$corr (lem/vector$c::creator)
                        (lem/vector$a::creator)))
  :rule-classes nil)

(defthm creator{preserved}
  (lem/vector$a::recognizer (lem/vector$a::creator))
  :rule-classes nil)

(defthm length{correspondence}
  (implies (and (vector$corr vector$c vector)
                (lem/vector$a::recognizer vector))
           (equal (lem/vector$c::length vector$c)
                  (lem/vector$a::length vector)))
  :rule-classes nil)

(defthm resizer{correspondence}
  (implies (and (equal (lem/vector$c::initial-element)
                       (lem/vector$a::initial-element))
                (equal (lem/vector$c::default-length)
                       (lem/vector$a::default-length))
                (vector$corr vector$c vector)
                (natp index)
                (lem/vector$a::recognizer vector))
           (vector$corr (lem/vector$c::resizer index vector$c)
                        (lem/vector$a::resizer index vector)))
  :rule-classes nil
  :hints
  (("Goal"
    :in-theory (disable vector$corr-contents)
    :expand (vector$corr-contents (lem/vector$c::resizer index vector$c)
                                  (lem/vector$a::resizer index vector)))))

(defthm resizer{preserved}
  (implies (and (natp index)
                (lem/vector$a::recognizer vector))
           (lem/vector$a::recognizer (lem/vector$a::resizer index vector)))
  :rule-classes nil)

(defthm accessor{correspondence}
  (implies (and (vector$corr vector$c vector)
                (natp index)
                (lem/vector$a::recognizer vector)
                (< index (lem/vector$a::length vector)))
           (equal (lem/vector$c::accessor index vector$c)
                  (lem/vector$a::accessor index vector)))
  :rule-classes nil
  :hints
  (("Goal"
    :in-theory (disable vector$corr-contents))))

(defthm accessor{guard-thm}
  (implies (and (vector$corr vector$c vector)
                (natp index)
                (lem/vector$a::recognizer vector)
                (< index (lem/vector$a::length vector)))
           (and (integerp index)
                (<= 0 index)
                (< index (lem/vector$c::length vector$c))))
  :rule-classes nil)

(defthm updater{correspondence}
  (implies (and (iff (lem/vector$c::element-recognizer element)
                     (lem/vector$a::element-recognizer element))
                (vector$corr vector$c vector)
                (natp index)
                (lem/vector$c::element-recognizer element)
                (lem/vector$a::recognizer vector)
                (< index (lem/vector$a::length vector)))
           (vector$corr (lem/vector$c::updater index element vector$c)
                        (lem/vector$a::updater index element vector)))
  :rule-classes nil
  :hints
  (("Goal"
    :in-theory (disable vector$corr-contents)
    :expand (vector$corr-contents (lem/vector$c::updater index element vector$c)
                                  (lem/vector$a::updater index element vector)))))

(defthm updater{guard-thm}
  (implies (and (vector$corr vector$c vector)
                (natp index)
                (lem/vector$c::element-recognizer element)
                (lem/vector$a::recognizer vector)
                (< index (lem/vector$a::length vector)))
           (and (integerp index)
                (<= 0 index)
                (< index (lem/vector$c::length vector$c))
                (lem/vector$c::element-recognizer element)
                (lem/vector$c::recognizer vector$c)))
  :rule-classes nil)

(defthm updater{preserved}
  (implies (and (natp index)
                (lem/vector$c::element-recognizer element)
                (lem/vector$a::recognizer vector)
                (< index (lem/vector$a::length vector)))
           (lem/vector$a::recognizer (lem/vector$a::updater index element vector)))
  :rule-classes nil)


;;;; Constraints
(defconst *exports* '(vector$corr-contents
                      vector$corr-contents-witness
                      vector$corr))

(encapsulate ()
  (local
    (include-book "../../utilities/top"))

  (make-event
    `(defconst *constraints*
       ',(collect-constraint-info *exports* (w state)))))
