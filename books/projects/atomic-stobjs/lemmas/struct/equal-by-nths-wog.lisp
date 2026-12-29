; Copyright (C) 2011-2013 Centaur Technology
;
; Contact:
;   Centaur Technology Formal Verification Group
;   7600-C N. Capital of Texas Highway, Suite 300, Austin, TX 78731, USA.
;   http://www.centtech.com/
;
; License: (An MIT/X11-style license)
;
;   Permission is hereby granted, free of charge, to any person obtaining a
;   copy of this software and associated documentation files (the "Software"),
;   to deal in the Software without restriction, including without limitation
;   the rights to use, copy, modify, merge, publish, distribute, sublicense,
;   and/or sell copies of the Software, and to permit persons to whom the
;   Software is furnished to do so, subject to the following conditions:
;
;   The above copyright notice and this permission notice shall be included in
;   all copies or substantial portions of the Software.
;
;   THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
;   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
;   FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
;   AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
;   LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
;   FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
;   DEALINGS IN THE SOFTWARE.
;
; Original author: Jared Davis <jared@centtech.com>
; Modified by: J. David Taylor <jdavidtaylor1@outlook.com>


(in-package "ACL2")

; This book is an adaptation of Jared Davis' EQUAL-BY-NTHS to improper lists.  I
; took his code and modified it.  The proof and ideas are essentially his. --
; David Taylor

(local
  (include-book "std/lists/nth" :dir :system))

(include-book "std/util/bstar" :dir :system)

(encapsulate (((equal-by-nths-wog-hyp) => *)
              ((equal-by-nths-wog-lhs) => *)
              ((equal-by-nths-wog-rhs) => *))
  (local
    (defun equal-by-nths-wog-hyp ()
      (declare (xargs :guard t
                      :verify-guards nil))
      nil))

  (local
    (defun equal-by-nths-wog-lhs ()
      (declare (xargs :guard t
                      :verify-guards nil))
      nil))

  (local
    (defun equal-by-nths-wog-rhs ()
      (declare (xargs :guard t
                      :verify-guards nil))
      nil))

  (defthmd equal-by-nths-wog-constraint
    (implies (and (equal-by-nths-wog-hyp)
                  (natp n)
                  (< n (len (equal-by-nths-wog-lhs))))
             (equal (nth n (equal-by-nths-wog-lhs))
                    (nth n (equal-by-nths-wog-rhs))))))

(local
  (defun find-badguy (x y)
    (declare (xargs :guard t
                    :verify-guards nil))
    (if (and (consp x)
             (consp y)
             (equal (car x) (car y)))
        (1+ (find-badguy (cdr x) (cdr y)))
        0)))

(local
  (defthm find-badguy-bounded
    (<= (find-badguy x y) (len x))
    :rule-classes :linear))

(local
  (defthm find-badguy-is-bad
    (implies (and (equal (len x) (len y))
                  (not (equal (find-badguy x y) (len x))))
             (not (equal (nth (find-badguy x y) x)
                         (nth (find-badguy x y) y))))))

(local
  (defthm find-badguy-is-equality-lemma
    (implies (and (equal (len x) (len y))
                  (equal (nthcdr (len x) x)
                         (nthcdr (len y) y)))
             (iff (equal (find-badguy x y) (len x))
                  (equal x y)))
    :hints
    (("Goal"
      :induct (find-badguy x y)))))

(local
  (defthm find-badguy-is-equality
    (implies (equal (len x) (len y))
             (iff (and (equal (find-badguy x y) (len x))
                       (equal (nthcdr (len x) x)
                              (nthcdr (len y) y)))
                  (equal x y)))
    :rule-classes ()
    :hints
    (("Goal"
      :do-not-induct t))))

(local
  (in-theory
    (disable find-badguy-is-equality-lemma
             find-badguy-is-bad
             find-badguy)))

(defthm equal-by-nths-wog
  (implies (equal-by-nths-wog-hyp)
           (equal (equal (equal-by-nths-wog-lhs) (equal-by-nths-wog-rhs))
                  (and (equal (len (equal-by-nths-wog-lhs)) (len (equal-by-nths-wog-rhs)))
                       (equal (nthcdr (len (equal-by-nths-wog-lhs))
                                      (equal-by-nths-wog-lhs))
                              (nthcdr (len (equal-by-nths-wog-rhs)) (equal-by-nths-wog-rhs))))))
  :hints
  (("Goal"
    :use ((:instance find-badguy-is-equality
                     (x (equal-by-nths-wog-lhs))
                     (y (equal-by-nths-wog-rhs)))))
   ("Subgoal 1"
    :use ((:instance find-badguy-is-bad
                     (x (equal-by-nths-wog-lhs))
                     (y (equal-by-nths-wog-rhs)))
          (:instance equal-by-nths-wog-constraint
                     (n (find-badguy (equal-by-nths-wog-lhs) (equal-by-nths-wog-rhs))))))))

(defun equal-by-nths-wog-hint-fn (clause)
  (declare (xargs :mode :program))
  (b* ((lit (car (last clause)))
       ((unless (and (consp lit)
                     (eq (car lit) 'equal)))
        nil)
       (hyps (dumb-negate-lit-lst (butlast clause 1)))
       ((list x y) (cdr lit)))
    `(:use ((:functional-instance
             equal-by-nths-wog
             (equal-by-nths-wog-lhs (lambda () ,x))
             (equal-by-nths-wog-rhs (lambda () ,y))
             (equal-by-nths-wog-hyp (lambda () (and . ,hyps))))))))

(defmacro equal-by-nths-wog-hint ()
  '(equal-by-nths-wog-hint-fn clause))
