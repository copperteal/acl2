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
(set-verify-guards-eagerness 2)

(include-book "std/lists/sets" :dir :system)

(defun lexorderedp (x)
  (declare (xargs :guard t
                  :type-prescription (booleanp (lexorderedp x))))
  (cond
    ((atom x)
     t)
    ((atom (cdr x))
     t)
    ((lexorder (car x) (cadr x))
     (lexorderedp (cdr x)))
    (t
     nil)))

(local
  (defthm lexorderedp-of-member
    (implies (lexorderedp x)
             (lexorderedp (member a x)))))

(local
  (defthm lexorder-of-car
    (implies (and (consp (double-rewrite x))
                  (lexorderedp x)
                  (case-split (not (lexorder (car (double-rewrite x)) a))))
             (not (member a x)))))

(local
  (defthm lexorder-car-car
    (implies (and (consp (double-rewrite l1))
                  (consp (double-rewrite l2))
                  (lexorderedp l1)
                  (lexorderedp l2)
                  (case-split (not (lexorder (car l2) (car l1)))))
             (not (subsetp l1 l2)))))

(local
  (defthm car-of-member
    (implies (member a (double-rewrite x))
             (equal (car (member a x))
                    a))))

(local
  (defthm lexorder-as-member-when-lexorderedp
    (implies (and (lexorderedp x)
                  (member a (double-rewrite x))
                  (member b (double-rewrite x)))
             (iff (member b (member a x))
                  (lexorder a b)))
    :hints
    (("Subgoal *1/3.2"
      :in-theory (disable lexorder-car-car)
      :use ((:instance lexorder-car-car
                       (l2 (member-equal a (cdr x)))
                       (l1 x)))))))

(local
  (defthm subsetp-of-cdr-2
    (implies (and (consp l1)
                  (subsetp (double-rewrite l1)
                           (double-rewrite l2))
                  (case-split (not (member (car l2) l1))))
             (subsetp l1 (cdr l2)))))

(local
  (defthm subsetp-cdr-cdr
    (implies (and (consp (double-rewrite l1))
                  (lexorderedp l1)
                  (lexorderedp l2)
                  (no-duplicatesp-equal l1)
                  (no-duplicatesp-equal l2)
                  (subsetp (double-rewrite l1)
                           (double-rewrite l2)))
             (subsetp (cdr l1) (cdr l2)))
    :hints
    (("Goal"
      :expand (subsetp-equal l1 l2)))))

(local
  (defun main-lemma-induction (l1 l2)
    (if (or (atom l1)
            (atom l2))
        (list l1 l2)
        (main-lemma-induction (cdr l1) (cdr l2)))))

(local
  (defthm main-lemma
    (implies (and (consp l1)
                  (true-listp l1)
                  (no-duplicatesp-equal l1)
                  (lexorderedp l1)
                  (true-listp l2)
                  (no-duplicatesp-equal l2)
                  (lexorderedp l2)
                  (not (equal l1 l2))
                  (subsetp l1 l2))
             (not (subsetp l2 l1)))
    :rule-classes nil
    :hints
    (("Goal"
      :induct (main-lemma-induction l1 l2)))))

(defthm set-equiv-duplicate-free-ordered-lists-are-equal
  (implies (and (true-listp l1)
                (no-duplicatesp-equal l1)
                (lexorderedp l1)
                (true-listp l2)
                (no-duplicatesp-equal l2)
                (lexorderedp l2)
                (set-equiv l1 l2))
           (equal l1 l2))
  :rule-classes nil
  :hints
  (("Goal"
    :do-not-induct t
    :in-theory (enable set-equiv)
    :use main-lemma)))
