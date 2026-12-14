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

(include-book "std/osets/top" :dir :system)
(local
  (include-book "set-equiv-lemmas"))

; We prove REMOVE-ADJACENT-DUPLICATES-OF-MERGE-SORT-LEXORDER by showing that
; both sides are duplicate-free ordered lists containing the same elements.
;
; (defthm remove-adjacent-duplicates-of-merge-sort-lexorder
;   (equal (remove-adjacent-duplicates (merge-sort-lexorder x))
;          (set::mergesort x)))


; Proof that both sides have the same elements:

(local
  (defthm member-of-remove-adjacent-duplicates
    (iff (member a (remove-adjacent-duplicates x))
         (member a (double-rewrite x)))))

(local
  (defthm remove-adjacent-duplicates-mod-set-equiv
    (set-equiv (remove-adjacent-duplicates x)
               (double-rewrite x))
    :hints
    (("Goal"
      :in-theory (e/d (set-unequal-witness-rw)
                      (remove-adjacent-duplicates))))))

(local
  (defthm member-of-merge-lexorder
    (iff (member a (merge-lexorder l1 l2 acc))
         (or (member a (double-rewrite l1))
             (member a (double-rewrite l2))
             (member a (double-rewrite acc))))))

(local
  (defthm subsetp-evens-1
    (subsetp (evens x) x)))

(local
  (defthm member-of-evens
    (iff (member (car x) (evens x))
         (consp (double-rewrite x)))))

(local
  (defthm member-by-split
    (implies (and (not (member a (evens x)))
                  (not (member a (odds x))))
             (not (member a x)))))

(local
  (defthm member-of-merge-sort-lexorder
    (iff (member a (merge-sort-lexorder x))
         (member a (double-rewrite x)))))

(local
  (defthm merge-sort-lexorder-mod-set-equiv
    (set-equiv (merge-sort-lexorder x)
               (double-rewrite x))
    :hints
    (("Goal"
      :in-theory (e/d (set-unequal-witness-rw)
                      (merge-sort-lexorder))))))

(local
  (defthm member-of-mergesort
    (iff (member a (set::mergesort x))
         (member a x))))


; Proof that both sides are ordered:

(local
  (defthm consp-of-remove-adjacent-duplicates
    (iff (consp (remove-adjacent-duplicates x))
         (consp (double-rewrite x)))))

(local
  (defthm car-of-remove-adjacent-duplicates
    (implies (consp (double-rewrite x))
             (equal (car (remove-adjacent-duplicates x))
                    (car (double-rewrite x))))))

(local
  (defthm lexorderedp-of-remove-adjacent-duplicates
    (iff (lexorderedp (remove-adjacent-duplicates x))
         (lexorderedp x))))

(local
  (defthm lexorderedp-of-append
    (implies (and (consp (double-rewrite x))
                  (consp (double-rewrite y))
                  (case-split (lexorderedp x))
                  (case-split (lexorderedp y)))
             (iff (lexorderedp (append x y))
                  (lexorder (car (last x)) (car (double-rewrite y)))))))

(local
  (defthm lexorderedp-of-merge-lexorder
    (implies (and (consp (double-rewrite l1))
                  (consp (double-rewrite l2))
                  (lexorderedp l1)
                  (lexorderedp l2)
                  (lexorderedp (rev acc))
                  (or (atom (double-rewrite acc))
                      (and (lexorder (car (double-rewrite acc))
                                     (car (double-rewrite l1)))
                           (lexorder (car (double-rewrite acc))
                                     (car (double-rewrite l2))))))
             (lexorderedp (merge-lexorder l1 l2 acc)))))

(local
  (defthm lexorderedp-of-merge-sort-lexorder
    (lexorderedp (merge-sort-lexorder x))))

(local
  (defthm lexorderedp-when-setp
    (implies (set::setp x)
             (lexorderedp x))
    :hints
    (("Goal"
      :in-theory (enable set::setp)))))

(local
  (defthm lexorderedp-of-mergesort
    (lexorderedp (set::mergesort x))))


; Proof that neither side has duplicates:

(local
  (defthm no-duplicatesp-of-remove-adjacent-duplicates
    (implies (lexorderedp x)
             (no-duplicatesp (remove-adjacent-duplicates x)))))

(local
  (defthm no-duplicatesp-when-setp
    (implies (set::setp x)
             (no-duplicatesp x))
    :hints
    (("Goal"
      :in-theory (enable set::setp)))))

(local
  (defthm no-duplicatesp-of-mergesort
    (no-duplicatesp (set::mergesort x))))


; Main theorem:

(defthm remove-adjacent-duplicates-of-merge-sort-lexorder
  (equal (remove-adjacent-duplicates (merge-sort-lexorder x))
         (set::mergesort x))
  :rule-classes
  ((:rewrite :corollary
             (equal (remove-adjacent-duplicates (merge-sort-lexorder x))
                    (set::mergesort (double-rewrite x)))))
  :hints
  (("Goal"
    :do-not-induct t
    :use ((:instance set-equiv-duplicate-free-ordered-lists-are-equal
                     (l1 (remove-adjacent-duplicates (merge-sort-lexorder x)))
                     (l2 (set::mergesort x)))))))


; Other theorems:

(defthm insert-of-mergesort
  (equal (set::insert a (set::mergesort x))
         (set::mergesort (cons a x)))
  :hints
  (("Goal"
    :do-not-induct t
    :use ((:instance set-equiv-duplicate-free-ordered-lists-are-equal
                     (l1 (set::insert a (set::mergesort x)))
                     (l2 (set::mergesort (cons a x))))))))

(defthm delete-of-mergesort
  (equal (set::delete a (set::mergesort x))
         (set::mergesort (remove a x)))
  :hints
  (("Goal"
    :do-not-induct t
    :use ((:instance set-equiv-duplicate-free-ordered-lists-are-equal
                     (l1 (set::delete a (set::mergesort x)))
                     (l2 (set::mergesort (remove a x))))))))

(defcong set-equiv equal (set::mergesort x) 1)
