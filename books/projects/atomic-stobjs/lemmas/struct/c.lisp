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


(in-package "LEM/STRUCT$C")
(set-verify-guards-eagerness 2)


;;;; Field Constraints
(encapsulate (((n) => *
               :formals ()
               :guard t)
              ((field-recognizer * *) => *
               :formals (i x)
               :guard (and (natp i)
                           (< i (n))))
              ((initial-value *) => *
               :formals (i)
               :guard (and (natp i)
                           (< i (n)))))
  (local
    (defun n ()
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none))
      0))

  (defthm natp-of-n
    (natp (n))
    :rule-classes :type-prescription)

  (local
    (defun field-recognizer (i x)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore i))
      (integerp x)))

  (local
    (defun initial-value (i)
      (declare (xargs :guard t
                      :verify-guards nil
                      :type-prescription :none)
               (ignore i))
      0))

  (defthm field-recognizer-of-initial-value
    (implies (and (natp i)
                  (< i (n)))
             (field-recognizer i (initial-value i)))))


;;;; Definitions
(defun recognizer-rec (i n struct)
  (declare (xargs :guard (and (natp i)
                              (natp n)
                              (<= (+ i n) (n))
                              (true-listp struct))
                  :measure (acl2-count n)))
  (if (or (zp n)
          (not (natp i))
          (< (n) (+ i n)))
      t
      (and (field-recognizer i (nth i struct))
           (recognizer-rec (1+ i) (1- n) struct))))

(defun recognizer (struct)
  (declare (xargs :guard t))
  (and (true-listp struct)
       (equal (common-lisp::length struct) (n))
       (recognizer-rec 0 (n) struct)))

(defun creator-rec (i n)
  (declare (xargs :guard (and (natp i)
                              (natp n)
                              (<= (+ i n) (n)))
                  :measure (acl2-count n)))
  (if (or (zp n)
          (not (natp i))
          (< (n) (+ i n)))
      ()
      (cons (initial-value i)
            (creator-rec (1+ i) (1- n)))))

(defun creator ()
  (declare (xargs :guard t))
  (creator-rec 0 (n)))

(defun accessor (i struct)
  (declare (xargs :guard (and (natp i)
                              (< i (n))
                              (recognizer struct))))
  (nth i struct))

(defun updater (i v struct)
  (declare (xargs :guard (and (natp i)
                              (< i (n))
                              (field-recognizer i v)
                              (recognizer struct))))
  (update-nth i v struct))

(defun view-wrapper-rec (i n fields)
  (declare (xargs :guard (and (natp i)
                              (natp n)
                              (<= (+ i n) (n))
                              (true-listp fields))
                  :measure (acl2-count n)))
  (if (or (zp n)
          (not (natp i))
          (< (n) (+ i n)))
      ()
      (cons (nth i fields)
            (view-wrapper-rec (1+ i) (1- n) fields))))

(defun view-wrapper (fields)
  (declare (xargs :guard (and (true-listp fields)
                              (equal (len fields) (n)))))
  (view-wrapper-rec 0 (n) fields))


;;;; `RECOGNIZER'
(local
  (defthm len-of-creator-rec
    (implies (and (natp i)
                  (natp n)
                  (<= (+ i n) (n)))
             (equal (len (creator-rec i n))
                    n))))

(local
  (defun dec-inc-dec-ind (i j n)
    (declare (xargs :guard (and (natp i)
                                (natp j)
                                (natp n))))
    (if (or (zp i)
            (zp n))
        (list i j n)
        (dec-inc-dec-ind (1- i) (1+ j) (1- n)))))

(local
  (defthm car-of-creator-rec
    (implies (and (natp i)
                  (not (zp n))
                  (<= (+ i n) (n)))
             (equal (car (creator-rec i n))
                    (initial-value i)))))

(local
  (defthm nth-of-creator-rec
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (< i n)
                  (<= (+ j n) (n)))
             (equal (nth i (creator-rec j n))
                    (initial-value (+ i j))))
    :hints
    (("Goal"
      :induct (dec-inc-dec-ind i j n)))))

(local
  (defthm recognizer-rec-of-creator-rec
    (implies (and (natp i)
                  (natp n)
                  (<= (+ i n) (n)))
             (recognizer-rec i n (creator-rec 0 (n))))))

(defthm recognizer-of-creator
  (recognizer (creator)))

(local
  (defthm field-recognizer-of-nth
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (<= j i)
                  (< i (+ j n))
                  (<= (+ j n) (n))
                  (recognizer-rec j n struct))
             (field-recognizer i (nth i struct)))
    :rule-classes ()
    :hints
    (("Goal"
      :induct (recognizer-rec j n struct)))))

(local
  (defthm field-recognizer-of-accessor
    (implies (and (natp i)
                  (< i (n))
                  (recognizer struct))
             (field-recognizer i (accessor i struct)))
    :hints
    (("Goal"
      :use ((:instance field-recognizer-of-nth
                       (j 0)
                       (n (n))))))))

(local
  (defthm recognizer-rec-of-update-nth
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (<= j i)
                  (< i (+ j n))
                  (<= (+ j n) (n))
                  (field-recognizer i v)
                  (recognizer-rec j n struct))
             (recognizer-rec j n (update-nth i v struct)))
    :rule-classes ()
    :hints
    (("Goal"
      :induct (recognizer-rec j n struct)))))

(defthm recognizer-of-updater
  (implies (and (natp i)
                (< i (n))
                (field-recognizer i v)
                (recognizer struct))
           (recognizer (updater i v struct)))
  :hints
  (("Subgoal 2"
    :use ((:instance recognizer-rec-of-update-nth
                     (j 0)
                     (n (n)))))))

(local
  (defthm len-of-view-wrapper-rec
    (implies (and (natp i)
                  (natp n)
                  (<= (+ i n) (n)))
             (equal (len (view-wrapper-rec i n fields))
                    n))))

(local
  (defthm car-of-view-wrapper-rec
    (implies (and (natp i)
                  (not (zp n))
                  (<= (+ i n) (n)))
             (equal (car (view-wrapper-rec i n fields))
                    (nth i fields)))))

(local
  (defthm nth-of-view-wrapper-rec
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (< i n)
                  (<= (+ j n) (n)))
             (equal (nth i (view-wrapper-rec j n fields))
                    (nth (+ i j) fields)))
    :hints
    (("Goal"
      :induct (dec-inc-dec-ind i j n)))))

(local
  (defthm recognizer-rec-of-view-wrapper-rec
    (implies (and (natp j)
                  (natp n)
                  (<= (+ j n) (n))
                  (recognizer-rec j n fields))
             (recognizer-rec j n
                             (view-wrapper-rec 0 (n) fields)))
    :hints
    (("Goal"
      :induct (recognizer-rec j n fields)))))

(defthm recognizer-of-view-wrapper
  (implies (recognizer fields)
           (recognizer (view-wrapper fields))))


;;;; `ACCESSOR'
(defthm accessor-of-creator
  (implies (and (natp i)
                (< i (n)))
           (equal (accessor i (creator))
                  (initial-value i))))

(defthm accessor-of-view-wrapper
  (implies (and (natp i)
                (< i (n)))
           (equal (accessor i (view-wrapper fields))
                  (nth i fields))))


;;;; `UPDATER'
(local
  (defthm cdr-of-view-wrapper-rec
    (implies (and (natp i)
                  (not (zp n))
                  (<= (+ i n) (n)))
             (equal (cdr (view-wrapper-rec i n fields))
                    (view-wrapper-rec (1+ i) (1- n) fields)))))

(local
  (defthm view-wrapper-rec-of-update-nth
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (< i j))
             (equal (view-wrapper-rec j n (update-nth i v fields))
                    (view-wrapper-rec j n fields)))))

(local
  (defthm update-nth-of-view-wrapper-rec
    (implies (and (natp i)
                  (natp j)
                  (natp n)
                  (< i n)
                  (<= (+ j n) (n)))
             (equal (update-nth i v (view-wrapper-rec j n fields))
                    (view-wrapper-rec j n (update-nth (+ i j) v fields))))
    :hints
    (("Goal"
      :induct (dec-inc-dec-ind i j n)))))

(defthm updater-of-view-wrapper
  (implies (and (natp i)
                (< i (n))
                (<= (len fields) (n)))
           (equal (updater i v (view-wrapper fields))
                  (view-wrapper (update-nth i v fields))))
  :hints
  (("Goal"
    :in-theory (disable update-nth))))


;;;; Constraints
(defconst *exports* '(n
                      field-recognizer
                      initial-value
                      recognizer-rec
                      recognizer
                      creator-rec
                      creator
                      accessor
                      updater
                      view-wrapper-rec
                      view-wrapper))

(in-theory
  (disable recognizer-rec
           (recognizer-rec)
           recognizer
           (recognizer)
           creator-rec
           (creator-rec)
           creator
           (creator)
           accessor
           (accessor)
           updater
           (updater)
           view-wrapper-rec
           (view-wrapper-rec)
           view-wrapper
           (view-wrapper)))
