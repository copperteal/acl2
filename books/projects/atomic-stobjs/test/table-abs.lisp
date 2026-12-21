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


(in-package "ACL2")
(set-verify-guards-eagerness 2)

(include-book "std/basic/defs" :dir :system)
(include-book "std/basic/arith-equivs" :dir :system)

(include-book "../constructors/table-c")
(include-book "../constructors/table-a")
(include-book "../constructors/table-abs")

(defun keyword-fix (x)
  (declare (xargs :guard t))
  (if (keywordp x)
      x
      :||))

(defthm keyword-fix-when-keywordp
  (implies (keywordp key)
           (equal (keyword-fix key) key)))

(defthm keyword-fix-when-not-keywordp
  (implies (not (keywordp key))
           (equal (keyword-fix key) :||)))

(defthm keywordp-of-keyword-fix
  (keywordp (keyword-fix key)))

(defun keyword-equiv (x y)
  (declare (xargs :guard t))
  (equal (keyword-fix x)
         (keyword-fix y)))

(defequiv keyword-equiv)

(defun keyword-setp (x)
  (declare (xargs :guard t))
  (cond
    ((atom x)
     (null x))
    ((atom (cdr x))
     (and (keywordp (car x))
          (null (cdr x))))
    (t
     (and (keywordp (car x))
          (<< (car x) (cadr x))
          (keyword-setp (cdr x))))))

(defun keyword-sfix (x)
  (declare (xargs :guard t))
  (and (keyword-setp x)
       x))

(defun keyword-sequiv (x y)
  (declare (xargs :guard t))
  (equal (keyword-sfix x)
         (keyword-sfix y)))

(defequiv keyword-sequiv)

(defthm setp-when-keyword-setp
    (implies (keyword-setp keys)
             (set::setp keys))
    :hints
    (("Goal"
      :in-theory (enable set::setp))))

(defthm keywordp-of-head-when-keyword-setp
    (implies (and (not (set::emptyp keys))
                  (keyword-setp keys))
             (keywordp (set::head keys)))
    :hints
    (("Goal"
      :in-theory (enable set::setp
                         set::head
                         set::emptyp))))

(defthm keyword-setp-of-tail
    (implies (and (not (set::emptyp keys))
                  (keyword-setp keys))
             (keyword-setp (set::tail keys)))
    :hints
    (("Goal"
      :in-theory (enable set::setp
                         set::tail
                         set::emptyp))))

(defun nat-setp (x)
  (declare (xargs :guard t))
  (cond
    ((atom x)
     (null x))
    ((atom (cdr x))
     (and (natp (car x))
          (null (cdr x))))
    (t
     (and (natp (car x))
          (<< (car x) (cadr x))
          (nat-setp (cdr x))))))

(defun nat-sfix (x)
  (declare (xargs :guard t))
  (and (nat-setp x)
       x))

(defun nat-sequiv (x y)
  (declare (xargs :guard t))
  (equal (nat-sfix x)
         (nat-sfix y)))

(defequiv nat-sequiv)

(defthm setp-when-nat-setp
    (implies (nat-setp keys)
             (set::setp keys))
    :hints
    (("Goal"
      :in-theory (enable set::setp))))

(defthm natp-of-head-when-nat-setp
    (implies (and (not (set::emptyp keys))
                  (nat-setp keys))
             (natp (set::head keys)))
    :hints
    (("Goal"
      :in-theory (enable set::setp
                         set::head
                         set::emptyp))))

(defthm nat-setp-of-tail
    (implies (and (not (set::emptyp keys))
                  (nat-setp keys))
             (nat-setp (set::tail keys)))
    :hints
    (("Goal"
      :in-theory (enable set::setp
                         set::tail
                         set::emptyp))))

(defun string-fix (x)
  (declare (xargs :guard t))
  (if (stringp x)
      x
      ""))

(defthm stringp-of-string-fix
  (stringp (string-fix x)))

(defthm string-fix-when-stringp
  (implies (stringp val)
           (equal (string-fix val) val)))

(defthm string-fix-when-not-stringp
  (implies (not (stringp val))
           (equal (string-fix val) "")))

(defun string-equiv (x y)
  (declare (xargs :guard t))
  (equal (string-fix x)
         (string-fix y)))

(defequiv string-equiv)

(defun if-bool-fix (x)
  (declare (xargs :guard t))
  (if (booleanp x)
      x
      t))

(defthm if-bool-fix-when-booleanp
  (implies (booleanp val)
           (equal (if-bool-fix val) val)))

(defthm if-bool-fix-when-not-booleanp
  (implies (not (booleanp val))
           (equal (if-bool-fix val) t)))

(defun char-equiv (x y)
  (declare (xargs :guard t))
  (equal (char-fix x)
         (char-fix y)))

(defequiv char-equiv)

(defun char-setp (x)
  (declare (xargs :guard t))
  (cond
    ((atom x)
     (null x))
    ((atom (cdr x))
     (and (characterp (car x))
          (null (cdr x))))
    (t
     (and (characterp (car x))
          (<< (car x) (cadr x))
          (char-setp (cdr x))))))

(defun char-sfix (x)
  (declare (xargs :guard t))
  (and (char-setp x)
       x))

(defun char-sequiv (x y)
  (declare (xargs :guard t))
  (equal (char-sfix x)
         (char-sfix y)))

(defequiv char-sequiv)

(defthm setp-when-char-setp
    (implies (char-setp keys)
             (set::setp keys))
    :hints
    (("Goal"
      :in-theory (enable set::setp))))

(defthm characterp-of-head-when-char-setp
    (implies (and (not (set::emptyp keys))
                  (char-setp keys))
             (characterp (set::head keys)))
    :hints
    (("Goal"
      :in-theory (enable set::setp
                         set::head
                         set::emptyp))))

(defthm char-setp-of-tail
    (implies (and (not (set::emptyp keys))
                  (char-setp keys))
             (char-setp (set::tail keys)))
    :hints
    (("Goal"
      :in-theory (enable set::setp
                         set::tail
                         set::emptyp))))


(atomic-stobjs::deftable$c ht/0$c equal)

(local
  (in-theory
    (enable set::setp)))

(atomic-stobjs::deftable$a ht/0$a)

(atomic-stobjs::deftable$abs ht/0)


(atomic-stobjs::deftable$c ht/1$c hons-equal)

(atomic-stobjs::deftable$a ht/1$a)

(atomic-stobjs::deftable$abs ht/1)


(atomic-stobjs::deftable$c ht/2$c eq)

(atomic-stobjs::deftable$a ht/2$a
  :key-recognizer keywordp
  :key-fixer keyword-fix
  :key-equiv keyword-equiv
  :keys-recognizer keyword-setp
  :keys-fixer keyword-sfix
  :keys-equiv keyword-sequiv)

(atomic-stobjs::deftable$abs ht/2)


(atomic-stobjs::deftable$c ht/3$c eql)

(atomic-stobjs::deftable$a ht/3$a
  :key-recognizer natp
  :key-fixer nfix
  :key-equiv nat-equiv
  :keys-recognizer nat-setp
  :keys-fixer nat-sfix
  :keys-equiv nat-sequiv)

(atomic-stobjs::deftable$abs ht/3)


(atomic-stobjs::deftable$c ht/4$c eql)

(atomic-stobjs::deftable$a ht/4$a
  :key-recognizer characterp
  :key-fixer char-fix
  :key-equiv char-equiv
  :keys-recognizer char-setp
  :keys-fixer char-sfix
  :keys-equiv char-sequiv)

(atomic-stobjs::deftable$abs ht/4)


;;;; `STRINGP' Values
(atomic-stobjs::deftable$c ht-string/0$c eq
  :element-type string
  :default-value "")

(atomic-stobjs::deftable$a ht-string/0$a
  :key-recognizer keywordp
  :key-fixer keyword-fix
  :key-equiv keyword-equiv
  :keys-recognizer keyword-setp
  :keys-fixer keyword-sfix
  :keys-equiv keyword-sequiv
  :val-recognizer stringp
  :val-fixer string-fix
  :val-equiv string-equiv
  :default-val "")

(atomic-stobjs::deftable$abs ht-string/0)


(atomic-stobjs::deftable$c ht-string/1$c eql
  :element-type string
  :default-value "")

(atomic-stobjs::deftable$a ht-string/1$a
  :key-recognizer natp
  :key-fixer nfix
  :key-equiv nat-equiv
  :keys-recognizer nat-setp
  :keys-fixer nat-sfix
  :keys-equiv nat-sequiv
  :val-recognizer stringp
  :val-fixer string-fix
  :val-equiv string-equiv
  :default-val "")

(atomic-stobjs::deftable$abs ht-string/1)


(atomic-stobjs::deftable$c ht-string/2$c eql
  :element-type string
  :default-value "")

(atomic-stobjs::deftable$a ht-string/2$a
  :key-recognizer characterp
  :key-fixer char-fix
  :key-equiv char-equiv
  :keys-recognizer char-setp
  :keys-fixer char-sfix
  :keys-equiv char-sequiv
  :val-recognizer stringp
  :val-fixer string-fix
  :val-equiv string-equiv
  :default-val "")

(atomic-stobjs::deftable$abs ht-string/2)


(atomic-stobjs::deftable$c ht-string/3$c hons-equal
  :element-type string
  :default-value "")

(atomic-stobjs::deftable$a ht-string/3$a
  :val-recognizer stringp
  :val-fixer string-fix
  :val-equiv string-equiv
  :default-val "")

(atomic-stobjs::deftable$abs ht-string/3)


(atomic-stobjs::deftable$c ht-string/4$c equal
  :element-type string
  :default-value "")

(atomic-stobjs::deftable$a ht-string/4$a
  :val-recognizer stringp
  :val-fixer string-fix
  :val-equiv string-equiv
  :default-val "")

(atomic-stobjs::deftable$abs ht-string/4)


;;;; `BOOLEANP' Values
(atomic-stobjs::deftable$c ht-boolean/0$c eq
  :element-type (member nil t)
  :default-value t)

(atomic-stobjs::deftable$a ht-boolean/0$a
  :key-recognizer keywordp
  :key-fixer keyword-fix
  :key-equiv keyword-equiv
  :keys-recognizer keyword-setp
  :keys-fixer keyword-sfix
  :keys-equiv keyword-sequiv
  :val-recognizer booleanp
  :val-fixer if-bool-fix
  :val-equiv iff
  :default-val t)

(atomic-stobjs::deftable$abs ht-boolean/0)


(atomic-stobjs::deftable$c ht-boolean/1$c eql
  :element-type (member nil t)
  :default-value t)

(atomic-stobjs::deftable$a ht-boolean/1$a
  :key-recognizer natp
  :key-fixer nfix
  :key-equiv nat-equiv
  :keys-recognizer nat-setp
  :keys-fixer nat-sfix
  :keys-equiv nat-sequiv
  :val-recognizer booleanp
  :val-fixer if-bool-fix
  :val-equiv iff
  :default-val t)

(atomic-stobjs::deftable$abs ht-boolean/1)


(atomic-stobjs::deftable$c ht-boolean/2$c eql
  :element-type (member nil t)
  :default-value t)

(atomic-stobjs::deftable$a ht-boolean/2$a
  :key-recognizer characterp
  :key-fixer char-fix
  :key-equiv char-equiv
  :keys-recognizer char-setp
  :keys-fixer char-sfix
  :keys-equiv char-sequiv
  :val-recognizer booleanp
  :val-fixer if-bool-fix
  :val-equiv iff
  :default-val t)

(atomic-stobjs::deftable$abs ht-boolean/2)


(atomic-stobjs::deftable$c ht-boolean/3$c hons-equal
  :element-type (member nil t)
  :default-value t)

(atomic-stobjs::deftable$a ht-boolean/3$a
  :val-recognizer booleanp
  :val-fixer if-bool-fix
  :val-equiv iff
  :default-val t)

(atomic-stobjs::deftable$abs ht-boolean/3)


(atomic-stobjs::deftable$c ht-boolean/4$c equal
  :element-type (member nil t)
  :default-value t)

(atomic-stobjs::deftable$a ht-boolean/4$a
  :val-recognizer booleanp
  :val-fixer if-bool-fix
  :val-equiv iff
  :default-val t)

(atomic-stobjs::deftable$abs ht-boolean/4)
