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

(include-book "../constructors/table")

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

(defun null-symbol-fix (x)
  (declare (xargs :guard t))
  (and (symbolp x)
       x))

(defthm null-symbol-fix-when-symbolp
  (implies (symbolp key)
           (equal (null-symbol-fix key) key)))

(defthm null-symbol-fix-when-not-symbolp
  (implies (not (symbolp key))
           (not (null-symbol-fix key))))

(defun null-symbol-equiv (x y)
  (declare (xargs :guard t))
  (equal (null-symbol-fix x)
         (null-symbol-fix y)))

(defequiv null-symbol-equiv)

(defun null-symbol-setp (x)
  (declare (xargs :guard t))
  (cond
    ((atom x)
     (null x))
    ((atom (cdr x))
     (and (symbolp (car x))
          (null (cdr x))))
    (t
     (and (symbolp (car x))
          (<< (car x) (cadr x))
          (null-symbol-setp (cdr x))))))

(defun null-symbol-sfix (x)
  (declare (xargs :guard t))
  (and (null-symbol-setp x)
       x))

(defun null-symbol-sequiv (x y)
  (declare (xargs :guard t))
  (equal (null-symbol-sfix x)
         (null-symbol-sfix y)))

(defequiv null-symbol-sequiv)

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

(defthm setp-when-null-symbol-setp
    (implies (null-symbol-setp keys)
             (set::setp keys))
    :hints
    (("Goal"
      :in-theory (enable set::setp))))

(defthm symbolp-of-head-when-null-symbol-setp
    (implies (and (not (set::emptyp keys))
                  (null-symbol-setp keys))
             (symbolp (set::head keys)))
    :hints
    (("Goal"
      :in-theory (enable set::setp
                         set::head
                         set::emptyp))))

(defthm null-symbol-setp-of-tail
    (implies (and (not (set::emptyp keys))
                  (null-symbol-setp keys))
             (null-symbol-setp (set::tail keys)))
    :hints
    (("Goal"
      :in-theory (enable set::setp
                         set::tail
                         set::emptyp))))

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


;;;; Concrete Tests
(atomic-stobjs::deftable ht/0 eq
  :key-recognizer symbolp
  :key-fixer null-symbol-fix
  :key-equiv null-symbol-equiv
  :keys-recognizer null-symbol-setp
  :keys-fixer null-symbol-sfix
  :keys-equiv null-symbol-sequiv)

(atomic-stobjs::deftable ht/1 eql
  :key-recognizer natp
  :key-fixer nfix
  :key-equiv nat-equiv
  :keys-recognizer nat-setp
  :keys-fixer nat-sfix
  :keys-equiv nat-sequiv)

(local
  (in-theory
    (enable chareqv)))

(atomic-stobjs::deftable ht/2 eql
  :key-recognizer characterp
  :key-fixer char-fix
  :key-equiv chareqv
  :keys-recognizer char-setp
  :keys-fixer char-sfix
  :keys-equiv char-sequiv)

(local
  (in-theory
    (enable set::setp)))

(atomic-stobjs::deftable ht/3 hons-equal)

(atomic-stobjs::deftable ht/4 equal)


;;;; `STRINGP' Values
(atomic-stobjs::deftable ht/0-string eq
  :key-recognizer symbolp
  :key-fixer null-symbol-fix
  :key-equiv null-symbol-equiv
  :keys-recognizer null-symbol-setp
  :keys-fixer null-symbol-sfix
  :keys-equiv null-symbol-sequiv
  :val-recognizer stringp
  :val-fixer string-fix
  :val-equiv string-equiv
  :default-val ""
  :val-type string)

(atomic-stobjs::deftable ht/1-string eql
  :key-recognizer natp
  :key-fixer nfix
  :key-equiv nat-equiv
  :keys-recognizer nat-setp
  :keys-fixer nat-sfix
  :keys-equiv nat-sequiv
  :val-recognizer stringp
  :val-fixer string-fix
  :val-equiv string-equiv
  :default-val ""
  :val-type string)

(atomic-stobjs::deftable ht/2-string eql
  :key-recognizer characterp
  :key-fixer char-fix
  :key-equiv chareqv
  :keys-recognizer char-setp
  :keys-fixer char-sfix
  :keys-equiv char-sequiv
  :val-recognizer stringp
  :val-fixer string-fix
  :val-equiv string-equiv
  :default-val ""
  :val-type string)

(atomic-stobjs::deftable ht/3-string hons-equal
  :val-recognizer stringp
  :val-fixer string-fix
  :val-equiv string-equiv
  :default-val ""
  :val-type string)

(atomic-stobjs::deftable ht/4-string equal
  :val-recognizer stringp
  :val-fixer string-fix
  :val-equiv string-equiv
  :default-val ""
  :val-type string)


;;;; `BOOLEANP' Values
(atomic-stobjs::deftable ht/0-boolean eq
  :key-recognizer symbolp
  :key-fixer null-symbol-fix
  :key-equiv null-symbol-equiv
  :keys-recognizer null-symbol-setp
  :keys-fixer null-symbol-sfix
  :keys-equiv null-symbol-sequiv
  :val-recognizer booleanp
  :val-fixer if-bool-fix
  :val-equiv iff
  :default-val t
  :val-type (member nil t))

(atomic-stobjs::deftable ht/1-boolean eql
  :key-recognizer natp
  :key-fixer nfix
  :key-equiv nat-equiv
  :keys-recognizer nat-setp
  :keys-fixer nat-sfix
  :keys-equiv nat-sequiv
  :val-recognizer booleanp
  :val-fixer if-bool-fix
  :val-equiv iff
  :default-val t
  :val-type (member nil t))

(atomic-stobjs::deftable ht/2-boolean eql
  :key-recognizer characterp
  :key-fixer char-fix
  :key-equiv chareqv
  :keys-recognizer char-setp
  :keys-fixer char-sfix
  :keys-equiv char-sequiv
  :val-recognizer booleanp
  :val-fixer if-bool-fix
  :val-equiv iff
  :default-val t
  :val-type (member nil t))

(atomic-stobjs::deftable ht/3-boolean hons-equal
  :val-recognizer booleanp
  :val-fixer if-bool-fix
  :val-equiv iff
  :default-val t
  :val-type (member nil t))

(atomic-stobjs::deftable ht/4-boolean equal
  :val-recognizer booleanp
  :val-fixer if-bool-fix
  :val-equiv iff
  :default-val t
  :val-type (member nil t))
