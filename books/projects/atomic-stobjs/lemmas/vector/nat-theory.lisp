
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
               nfix-when-natp
               nat-equiv-implies-equal-nfix-1
               nfix-under-nat-equiv))))

(defthm nfix-when-not-natp
  (implies (or (zp x)
               (not (natp x)))
           (equal (nfix x) 0)))

(defthm nat-equiv-when-equal-nfix
  (implies (equal (nfix x) (nfix y))
           (nat-equiv x y)))

(defthm nat-equiv-when-natp
  (implies (and (natp x)
                (natp y))
           (equal (nat-equiv x y)
                  (equal x y))))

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
                                          (equal y 0)))))

(defcong nat-equiv equal (nth n l) 1)

(in-theory
  (disable natp
           nfix
           nat-equiv))
