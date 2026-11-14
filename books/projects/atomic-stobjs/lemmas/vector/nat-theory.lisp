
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

(defthm zp-rw
  (equal (zp x)
         (nat-equiv x 0)))

(in-theory
  (disable natp
           nfix
           nat-equiv))
