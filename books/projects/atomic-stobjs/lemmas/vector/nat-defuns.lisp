
(in-package "ACL2")

(encapsulate ()
  (local
    (include-book "std/basic/arith-equiv-defs" :dir :system))

  (local
    (include-book "std/util/defredundant" :dir :system))

  (make-event
    `(std::defredundant
       :names (nat-equiv
               nat-equiv-is-an-equivalence))))

(add-macro-fn nat-equiv nat-equiv$inline)
