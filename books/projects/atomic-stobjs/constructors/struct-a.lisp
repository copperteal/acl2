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


(in-package "ATOMIC-STOBJS")
(set-verify-guards-eagerness 2)

#|
(include-book "std/lists/top" :dir :system)
|#

(include-book "../utilities/top")


;;;; Constants
(defconst *field-keywords$a*
  '(:recognizer :fixer :equiv :stobj :initial-element :accessor :updater))

(defconst *body-keywords$a*
  '(:recognizer :creator :fixer :equiv :view
    :pkg-witness :debug))


;;;; `DEFSTRUCT$A' Predicates
(defun struct$a-descriptor-p (descriptor)
  (declare (xargs :guard t))
  (and (consp descriptor)
       (let ((name (car descriptor))
             (kvl (cdr descriptor)))
         (and (symbolp name)
              (keyword-value-listp kvl)
              (subsetp (evens kvl) *field-keywords$a* :test 'eq)
              (let ((recognizer (cadr (assoc-keyword :recognizer kvl)))
                    (fixer (cadr (assoc-keyword :fixer kvl)))
                    (equiv (cadr (assoc-keyword :equiv kvl)))
                    (stobj (cadr (assoc-keyword :stobj kvl)))
                    (initial-element (cadr (assoc-keyword :initial-element kvl)))
                    (accessor (cadr (assoc-keyword :accessor kvl)))
                    (updater (cadr (assoc-keyword :updater kvl))))
                (declare (ignore initial-element))
                (and (symbolp recognizer)
                     (symbolp fixer)
                     (symbolp equiv)
                     (or (and (not recognizer)
                              (not fixer)
                              (not equiv))
                         (and recognizer
                              fixer
                              equiv))
                     (symbolp stobj)
                     (symbolp accessor)
                     (symbolp updater)))))))

(defun struct$a-descriptor-list-p (fds)
  (declare (xargs :guard t))
  (if (atom fds)
      (null fds)
      (and (struct$a-descriptor-p (car fds))
           (struct$a-descriptor-list-p (cdr fds)))))

(defun struct$a-body-p (body)
  (declare (xargs :guard t))
  (and (true-listp body)
       (if (consp (car body))
           (and (struct$a-descriptor-p (car body))
                (struct$a-body-p (cdr body)))
           (and (keyword-value-listp body)
                (subsetp (evens body) *body-keywords$a* :test 'eq)
                (let ((recognizer (cadr (assoc-keyword :recognizer body)))
                      (creator (cadr (assoc-keyword :creator body)))
                      (fixer (cadr (assoc-keyword :fixer body)))
                      (equiv (cadr (assoc-keyword :equiv body)))
                      (view (cadr (assoc-keyword :view body)))
                      (pkg-witness (pkg-witness-fix (cadr (assoc-keyword :pkg-witness body))))
                      (debug (cadr (assoc-keyword :debug body))))
                  (and (symbolp recognizer)
                       (symbolp creator)
                       (symbolp fixer)
                       (symbolp equiv)
                       (symbolp view)
                       (pkg-witness-p pkg-witness)
                       (booleanp debug)))))))

(defthm struct$a-body-p-when-struct$a-descriptor-list-p
  (implies (struct$a-descriptor-list-p fds)
           (struct$a-body-p fds))
  :hints
  (("Goal"
    :induct (len fds))))

(defun struct$a-form-p (form)
  (declare (xargs :guard t))
  (and (true-listp form)
       (eq (car form) 'defstruct$a)
       (symbolp (cadr form))
       (struct$a-body-p (cddr form))))


;;;; `DEFSTRUCT$A' Parser
(with-books (("std/lists/rev" :dir :system))
  (defun split-body$a (fds body)
    (declare (xargs :guard (and (struct$a-descriptor-list-p fds)
                                (struct$a-body-p body))))
    (if (or (endp body)
            (atom (car body)))
        (mv (reverse fds) body)
        (split-body$a (cons (car body) fds) (cdr body))))

  (local
    (defthm struct$a-descriptor-list-p-of-rev
      (implies (struct$a-descriptor-list-p fds)
               (struct$a-descriptor-list-p (acl2::rev fds)))
      :hints
      (("Goal"
        :in-theory (disable struct$a-descriptor-p)))))

  (defthm split-body$a-values
    (implies (and (struct$a-descriptor-list-p fds)
                  (struct$a-body-p body))
             (mv-let (fds kvl)
                     (split-body$a fds body)
               (and (struct$a-descriptor-list-p fds)
                    (struct$a-body-p kvl)
                    (keyword-value-listp kvl))))))

(defun parse-fds$a (fds fields recognizers fixers equivs stobjs
                    initial-elements accessors updaters)
  (declare (xargs :guard (and (struct$a-descriptor-list-p fds)
                              (symbol-listp fields)
                              (symbol-listp recognizers)
                              (symbol-listp fixers)
                              (symbol-listp equivs)
                              (symbol-listp stobjs)
                              (true-listp initial-elements)
                              (symbol-listp accessors)
                              (symbol-listp updaters))))
  (if (endp fds)
      (mv (reverse fields)
          (reverse recognizers)
          (reverse fixers)
          (reverse equivs)
          (reverse stobjs)
          (reverse initial-elements)
          (reverse accessors)
          (reverse updaters))
      (let* ((descriptor (car fds))
             (field (car descriptor))
             (kvl (cdr descriptor))
             (recognizer (cadr (assoc-keyword :recognizer kvl)))
             (fixer (cadr (assoc-keyword :fixer kvl)))
             (equiv (cadr (assoc-keyword :equiv kvl)))
             (stobj (cadr (assoc-keyword :stobj kvl)))
             (initial-element (cadr (assoc-keyword :initial-element kvl)))
             (accessor (cadr (assoc-keyword :accessor kvl)))
             (updater (cadr (assoc-keyword :updater kvl))))
        (parse-fds$a (cdr fds)
                     (cons field fields)
                     (cons recognizer recognizers)
                     (cons fixer fixers)
                     (cons equiv equivs)
                     (cons stobj stobjs)
                     (cons initial-element initial-elements)
                     (cons accessor accessors)
                     (cons updater updaters)))))

(defun parse-kvl$a (kvl)
  (declare (xargs :guard (and (struct$a-body-p kvl)
                              (keyword-value-listp kvl))))
  (let* ((recognizer (cadr (assoc-keyword :recognizer kvl)))
         (creator (cadr (assoc-keyword :creator kvl)))
         (fixer (cadr (assoc-keyword :fixer kvl)))
         (equiv (cadr (assoc-keyword :equiv kvl)))
         (view (cadr (assoc-keyword :view kvl)))
         (pkg-witness-supplied-p (assoc-keyword :pkg-witness kvl))
         (pkg-witness (cadr pkg-witness-supplied-p))
         (pkg-witness-supplied-p (and pkg-witness-supplied-p
                                      t))
         (debug (cadr (assoc-keyword :debug kvl))))
    (mv recognizer creator fixer equiv view
        pkg-witness pkg-witness-supplied-p debug)))

(defun parse-form$a (form)
  (declare (xargs :guard (struct$a-form-p form)))
  (let ((body (cddr form)))
    (mv-let (fds kvl)
            (split-body$a () body)
      (mv-let (fields recognizers fixers equivs stobjs
                      initial-elements accessors updaters)
              (parse-fds$a fds () () () () () () () ())
        (mv-let (recognizer creator fixer equiv view
                            pkg-witness pkg-witness-supplied-p debug)
                (parse-kvl$a kvl)
          (mv fields recognizers fixers equivs stobjs
              initial-elements accessors updaters
              recognizer creator fixer equiv view
              pkg-witness pkg-witness-supplied-p debug))))))


;;;; `DEFSTRUCT$A'
(defmacro defstruct$a (&whole form struct &body body)
  (declare (xargs :guard (struct$a-form-p form))
           (ignore body))
  (mv-let (fields recognizers fixers equivs stobjs
                  initial-elements accessors updaters
                  recognizer creator fixer equiv view
                  pkg-witness pkg-witness-supplied-p debug)
          (parse-form$a form)

    `(with-output
       ,@(and (not debug)
              *constructor-output*)

       (make-event
         (let* ((struct ',struct)
                (pkg-witness (pkg-witness-fix (if ',pkg-witness-supplied-p
                                                  ',pkg-witness
                                                  (current-package state))))
                (fields ',fields)
                (%fields (loop$ :for field :in fields
                               :collect (symbolicate$ pkg-witness "%" field)))

                (stobjs ',stobjs)
                (world (w state))
                (stobj-property-list (loop$ :for stobj :in stobjs
                                           :collect (getprop stobj
                                                             'acl2::stobj
                                                             nil
                                                             'acl2::current-acl2-world
                                                             world)))
                (absstobj-info-list (loop$ :for stobj :in stobjs
                                          :collect (and (symbolp stobj)
                                                        (getprop stobj
                                                                 'acl2::absstobj-info
                                                                 nil
                                                                 'acl2::current-acl2-world
                                                                 world))))
                (stobj$a-property-list (loop$ :for stobj :in stobjs
                                             :collect (stobj$a-property stobj world)))
                (recognizers ',recognizers)
                (recognizers (loop$ :for recognizer :in recognizers
                                   :as stobj$a-property :in stobj$a-property-list
                                   :collect (cond
                                              (recognizer)
                                              (stobj$a-property
                                               (access stobj$a-property stobj$a-property :recognizer)))))
                (guard-recognizers (loop$ :for stobj-property :in stobj-property-list
                                         :as recognizer :in recognizers
                                         :collect (if stobj-property
                                                      (caadr stobj-property)
                                                      recognizer)))
                (creators (loop$ :for stobj$a-property :in stobj$a-property-list
                                :collect (cond
                                           (stobj$a-property
                                            (access stobj$a-property stobj$a-property :creator)))))
                (fixer-alist (table-alist 'fixer world))
                (fixers ',fixers)
                (fixers (loop$ :for fixer :in fixers
                              :as stobj :in stobjs
                              :as stobj$a-property :in stobj$a-property-list
                              :collect (cond
                                         (fixer)
                                         (stobj$a-property
                                          (access stobj$a-property stobj$a-property :fixer))
                                         (t
                                          (cdr (assoc stobj fixer-alist))))))
                (equivs ',equivs)
                (equivs (loop$ :for equiv :in equivs
                              :as stobj :in stobjs
                              :as stobj$a-property :in stobj$a-property-list
                              :collect (cond
                                         (equiv)
                                         (stobj$a-property
                                          (access stobj$a-property stobj$a-property :equiv))
                                         (t
                                          'equal))))
                (initial-element-names (loop$ :for field :in fields
                                             :as stobj-property :in stobj-property-list
                                             :collect (and (not stobj-property)
                                                           (symbolicate$ pkg-witness "*" struct "-" field "-INITIAL-ELEMENT*"))))
                (initial-elements (loop$ :for initial-element-name :in initial-element-names
                                        :as creator :in creators
                                        :collect (if creator
                                                     `(,creator)
                                                     initial-element-name)))

                (recognizer ',recognizer)
                (creator ',creator)
                (fixer ',fixer)
                (equiv ',equiv)
                (view ',view)
                (accessors ',accessors)
                (updaters ',updaters)

                ;; Interface Symbols
                (recognizer (or recognizer
                                (symbolicate$ pkg-witness struct (make-predicate-suffix struct))))
                (creator (or creator
                             (symbolicate$ pkg-witness "CREATE-" struct)))
                (fixer (or fixer
                           (symbolicate$ pkg-witness struct "-FIX")))
                (equiv (or equiv
                           (symbolicate$ pkg-witness struct "-EQUIV")))
                (view (or view
                          (symbolicate$ pkg-witness struct "-VIEW")))
                (accessors (loop$ :for field :in fields
                                 :as accessor :in accessors
                                 :collect (or accessor
                                              (symbolicate$ pkg-witness struct "-" field))))
                (updaters (loop$ :for field :in fields
                                :as updater :in updaters
                                :collect (or updater
                                             (symbolicate$ pkg-witness struct "-" field "-SET"))))

                ;; Prologue
                (struct-begin (symbolicate$ pkg-witness struct "-BEGIN"))
                (struct-end (symbolicate$ pkg-witness struct "-END"))
                (defconst-forms (loop$ :for initial-element-name :in initial-element-names
                                      :as initial-element :in ',initial-elements
                                      :as stobj-property :in stobj-property-list
                                      :when initial-element-name
                                      :collect `(defconst ,initial-element-name ',initial-element)))
                (prologue
                 `((deflabel ,struct-begin)

                   ,@defconst-forms))

                ;; Theorem Names
                (true-listp-of-cons (symbolicate$ "ATOMIC-STOBJS" "TRUE-LISTP-OF-CONS"))
                (true-listp-of-update-nth (symbolicate$ "ATOMIC-STOBJS" "TRUE-LISTP-OF-UPDATE-NTH"))
                (len-of-cons (symbolicate$ "ATOMIC-STOBJS" "LEN-OF-CONS"))
                (nth-of-cons (symbolicate$ "ATOMIC-STOBJS" "NTH-OF-CONS"))

                (recognizer-tp (symbolicate$ pkg-witness recognizer "-TP"))
                (recognizer-cr (symbolicate$ pkg-witness recognizer "-CR"))
                (recognizer-of-creator (symbolicate$ pkg-witness recognizer "-OF-" creator))
                (recognizer-of-fixer (symbolicate$ pkg-witness recognizer "-OF-" fixer))
                (recognizer-of-view (symbolicate$ pkg-witness recognizer "-OF-" view))

                (fixer-tp (symbolicate$ pkg-witness fixer "-TP"))
                (fixer-when-recognizer (symbolicate$ pkg-witness fixer "-WHEN-" recognizer))
                (fixer-when-not-recognizer (symbolicate$ pkg-witness fixer "-WHEN-NOT-" recognizer))

                (equiv-tp (symbolicate$ pkg-witness equiv "-TP"))
                (fixer-mod-equiv (symbolicate$ pkg-witness fixer "-MOD-" equiv))
                (equiv-when-not-recognizer (symbolicate$ pkg-witness equiv "-WHEN-NOT-" recognizer))

                (view-tp (symbolicate$ pkg-witness view "-TP"))
                (view-elim (symbolicate$ pkg-witness view "-ELIM"))
                (equal-of-view (symbolicate$ pkg-witness "EQUAL-OF-" view))

                (%struct (symbolicate$ pkg-witness "%" struct))
                (struct-equal (symbolicate$ pkg-witness struct "-EQUAL"))
                (struct-equal-fc (symbolicate$ pkg-witness struct-equal "-FC"))

                ;; Epilogue
                (struct-theory (symbolicate$ pkg-witness struct "-THEORY"))
                (struct-aggressive (symbolicate$ pkg-witness struct "-AGGRESSIVE"))
                (epilogue
                 `((in-theory
                     (enable ,@(loop$ :for updater :in updaters
                                     :collect (symbolicate$ pkg-witness updater "-RW"))))

                   (deflabel ,struct-end)

                   (deftheory-static ,struct-theory
                     (set-difference-theories
                      (set-difference-theories
                       (current-theory ',struct-end)
                       (current-theory ',struct-begin))
                      ',(append
                         (list recognizer
                               creator
                               fixer
                               equiv
                               view
                               struct-equal)
                         accessors
                         updaters)))

                   (deftheory-static ,struct-aggressive
                     ',(append
                        (loop$ :for i :from 1 :to (len fields)
                              :as recognizer :in recognizers
                              :when recognizer
                              :collect (symbolicate$ pkg-witness view "-WHEN-NOT-" recognizer "-" i))
                        (loop$ :for accessor :in accessors
                              :collect (symbolicate$ pkg-witness accessor "-WHEN-NOT-" recognizer))))

                   (in-theory
                     (union-theories (current-theory ',struct-begin)
                                     (theory ',struct-theory)))))

                (body
                 `(encapsulate ()

                    (local
                      (defthm ,true-listp-of-cons
                        (equal (true-listp (cons a d))
                               (true-listp d))))

                    (local
                      (defthm ,true-listp-of-update-nth
                        (implies (force (true-listp list))
                                 (true-listp (update-nth key val list)))))

                    (local
                      (defthm ,len-of-cons
                        (equal (len (cons a d))
                               (1+ (len d)))))

                    (local
                      (defthm ,nth-of-cons
                        (equal (nth n (cons a d))
                               (if (zp n)
                                   a
                                   (nth (1- n) d)))))

                    ,@(loop$ :for i :from 1 :to (len fields)
                            :as field :in fields
                            :as recognizer :in recognizers
                            :as initial-element :in initial-elements
                            :as initial-element-name :in initial-element-names
                            :when recognizer
                            :collect `(local
                                        (defthm ,(symbolicate$ "ATOMIC-STOBJS" recognizer "-CONSTRAINTS-" i)
                                          (and (booleanp (,recognizer ,field))
                                               (,recognizer ,initial-element))
                                          :rule-classes
                                          ((:rewrite :corollary
                                                     (booleanp (,recognizer ,field)))
                                           ,@(and (not initial-element-name)
                                                  `((:rewrite :corollary
                                                              (,recognizer ,initial-element))))))))

                    ,@(loop$ :for i :from 1 :to (len fields)
                            :as field :in fields
                            :as initial-element :in initial-elements
                            :as recognizer :in recognizers
                            :as fixer :in fixers
                            :when (and recognizer
                                       fixer)
                            :collect `(local
                                        (defthm ,(symbolicate$ "ATOMIC-STOBJS" fixer "-CONSTRAINTS-" i)
                                          (and (,recognizer (,fixer ,field))
                                               (implies (,recognizer ,field)
                                                        (equal (,fixer ,field)
                                                               ,field))
                                               (implies (not (,recognizer ,field))
                                                        (equal (,fixer ,field)
                                                               ,initial-element))))))

                    ,@(loop$ :for i :from 1 :to (len fields)
                            :as equiv :in equivs
                            :as %field :in %fields
                            :as field :in fields
                            :as fixer :in fixers
                            :when fixer
                            :collect `(local
                                        (defthm ,(symbolicate$ "ATOMIC-STOBJS" equiv "-CONSTRAINTS-" i)
                                          (equal (,equiv ,%field ,field)
                                                 (equal (,fixer ,%field)
                                                        (,fixer ,field)))
                                          :hints
                                          (("Goal"
                                            :in-theory (enable ,equiv))))))

                    (local
                      (deflabel end-of-prologue))

                    (local
                      (include-book "std/lists/nth" :dir :system))

                    (local
                      (table acl2::theory-invariant-table nil nil :clear))

                    (local
                      (in-theory
                        (union-theories (current-theory 'acl2::ground-zero)
                                        (set-difference-theories
                                         (universal-theory 'end-of-prologue)
                                         (universal-theory ',struct-begin)))))

                    ,@(loop$ :for stobj-property :in stobj-property-list
                            :as recognizer :in recognizers
                            :as fixer :in fixers
                            :as equiv :in equivs
                            :when (and (not stobj-property)
                                       recognizer
                                       fixer
                                       equiv)
                            :collect `(local
                                        (in-theory
                                          (disable ,recognizer
                                                   ,fixer
                                                   ,equiv))))

                    ,@(loop$ :for absstobj-info :in absstobj-info-list
                            :when absstobj-info
                            :collect `(local
                                        (in-theory
                                          (enable ,@(strip-cars (cdr absstobj-info))))))

                    (local
                      (in-theory
                        (disable len
                                 nth
                                 update-nth)))

                    ,@(let ((exec-recognizers (loop$ :for recognizer :in recognizers
                                                    :when recognizer
                                                    :collect `(:e ,recognizer))))
                        (and exec-recognizers
                             `((local
                                 (in-theory
                                   (enable ,@exec-recognizers))))))

                    (defun ,recognizer (,struct)
                      (declare (xargs :guard t))
                      (and (true-listp ,struct)
                           (= (len ,struct) ,(len fields))
                           ,@(loop$ :for i :from 0 :to (1- (len fields))
                                   :as recognizer :in recognizers
                                   :when recognizer
                                   :collect `(,recognizer (nth ,i ,struct)))
                           t))

                    (defun-nx ,creator ()
                      (declare (xargs :guard t))
                      (list ,@initial-elements))

                    (defun ,fixer (,struct)
                      (declare (xargs :guard (,recognizer ,struct)))
                      (if (,recognizer ,struct)
                          ,struct
                          (,creator)))

                    (defun ,equiv (,%struct ,struct)
                      (declare (xargs :guard (and (,recognizer ,%struct)
                                                  (,recognizer ,struct))))
                      (equal (,fixer ,%struct)
                             (,fixer ,struct)))

                    (defun-nx ,view (,@fields)
                      (declare (xargs :guard ,(let* ((guard (loop$ :for field :in fields
                                                                  :as recognizer :in recognizers
                                                                  :when recognizer
                                                                  :collect `(,recognizer ,field))))
                                                (cond
                                                  ((null guard)
                                                   't)
                                                  ((null (cdr guard))
                                                   (car guard))
                                                  (t
                                                   (cons 'and guard))))))
                      (let (,@(loop$ :for field :in fields
                                    :as fixer :in fixers
                                    :when fixer
                                    :collect `(,field (,fixer ,field))))
                        (list ,@fields)))

                    ,@(loop$ :for i :from 0 :to (1- (len fields))
                            :as field-fixer :in fixers
                            :as accessor :in accessors
                            :collect `(defun ,accessor (,struct)
                                        (declare (xargs :guard (,recognizer ,struct)))
                                        (let ((,struct (,fixer ,struct)))
                                          ,(if field-fixer
                                               `(,field-fixer (nth ,i ,struct))
                                               `(nth ,i ,struct)))))

                    ,@(loop$ :for i :from 0 :to (1- (len fields))
                            :as field :in fields
                            :as guard-recognizer :in guard-recognizers
                            :as field-fixer :in fixers
                            :as updater :in updaters
                            :collect `(defun ,updater (,field ,struct)
                                        (declare (xargs :guard ,(if guard-recognizer
                                                                    `(and (,guard-recognizer ,field)
                                                                          (,recognizer ,struct))
                                                                    `(,recognizer ,struct))))
                                        (let (,@(and field-fixer
                                                     `((,field (,field-fixer ,field))))
                                              (,struct (,fixer ,struct)))
                                          (update-nth ,i ,field ,struct))))

                    ;; `RECOGNIZER'
                    (defthm ,recognizer-tp
                      (booleanp (,recognizer ,struct))
                      :rule-classes :type-prescription)

                    (defthm ,recognizer-cr
                      (implies (,recognizer ,struct)
                               ,(if (consp fields)
                                    `(and (consp ,struct)
                                          (true-listp ,struct))
                                    `(null ,struct)))
                      :rule-classes :compound-recognizer)

                    (defthm ,recognizer-of-creator
                      (,recognizer (,creator)))

                    (defthm ,recognizer-of-fixer
                      (,recognizer (,fixer ,struct))
                      :hints
                      (("Goal"
                        :in-theory (disable ,recognizer
                                            ,creator))))

                    (defthm ,recognizer-of-view
                      (,recognizer (,view ,@fields)))

                    ;; `FIXER'
                    (defthm ,fixer-tp
                      ,(if (consp fields)
                           `(and (consp (,fixer ,struct))
                                 (true-listp (,fixer ,struct)))
                           `(null (,fixer ,struct)))
                      :rule-classes :type-prescription)

                    (defthm ,fixer-when-recognizer
                      (implies (,recognizer ,struct)
                               (equal (,fixer ,struct)
                                      ,struct))
                      :hints
                      (("Goal"
                        :in-theory (disable ,recognizer))))

                    (defthm ,fixer-when-not-recognizer
                      (implies (not (,recognizer ,struct))
                               (equal (,fixer ,struct)
                                      (,creator)))
                      :hints
                      (("Goal"
                        :in-theory (disable ,recognizer))))

                    ;; `EQUIV'
                    (defthm ,equiv-tp
                      (booleanp (,equiv ,%struct ,struct))
                      :rule-classes :type-prescription)

                    (defequiv ,equiv
                      :hints
                      (("Goal"
                        :in-theory (disable ,fixer))))

                    (defcong ,equiv equal (,fixer ,struct) 1
                      :hints
                      (("Goal"
                        :in-theory (disable ,fixer))))

                    (defthm ,fixer-mod-equiv
                      (,equiv (,fixer ,struct) ,struct)
                      :hints
                      (("Goal"
                        :in-theory (disable ,fixer))))

                    (defthm ,equiv-when-not-recognizer
                      (implies (not (,recognizer ,struct))
                               (,equiv ,struct (,creator)))
                      :hints
                      (("Goal"
                        :in-theory (disable ,fixer))))

                    ;; `VIEW'
                    (defthm ,view-tp
                      ,(if (consp fields)
                           `(and (consp (,view ,@fields))
                                 (true-listp (,view ,@fields)))
                           `(null (,view)))
                      :rule-classes :type-prescription)

                    ,@(loop$ :for equiv :in equivs
                            :as i :from 1 :to (len fields)
                            :when (not (eq equiv 'equal))
                            :collect `(defcong ,equiv equal (,view ,@fields) ,i))

                    ,@(loop$ :for i :from 1 :to (len fields)
                            :as j :from 0 :to (1- (len fields))
                            :as field :in fields
                            :as recognizer :in recognizers
                            :as initial-element :in initial-elements
                            :when recognizer
                            :collect `(defthmd ,(symbolicate$ pkg-witness view "-WHEN-NOT-" recognizer "-" i)
                                        (implies (not (,recognizer ,field))
                                                 (equal (,view ,@fields)
                                                        (,view ,@(update-nth j initial-element fields))))))

                    ,@(and (consp fields)
                           `((defthm ,view-elim
                               (implies (,recognizer ,struct)
                                        (equal (,view ,@(loop$ :for accessor :in accessors
                                                              :collect `(,accessor ,struct)))
                                               ,struct))
                               :rule-classes
                               (:rewrite
                                :elim)
                               :hints
                               ((acl2::equal-by-nths-hint)))))

                    ,@(and (consp fields)
                           `((defthm ,equal-of-view
                               (equal (equal (,view ,@fields) (,view ,@%fields))
                                      ,(let ((body (loop$ :for equiv :in equivs
                                                         :as field :in fields
                                                         :as %field :in %fields
                                                         :collect `(,equiv ,field ,%field))))
                                         (if (consp (cdr body))
                                             (cons 'and body)
                                             (car body)))))))

                    ;; `ACCESSORS'
                    ,@(loop$ :for recognizer :in recognizers
                            :as accessor :in accessors
                            :when recognizer
                            :collect `(defthm ,(symbolicate$ pkg-witness recognizer "-OF-" accessor)
                                        (,recognizer (,accessor ,struct))
                                        :rule-classes
                                        (:rewrite
                                         :type-prescription)))

                    ,@(loop$ :for accessor :in accessors
                            :collect `(defcong ,equiv equal (,accessor ,struct) 1))

                    ,@(loop$ :for accessor :in accessors
                            :as initial-element :in initial-elements
                            :collect `(defthmd ,(symbolicate$ pkg-witness accessor "-WHEN-NOT-" recognizer)
                                        (implies (not (,recognizer ,struct))
                                                 (equal (,accessor ,struct)
                                                        ,initial-element))))

                    ,@(loop$ :for accessor :in accessors
                            :as initial-element :in initial-elements
                            :collect `(defthm ,(symbolicate$ pkg-witness accessor "-OF-" creator)
                                        (equal (,accessor (,creator))
                                               ,initial-element)))

                    ,@(loop$ :for field :in fields
                            :as fixer :in fixers
                            :as accessor :in accessors
                            :collect `(defthm ,(symbolicate$ pkg-witness accessor "-OF-" view)
                                        (equal (,accessor (,view ,@fields))
                                               ,(if fixer
                                                    `(,fixer ,field)
                                                    field))))

                    ;; `UPDATERS'
                    ,@(let ((arguments (loop$ :for accessor :in accessors
                                             :collect `(,accessor (double-rewrite ,struct)))))
                        (loop$ :for i :from 0 :to (1- (len fields))
                              :as field :in fields
                              :as updater :in updaters
                              :collect `(defthmd ,(symbolicate$ pkg-witness updater "-RW")
                                          (implies (syntaxp (not (and (consp ,struct)
                                                                      (eq (car ,struct) ',view))))
                                                   (equal (,updater ,field ,struct)
                                                          (,view ,@(update-nth i field arguments))))
                                          :hints
                                          ((acl2::equal-by-nths-hint)))))

                    ,@(loop$ :for i :from 0 :to (1- (len fields))
                            :as %field :in %fields
                            :as updater :in updaters
                            :collect `(defthm ,(symbolicate$ pkg-witness updater "-OF-" view)
                                        (equal (,updater ,%field (,view ,@fields))
                                               (,view ,@(update-nth i %field fields)))
                                        :hints
                                        ((acl2::equal-by-nths-hint))))

                    ;; `STRUCT-EQUAL'
                    (defun-nx ,struct-equal (,%struct ,struct)
                      (declare (xargs :guard t
                                      :verify-guards nil))
                      (and (,recognizer ,%struct)
                           (,recognizer ,struct)
                           ,@(loop$ :for accessor :in accessors
                                   :collect `(equal (,accessor ,%struct)
                                                    (,accessor ,struct)))))

                    (table equality ',struct ',struct-equal)

                    (defthm ,struct-equal-fc
                      (implies (,struct-equal ,%struct ,struct)
                               (equal ,%struct ,struct))
                      :rule-classes
                      ((:forward-chaining :trigger-terms
                                          ((,struct-equal ,%struct ,struct))
                                          :corollary
                                          (implies t
                                                   (implies (,struct-equal ,%struct ,struct)
                                                            (equal ,%struct ,struct)))))
                      :hints
                      ((acl2::equal-by-nths-hint)
                       ,@(and (consp fields)
                              `(("Subgoal 1"
                                 :cases ,(loop$ :for i :from 0 :to (1- (len fields))
                                               :collect `(equal acl2::n ,i)))))))))

                (stobj$a-property (make struct$a-property
                                        :name struct
                                        :recognizer recognizer
                                        :creator creator
                                        :fixer fixer
                                        :equiv equiv
                                        :fields fields
                                        :recognizers recognizers
                                        :initial-elements initial-element-names
                                        :fixers fixers
                                        :equivs equivs
                                        :stobjs stobjs
                                        :accessors accessors
                                        :updaters updaters
                                        :view view)))

           `(progn
              ,@prologue

              ,body

              ,@epilogue

              (table stobj$a ',struct ',stobj$a-property)))))))
