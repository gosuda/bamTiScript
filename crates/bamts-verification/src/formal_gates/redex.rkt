#lang racket/base

(require rackunit
         racket/list
         racket/port
         racket/set
         racket/string
         redex/reduction-semantics
         (only-in "../../../../formal/redex/bytecode/compiler.rkt" compile-core src~bc))

(define-values (files ids)
  (splitf-at (vector->list (current-command-line-arguments))
             (lambda (s) (not (string-contains? s "::")))))
(define catalog (list->set ids))
(define (source file)
  (unless (member file files) (error 'redex "undeclared source ~a" file))
  (build-path (current-directory) "formal" "redex" file))

(define source-rules "ecmascript/semantics.rkt::-->source")
(define reductions
  (for/hash ([id (in-list (cons source-rules ids))]
             #:do [(define parts (string-split id "::"))]
             #:when (and (= 2 (length parts)) (not (equal? (second parts) "src~bc")))
             #:do [(define value (dynamic-require (source (first parts)) (string->symbol (second parts))))]
             #:when (reduction-relation? value))
    (values id (make-coverage value))))

(define output (current-output-port))
(define executing-file (make-parameter #f))
(define (observe thunk)
  (define name (current-test-name))
  (define parts (and (string? name) (string-split name "::")))
  (begin0 (thunk)
    (when (string? name)
      (cond
        [(string-prefix? name "control::")
         (unless (and (= 4 (length parts))
                      (set-member? catalog name)
                      (equal? (second parts) (executing-file)))
           (error 'redex "invalid control test ~a in ~a" name (executing-file)))
         (displayln name output)]
        [(set-member? catalog name)
         (unless (and (pair? parts)
                      (equal? (first parts) (executing-file)))
           (error 'redex "test ~a does not belong to ~a" name (executing-file)))
         (unless (or (hash-has-key? reductions name)
                     (and (= 3 (length parts))
                          (equal? (second parts) "rule"))
                     (and (= 2 (length parts))
                          (member (second parts) '("compile-core" "src~bc"))))
           (displayln name output))]))))

(parameterize ([current-check-handler raise]
               [current-test-case-around observe]
               [relation-coverage (hash-values reductions)]
               [current-output-port (open-output-nowhere)])
  (for ([file (in-list files)])
    (parameterize ([executing-file file])
      (dynamic-require `(submod ,(source file) test) #f))))

(for ([(id coverage) (in-hash reductions)])
  (define hits (filter (lambda (entry) (positive? (cdr entry))) (covered-cases coverage)))
  (unless (pair? hits) (error 'redex "no reduction exercised ~a" id))
  (unless (equal? id source-rules) (displayln id))
  (define file (first (string-split id "::")))
  (for ([hit (in-list hits)])
    (define rule (string-append file "::rule::" (car hit)))
    (when (set-member? catalog rule) (displayln rule))))

(define example '(add O1 O1))
(define result (compile-core example))
(define altered '(program (h0 (halt))))
(unless (equal? result '(program (h0 (const O1 r0) (mov r2 r0) (const O1 r0) (mov r3 r0) (bin add r0 r2 r3) (halt))))
  (error 'redex "unexpected add program"))
(displayln "bytecode/compiler.rkt::compile-core")
(unless (and (judgment-holds (src~bc ,example ,result))
             (not (judgment-holds (src~bc ,example ,altered))))
  (error 'redex "incorrect compilation judgment"))
(displayln "bytecode/compiler.rkt::src~bc")
