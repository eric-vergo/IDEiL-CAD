import LeanKernel

open LeanKernel Solid

#eval match (block (vec 0 0 0) (vec 1 1 1) ∪ ball (vec 0 0 0) 1).report with
  | .ok r => toString r.volume
  | .error e => e.why
