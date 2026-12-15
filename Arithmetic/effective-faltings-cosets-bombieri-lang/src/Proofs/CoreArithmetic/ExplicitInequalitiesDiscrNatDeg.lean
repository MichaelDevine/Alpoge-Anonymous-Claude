module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154PrimeNeZero

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

def discrNatDegAbsDef (r H : ℕ) : ℕ := (2 * r).factorial * (r * H + 1) ^ (2 * r)

def coreArithmeticDef_1260 (r H k : ℕ) : ℕ := (discrNatDegAbsDef r H * H) ^ k

def coreArithmeticDef_2496 (r M : ℕ) : ℕ := (r + 1) ^ ((r + 1) ^ M)

def coreArithmeticDef_128 (r H N : ℕ) : ℕ := coreArithmeticDef_2496 2 (4 * r * N) * ((r + 1) * (H + 1))

def coreArithmeticDef_2482 (r H k N Cb : ℕ) : ℕ :=
  r + coreArithmeticDef_128 r H N * (Cb + 5 * (coreArithmeticDef_1260 r H 2 * coreArithmeticDef_2496 r 100)) +
    5 * (coreArithmeticDef_1260 r H k * coreArithmeticDef_2496 r 100)

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
