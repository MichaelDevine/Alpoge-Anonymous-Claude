import Mathlib

namespace AuxNs1944.AuxNs5077

open NumberField IsDedekindDomain WithZero Module
open scoped nonZeroDivisors

theorem computable_lem_48 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

variable {k : Type} [Field k] [NumberField k]
end AuxNs1944.AuxNs5077
