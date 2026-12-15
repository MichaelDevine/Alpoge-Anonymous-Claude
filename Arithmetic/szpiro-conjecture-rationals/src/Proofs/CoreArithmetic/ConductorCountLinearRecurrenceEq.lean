module
public import Proofs.CoreArithmetic.ConductorCountCoprimeEqZero

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

private theorem linear_recurrence_eq_lem_46 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem core_arithmetic_eq_lem_742 : Primrec fun n : ℕ => 3 * n + 2 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id) (Primrec.const 2)

private theorem core_arithmetic_eq_lem_19884 : Primrec coreArithmeticDef_2496 :=
  linear_recurrence_eq_lem_46.comp (Primrec.const 2) (linear_recurrence_eq_lem_46.comp (Primrec.const 2) Primrec.succ)

private theorem computable_eq_lem_222 : Primrec convexMeasureDef_114 :=
  Primrec.nat_mul.comp (Primrec.const 104)
    (linear_recurrence_eq_lem_46.comp (core_arithmetic_eq_lem_19884.comp core_arithmetic_eq_lem_742) (Primrec.const 3))

private theorem computable_prop_lem_42 {C₁ C₂ : ℕ → ℕ} (h₁ : Computable C₁)
    (h₂ : Computable C₂) : Computable (wittSubspaceDef_334 C₁ C₂) := by
  have hs := core_arithmetic_eq_lem_742.to_comp
  have hω : Computable fun n => coreArithmeticDef_2496 (3 * n + 2) ^ 2 :=
    (linear_recurrence_eq_lem_46.comp (core_arithmetic_eq_lem_19884.comp core_arithmetic_eq_lem_742)
      (Primrec.const 2)).to_comp
  have ht : Computable fun n => wittSubspaceDef_572 C₁ C₂ (3 * n + 2) :=
    Primrec.nat_add.to_comp.comp
      ((Primrec.nat_mul.comp (Primrec.const 2)
        (computable_eq_lem_222.comp core_arithmetic_eq_lem_742)).to_comp)
      (Primrec.nat_mul.to_comp.comp (Computable.const 8)
        (Primrec.nat_add.to_comp.comp (h₁.comp hs) (h₂.comp hs)))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const (48 + 2 * wittSubspaceDef_176))
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 9) hω) ht))
    computable_eq_lem_222.to_comp) h₁

theorem core_arithmetic_eq_lem_25234 : IsCoreArithmeticEqPred1588 := by
  intro hc K C hK hC
  obtain ⟨hS, hN, -⟩ := hc K C hK hC
  exact computable_prop_lem_42 hS hN

end Corollaries.ConductorCount
