module

public import Proofs.AbelianHeights.AbelianHeightsNs352AbelianHeightsEqPart5

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

private theorem linear_recurrence_eq_lem_46 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem core_arithmetic_eq_lem_17950 : Primrec₂ IsCoreArithmeticLePred510 :=
  linear_recurrence_eq_lem_46.comp
    (Primrec.nat_mul.comp (Primrec.const 2)
      (linear_recurrence_eq_lem_46.comp (Primrec.const 27) (Primrec.nat_mul.comp Primrec.fst Primrec.snd)))
    Primrec.fst

private theorem linear_recurrence_eq_lem_876 : Primrec₂ abelianHeightsDef_528 :=
  Primrec.nat_mul.comp Primrec.fst
    (linear_recurrence_eq_lem_46.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))

private theorem core_arithmetic_eq_lem_4938 : Primrec abelianHeightsDef_708 :=
  Primrec.nat_mul.comp (Primrec.const _) (linear_recurrence_eq_lem_46.comp Primrec.id (Primrec.const 13))

theorem computable_eq_lem_1012 : CoreArithmeticNs3688 := by
  refine ⟨core_arithmetic_eq_lem_4938.to_comp, fun A hA => ?_⟩
  have hI : Computable (abelianHeightsDef_706 A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 43)
        (hA.comp Computable.id (Computable.const 3599)))
      (Computable.const 3800)
  have hH : Computable₂ (core_arithmetic_eq_lem_2766 A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 85) Computable.snd)
      (Primrec.nat_mul.to_comp.comp (hI.comp Computable.fst)
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)))
  have hC : Computable₂ (abelianHeightsDef_682 A) :=
    core_arithmetic_eq_lem_17950.to_comp.comp Computable.fst hH
  exact ⟨hI, hH, hC, linear_recurrence_eq_lem_876.to_comp.comp Computable.fst hC⟩

end Corollaries.AbelianHeightsNs352
