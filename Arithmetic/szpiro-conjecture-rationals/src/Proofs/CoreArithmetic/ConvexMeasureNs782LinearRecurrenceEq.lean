module
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeNeZero

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

private theorem linear_recurrence_eq_lem_46 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem computable_eq_lem_818 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_eq_lem_1218 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_eq_lem_188 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => max (f n) (g n) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_eq_lem_1184 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  linear_recurrence_eq_lem_46.to_comp.comp hf hg

private theorem computable_eq_lem_752 : Computable coreArithmeticDef_2496 :=
  computable_eq_lem_1184 (Computable.const 2)
    (computable_eq_lem_1184 (Computable.const 2) (computable_eq_lem_818 Computable.id (Computable.const 1)))

private theorem computable_prop_lem_46 {K C : ℕ → ℕ} (hK : Computable K)
    (hC : Computable C) : Computable (convexMeasureDef_498 K C) := by
  have hs : Computable fun n : ℕ => 80 * n + 79 :=
    computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const 80) Computable.id) (Computable.const 79)
  exact computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1218
    (Computable.const (36 * abelianHeightsDef_430)) (computable_eq_lem_752.comp hs)) (hC.comp hs))
    (computable_eq_lem_188 (Computable.const 1) (hK.comp hs))) (Computable.const (convexMeasureDef_796 K))

private theorem computable_prop_lem_12 {K C : ℕ → ℕ} (hK : Computable K) (hC : Computable C) :
    Computable (convexMeasureDef_732 K C) :=
  computable_eq_lem_1218 (computable_prop_lem_46 hK hC)
    (computable_eq_lem_818 (Computable.const (1 + abelianHeightsDef_430 * convexMeasureDef_796 K))
      (computable_eq_lem_1218 (Computable.const 36) (computable_eq_lem_818 Computable.id (Computable.const 1))))

private theorem core_arithmetic_eq_of_computable_lem_42 {C : ℕ → ℕ} (hC : Computable C) :
    Computable (coreArithmeticDef_2294 C) :=
  computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const 104)
    (computable_eq_lem_1184 (computable_eq_lem_752.comp (computable_eq_lem_818
      (computable_eq_lem_1218 (Computable.const 3) Computable.id) (Computable.const 2)))
      (Computable.const 3))) (Computable.const 9)) hC

theorem core_arithmetic_eq_lem_5720 : IsComputableEqPred80 := by
  intro K C hK hC
  have hS := computable_prop_lem_12 hK hC
  have hN := core_arithmetic_eq_of_computable_lem_42 hS
  exact ⟨hS, hN, computable_eq_lem_1218 (Computable.const 5) (computable_eq_lem_818 hS hN),
    computable_eq_lem_818 (Computable.const 1044) hS⟩

end Corollaries.ConvexMeasureNs782
