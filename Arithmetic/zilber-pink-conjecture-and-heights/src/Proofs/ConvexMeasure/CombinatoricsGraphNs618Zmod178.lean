module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart32
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72

def zmodDef_178 (Ω v : ℕ) [NeZero Ω] [NeZero v] : ZMod (Ω * v) ≃ ZMod Ω × Fin v where
  toFun x := (((x.val % Ω : ℕ) : ZMod Ω), ⟨x.val / Ω, Nat.div_lt_of_lt_mul (ZMod.val_lt x)⟩)
  invFun p := ((p.1.val + Ω * p.2.val : ℕ) : ZMod (Ω * v))
  left_inv x := by
    simp only [ZMod.val_natCast, Nat.mod_mod]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv p := by
    have h_step_hyp_61992 : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    have h1 : p.1.val < Ω := ZMod.val_lt p.1
    have hlt : p.1.val + Ω * p.2.val < Ω * v := by
      have h2 : p.2.val + 1 ≤ v := p.2.isLt
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ h_step_hyp_61992, Nat.div_eq_of_lt h1, zero_add]

variable {Ω v : ℕ} [NeZero Ω] [NeZero v]

theorem convex_measure_eq_of_zmod_lem_458 {X : towerBound → ZMod (Ω * v)} (hX : MatrixLinearNs1134 X) :
    MatrixLinearNs1134 (fun ω => (zmodDef_178 Ω v (X ω)).1) ∧ MatrixLinearNs1134 (fun ω => (zmodDef_178 Ω v (X ω)).2) ∧
      Indep (fun ω => (zmodDef_178 Ω v (X ω)).1) (fun ω => (zmodDef_178 Ω v (X ω)).2) :=
  convex_measure_iff_lem_102.mp (convex_measure_eq_lem_4042 hX (zmodDef_178 Ω v))

variable (w : CombinatoricsGraphNs232)

theorem CombinatoricsGraphNs232.convex_measure_eq_zero_of_prime_zmod_lem (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) {Γ : Type} {Z : towerBound → Γ} (h_step_hyp_30520 : Indep E Z) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (w.cone_2 P n a E) = 0 := by
  unfold CombinatoricsGraphNs232.cone_2
  split_ifs with h
  · rw [← (w.core P).convex_measure_iff_lem_276 h_step_hyp_30520.2.1, ((w.core P).convex_measure_eq_lem_6734 _ _).1, convex_measure_eq_lem_500]
    have h_eq_hyp_8818 := AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (w.sys P h) ha
    exact convex_measure_eq_zero_lem_192 h_step_hyp_30520 (h_eq_hyp_8818.coreArithmeticDef_824 E hE) (h_eq_hyp_8818.eqv.polynomial_rings_exists_lem hE) (convex_measure_eq_lem_6708 h_step_hyp_30520.2.1)
  · simp

end AnalyticZeroFree
