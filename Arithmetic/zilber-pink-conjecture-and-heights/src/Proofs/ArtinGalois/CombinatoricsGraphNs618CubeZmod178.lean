module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod178
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGaloisExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72 AnalyticZeroFree.Field

section Cube
variable {D : Type} [Fintype D] [DecidableEq D] {Ω v : ℕ} [NeZero Ω] [NeZero v]

def zmodDef_178 (D : Type) (Ω v : ℕ) [NeZero Ω] [NeZero v] : convexMeasureDef_696 D (Ω * v) ≃ convexMeasureDef_696 D Ω × (D → Fin v) where
  toFun x := (fun j => (AnalyticZeroFree.zmodDef_178 Ω v (x j)).1, fun j => (AnalyticZeroFree.zmodDef_178 Ω v (x j)).2)
  invFun p := fun j => (AnalyticZeroFree.zmodDef_178 Ω v).symm (p.1 j, p.2 j)
  left_inv x := by
    funext j
    simp
  right_inv p := by
    ext j
    · simp
    · simp

theorem artin_galois_eq_lem_410 (x : convexMeasureDef_696 D (Ω * v)) (j : D) :
    ((zmodDef_178 D Ω v x).2 j).val = injDef_126 Ω x j := rfl

theorem convex_measure_eq_of_zmod_lem_458 {X : towerBound → convexMeasureDef_696 D (Ω * v)} (hX : MatrixLinearNs1134 X) :
    MatrixLinearNs1134 (fun ω => (zmodDef_178 D Ω v (X ω)).1) ∧ MatrixLinearNs1134 (fun ω => (zmodDef_178 D Ω v (X ω)).2) ∧
      Indep (fun ω => (zmodDef_178 D Ω v (X ω)).1) (fun ω => (zmodDef_178 D Ω v (X ω)).2) :=
  convex_measure_iff_lem_102.mp (convex_measure_eq_lem_4042 hX (zmodDef_178 D Ω v))

theorem sum_eq_lem_2410 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (x : convexMeasureDef_696 D (Ω * v)) :
    core_arithmetic_iff_lem_206 b x = core_arithmetic_iff_lem_206 b (zmodDef_178 D Ω v x).1 + ∑ c, (((Ω * ((zmodDef_178 D Ω v x).2 c).val : ℕ) : ℤ)) • b c := by
  unfold core_arithmetic_iff_lem_206
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← add_smul]
  congr 1
  show (((x c).val : ℕ) : ℤ) = (((((x c).val % Ω : ℕ) : ZMod Ω).val : ℕ) : ℤ) + ((Ω * ((x c).val / Ω) : ℕ) : ℤ)
  rw [ZMod.val_natCast, Nat.mod_mod]
  exact_mod_cast (Nat.mod_add_div _ _).symm

end Cube

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem convex_measure_eq_zero_of_prime_zmod_lem (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) {Γ : Type} {Z : towerBound → Γ} (h_step_hyp_30520 : Indep E Z) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (w.combinatoricsGraphDef_32.cone_2 P n a E) = 0 :=
  w.combinatoricsGraphDef_32.convex_measure_eq_zero_of_prime_zmod_lem P ha hE h_step_hyp_30520

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
