module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2600
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_10488 {Γ : Type} [Fintype Γ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) : MatrixLinearNs1134 fun o (_ : Unit) => E o := by
  have h' := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem artin_galois_eq_of_prime_zmod_lem_22 {w : CombinatoricsGraphNs232 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : towerBound → ZMod ((P : ℕ) ^ n)} {V : towerBound → 𝓞 L} (h : w.ConvexMeasureNs1418 P n τ E V) :
    w.CombinatoricsGraphNs150 P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨artin_galois_eq_lem_10488 h.1, fun _ => h.2⟩

theorem artin_galois_eq_of_prime_zmod_lem_54 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → towerBound → ZMod ((P : ℕ) ^ n)) : w.ideal_mem_of_mvpoly_poly_lem P n (fun _ : Unit => a) E = w.cone_2 P n a (E ()) := by
  unfold AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem core_arithmetic_prop_lem_1546
  simp [Finset.univ_unique, convex_measure_eq_lem_2852]

theorem artin_galois_eq_of_prime_zmod_lem_52 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : towerBound → ZMod ((P : ℕ) ^ n)) : w.ideal_mem_of_mvpoly_poly_lem P n (fun _ : Unit => a) (fun _ => E) = w.cone_2 P n a E := by
  simp [AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem, core_arithmetic_prop_lem_1546, convex_measure_eq_lem_2852]

theorem artin_galois_eq_of_prime_lem_102 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (y : w.W.M.F) :
    w.zmodZmodDef P y = w.primeDef_126 (w.convexMeasureDef_482 P hP) y := by
  unfold CombinatoricsGraphNs232.zmodZmodDef
  rw [dif_pos hP]
  rfl

theorem artin_galois_eq_of_prime_lem_72 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (g : convexMeasureDef_312) (y : w.W.M.F) :
    w.zmodZmodDef P (g • y) = g • w.zmodZmodDef P y := by
  rw [artin_galois_eq_of_prime_lem_102 w hP, artin_galois_eq_of_prime_lem_102 w hP]
  exact ConvexMeasureReductionNs.convex_measure_eq_lem_7158 _ _ g y

theorem artin_galois_prop_of_prime_zmod_lem_22 {w : CombinatoricsGraphNs232 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : towerBound → ZMod ((P : ℕ) ^ n)} {V : towerBound → 𝓞 L} (hV : Loc V) (g : convexMeasureDef_312)
    (h : w.ConvexMeasureNs1418 P n τ E (convex_measure_eq_lem_1760 g V)) : w.ConvexMeasureNs1418 P n τ (convex_measure_eq_lem_1760 g⁻¹ E) V := by
  refine ⟨h.1.convex_measure_eq_lem_1760 g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (convex_measure_eq_lem_1760 g V o) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := hV.convex_measure_eq_lem_1760 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : convex_measure_eq_lem_1760 g V o = convex_measure_eq_lem_1760 g V o' :=
      matrix_eq_zero_lem_168 fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun o => convex_measure_eq_lem_1760 g⁻¹ E o ≠ w.matrix_linear_exists_lem_470 P n (V o)) = convex_measure_eq_lem_1760 g⁻¹ (fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (convex_measure_eq_lem_1760 g V o)) := by
    conv_lhs => rw [← CombinatoricsGraphNs104.convex_measure_eq_lem_930 g⁻¹ V, inv_inv]
    rfl
  rw [e, convex_measure_eq_lem_3330 g⁻¹ hA]
  exact h.2

theorem artin_galois_prop_lem_2978 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} (hω : w.ArtinGaloisNs846 ω) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, ConvexMeasureNs1910 n a) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X)
    {x : w.W.M.F} {e τ ε : ℝ} (h : w.WittSubspaceNs1054 ω n a β X x e τ ε) (g : convexMeasureDef_312) :
    w.WittSubspaceNs1054 ω n a β (convex_measure_eq_lem_1760 g X) (g • x) e τ ε := by
  have hV : Loc (w.artinGaloisDef_1058 β X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, h']⟩
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω (Finset.mem_coe.2 hP)
  have h_exp_le_hyp_114 : w.ConvexMeasureNs1418 P n τ (convex_measure_eq_lem_1760 g⁻¹ E) (w.artinGaloisDef_1058 β X) := artin_galois_prop_of_prime_zmod_lem_22 hV g hE
  have hU : MatrixLinearNs1134 fun o (_ : Unit) => convex_measure_eq_lem_1760 g⁻¹ E o := artin_galois_eq_lem_10488 h_exp_le_hyp_114.1
  have hm := w.combinatoricsGraphDef_32.convex_measure_eq_of_zmod_lem_664 P h7 (fun _ : Unit => ha P hP) g hU
  rw [artin_galois_eq_of_prime_zmod_lem_54, artin_galois_eq_of_prime_zmod_lem_54] at hm
  simp only [CombinatoricsGraphNs104.convex_measure_eq_lem_930] at hm
  rw [artin_galois_eq_of_prime_lem_72 w hSp, ← hm]
  calc _ = dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.cone_2 P n a (convex_measure_eq_lem_1760 g⁻¹ E)) := _root_.dist_smul g _ _
    _ ≤ e := hQ _ h_exp_le_hyp_114

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2600
