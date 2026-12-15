module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticPrimePart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart61
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardZmodNe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Drop
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodExists30
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Small
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
import Proofs.ConvexMeasure.EqvModelMvpolyPolyEq
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisNs38
import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2600

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ConvexMeasureNs74.exit {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {β : L ≃ₐ[ℚ] L} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : w.ArtinGaloisNs1154 ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.ConvexMeasureNs74 ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) β (fun _ : Unit => q) B e) :
    Nonempty (w.ArtinGaloisNs814 ω β q n a (S ^ 3 + 1) (B + S ^ 30) (3 * (Real.sqrt (e + 1 / S) + 1 / S)) (tau_2 S)
      (3 * (Real.sqrt (e + 1 / S) + 1 / S))) := by
  classical
  have hS : 100 ≤ S := hreg.1.1
  have h_step_hyp_57512 : S ^ 50 ≤ G := hreg.1.2.1
  have hω : w.ArtinGaloisNs846 ω := hreg.2.1
  by_cases h_step_hyp_40824 : ∃ X₀ : towerBound → convexMeasureDef_696 w.D q, MatrixLinearNs1134 X₀
  swap
  · have h_step_hyp_27792 : ∀ X₀ : towerBound → convexMeasureDef_696 w.D q, ¬ MatrixLinearNs1134 X₀ := fun X₀ hX => h_step_hyp_40824 ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (h_step_hyp_27792 E), fun X hX => absurd hX (h_step_hyp_27792 X),
      fun X hX => absurd hX (h_step_hyp_27792 X), fun X hX => absurd hX (h_step_hyp_27792 X), fun X hX => absurd hX (h_step_hyp_27792 X)⟩⟩
  obtain ⟨X₀, h_step_hyp_40824⟩ := h_step_hyp_40824
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : 0 < 1 / S := one_div_pos.2 hS0
  have h_ne_zero_hyp_1506 : 0 ≤ G := le_trans (by positivity) h_step_hyp_57512
  have hU₀ : MatrixLinearNs1134 fun o (_ : Unit) => X₀ o := artin_galois_eq_lem_10488 h_step_hyp_40824
  have hat := h (fun _ => X₀) hU₀
  have ht := artin_galois_prop_lem_3100 w (β := β) (by linarith) hω ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, hfd⟩ := hat.zmod_prop_of_prime_sum_lem_2 hreg ht (by linarith) (by linarith)
  set Z₀ : towerBound → Unit → 𝓞 L := fun o _ => w.artinGaloisDef_1058 β X₀ o with h_le_hyp_14048
  set z := absDef_484 Z₀ y with hz
  have h_step_hyp_45738 : ConvexMeasureConeNs2 Z₀ z := CoreArithmeticNs24.convex_measure_le_lem_1530 Z₀ y
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [h_le_hyp_14048, CombinatoricsGraphNs232.artinGaloisDef_1058, ho]
  have hfix : ConvexMeasureConeNs2 X₀ z := h_step_hyp_45738.mono h_eq_hyp_9734
  have h_norm_lt_hyp_44 : dist y z ≤ 1 / S := hyz
  have hrc := w.artin_galois_eq_lem_2322 z
  have h_val_hyp_268 : ConvexMeasureConeNs2 X₀ (w.matrixMatrixDef_14 z) := (w.artin_galois_prop_lem_206 z ∅ X₀).2 hfix
  have hP₀ : ∃ P ∈ ω.S, f P ≤ e + 1 / S := by
    by_contra coeff_ne_zero_of_val_lem
    push_neg at coeff_ne_zero_of_val_lem
    have hpos : ∃ P ∈ ω.S, 0 < ω.w P := by
      by_contra h0
      push_neg at h0
      have h1 : ∑ P ∈ ω.S, ω.w P ≤ 0 := Finset.sum_nonpos h0
      rw [ω.artin_galois_eq_of_sum_lem_26] at h1
      norm_num at h1
    have hlt : ∑ P ∈ ω.S, ω.w P * (e + 1 / S) < ∑ P ∈ ω.S, ω.w P * f P := by
      apply Finset.sum_lt_sum
      · exact fun P hP => mul_le_mul_of_nonneg_left (coeff_ne_zero_of_val_lem P hP).le (ω.nonneg P)
      · obtain ⟨P, hP, hw⟩ := hpos
        exact ⟨P, hP, mul_lt_mul_of_pos_left (coeff_ne_zero_of_val_lem P hP) hw⟩
    rw [← Finset.sum_mul, ω.artin_galois_eq_of_sum_lem_26, one_mul] at hlt
    linarith
  obtain ⟨P₀, h_step_hyp_46222, h_step_hyp_51696⟩ := hP₀
  have h_mem_hyp_2644 : P₀ ∈ w.IsMultiplicativeSpectrumPoint := hω (Finset.mem_coe.2 h_step_hyp_46222)
  obtain ⟨E₀, h_step_hyp_40588⟩ := (ht.2.2 P₀ h_step_hyp_46222).2.2.2
  have hd₀ := hfd P₀ h_step_hyp_46222 E₀ h_step_hyp_40588
  rw [artin_galois_eq_of_prime_zmod_lem_54] at hd₀
  have h_eq_hyp_2360 := ArtinGaloisNs2600.core_arithmetic_prop_of_prime_zmod_lem_8 w.combinatoricsGraphDef_32 P₀ ((ha.1 P₀ h_step_hyp_46222).1 ()) (MatrixLinearNs1134.mvpoly_poly_eq_lem h_step_hyp_40588.1 ())
  have hpr : norm_integral_eq_of_measurable_lem (absDef_564 z) ≤ e + 1 / S + 1 / S := by
    have h1 := w.small (w.convexMeasureDef_482 P₀ h_mem_hyp_2644) z _ h_eq_hyp_2360
    have h2 : dist (w.primeDef_126 (w.convexMeasureDef_482 P₀ h_mem_hyp_2644) z) (w.primeDef_126 (w.convexMeasureDef_482 P₀ h_mem_hyp_2644) y) ≤ dist z y :=
      ConvexMeasureReductionNs.convex_measure_le_lem_2554 _ _ z y
    have h3 : dist (w.primeDef_126 (w.convexMeasureDef_482 P₀ h_mem_hyp_2644) y) (w.combinatoricsGraphDef_32.cone_2 P₀ n a (E₀ ())) ≤ f P₀ := by
      rw [← artin_galois_eq_of_prime_lem_102 w h_mem_hyp_2644]
      exact hd₀
    have h4 := dist_triangle (w.primeDef_126 (w.convexMeasureDef_482 P₀ h_mem_hyp_2644) z) (w.primeDef_126 (w.convexMeasureDef_482 P₀ h_mem_hyp_2644) y)
      (w.combinatoricsGraphDef_32.cone_2 P₀ n a (E₀ ()))
    have h5 : dist z y ≤ 1 / S := by rw [dist_comm]; exact h_norm_lt_hyp_44
    linarith
  have h_ne_hyp_168 : dist y (w.matrixMatrixDef_14 z) ≤ e + 1 / S + 1 / S + 1 / S := by
    have h1 : dist (w.matrixMatrixDef_14 z) z = norm_integral_eq_of_measurable_lem (absDef_564 z) := hrc.2.2
    have h2 := dist_triangle y z (w.matrixMatrixDef_14 z)
    rw [dist_comm z (w.matrixMatrixDef_14 z)] at h2
    linarith
  set s := Real.sqrt (e + 1 / S) with hs
  have core_arithmetic_eq_lem_4516 : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 core_arithmetic_eq_lem_4516
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt core_arithmetic_eq_lem_4516.le
  have h_le_hyp_6178 : e ≤ s := by nlinarith [mul_nonneg he₀ (sub_nonneg.2 he)]
  have artin_galois_eq_lem_782 : ω.ConvexMeasureNs2124 s fun P => f P ≤ s := by
    unfold ConvexMeasureNs10.ConvexMeasureNs2124
    have h1 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * s ≤
        ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P :=
      Finset.sum_le_sum fun P hP => by
        have hP' := (Finset.mem_filter.1 hP).2
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hP')) (ω.nonneg P)
    have h2 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P ≤ ∑ P ∈ ω.S, ω.w P * f P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
        mul_nonneg (ω.nonneg P) (core_arithmetic_eq_zero_lem_46 P)
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P) * s ≤ s * s := by linarith
    exact le_of_mul_le_mul_right h3 hs0
  have h_step_hyp_38256 : w.WittSubspaceNs1054 ω n a β X₀ (w.matrixMatrixDef_14 z) (3 * (s + 1 / S)) (tau_2 S) (3 * (s + 1 / S)) := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω artin_galois_eq_lem_782 (by linarith) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (artin_galois_eq_of_prime_zmod_lem_22 hE)
    rw [artin_galois_eq_of_prime_zmod_lem_54] at hd
    calc dist (w.zmodZmodDef P (w.matrixMatrixDef_14 z)) (w.combinatoricsGraphDef_32.cone_2 P n a E)
        ≤ dist (w.zmodZmodDef P (w.matrixMatrixDef_14 z)) (w.zmodZmodDef P y) + dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.cone_2 P n a E) := dist_triangle _ _ _
      _ ≤ dist (w.matrixMatrixDef_14 z) y + f P := add_le_add (w.artin_galois_le_of_prime_lem_32 P (w.matrixMatrixDef_14 z) y) hd
      _ ≤ 3 * (s + 1 / S) := by rw [dist_comm]; linarith
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := convex_measure_eq_lem_4758 h_step_hyp_40824 h_val_hyp_268
  refine ⟨⟨IsConvexMeasureIffPred24 X₀ (w.matrixMatrixDef_14 z), matrix_linear_eq_of_mvpoly_poly_lem_12.1, fun X hX => ?_, fun X hX => matrix_linear_eq_of_mvpoly_poly_lem_12.1.polynomial_rings_exists_lem hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := MatrixLinearNs1134.conj h_step_hyp_40824 hX
    rw [convex_measure_exists_lem_258 h_val_hyp_268 g]
    have hN := (w.artin_galois_eq_lem_2322 (g • z)).1
    rwa [w.artin_galois_eq_lem_4952 g z] at hN
  · obtain ⟨g, rfl⟩ := MatrixLinearNs1134.conj h_step_hyp_40824 hX
    rw [convex_measure_exists_lem_258 h_val_hyp_268 g]
    refine ⟨g • y, hy.matrix_linear_eq_lem_120 g, ?_⟩
    rw [_root_.dist_smul]
    linarith
  · obtain ⟨g, rfl⟩ := MatrixLinearNs1134.conj h_step_hyp_40824 hX
    rw [convex_measure_exists_lem_258 h_val_hyp_268 g]
    exact artin_galois_prop_lem_2978 w hω (fun P hP => (ha.1 P hP).1 ()) h_step_hyp_40824 h_step_hyp_38256 g

theorem ArtinGaloisNs814.artin_galois_nonempty_of_log_zmod_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) {ϱ : ℝ≥0} (h_lt_hyp_82 : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (h_eq_hyp_4374 : ∀ X : towerBound → convexMeasureDef_696 w.D q, MatrixLinearNs1134 X → ∀ P ∈ ω.S, ∃ E : towerBound → ZMod ((P : ℕ) ^ n),
      w.ConvexMeasureNs1418 P n τ E (w.artinGaloisDef_1058 β X))
    (h : Nonempty (w.ArtinGaloisNs814 ω β q n a R B e τ ε)) :
    Nonempty (w.ArtinGaloisNs814 ω β q n a R B (e + 4 * ϱ * artinGaloisDef_72 (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have h_le_hyp_5262 : 0 ≤ 4 * (ϱ : ℝ) * artinGaloisDef_72 (2 * τ') S := by
    unfold artinGaloisDef_72
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.coreArithmeticDef_824, ζ.fix,
    fun X hX => CombinatoricsGraphNs232.ConvexMeasureNs14.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold CombinatoricsGraphNs232.WittSubspaceNs1054 at hN ⊢
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hN le_rfl ?_
  intro P hP hQ E' h_exp_le_hyp_114
  obtain ⟨E, hE⟩ := h_eq_hyp_4374 X hX P hP
  have d1 := hQ E hE
  have hpr := ConvexMeasureNs1418.convex_measure_eq_zero_lem_774 hE h_exp_le_hyp_114
  have hp0 : 0 ≤ τ := (CombinatoricsGraphNs104.convex_measure_le_lem_3616 _).trans hE.2
  have diff_on_diff_exists_lem_8 : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := AnalyticZeroFree.CombinatoricsGraphNs232.log_card_le_of_prime_zmod_lem w.combinatoricsGraphDef_32 P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast h_lt_hyp_82 m μ) (artin_galois_eq_lem_10488 hE.1) (artin_galois_eq_lem_10488 h_exp_le_hyp_114.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [artin_galois_eq_of_prime_zmod_lem_52, artin_galois_eq_of_prime_zmod_lem_52] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : artinGaloisDef_72 (τ + τ') (n * Real.log P) ≤ artinGaloisDef_72 (2 * τ') S := by
    unfold artinGaloisDef_72
    apply Real.sqrt_le_sqrt
    have h1 : (τ + τ') ^ ((3 : ℝ) / 4) ≤ (2 * τ') ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h2 : (τ + τ') * (n * Real.log P) ≤ 2 * τ' * S :=
      mul_le_mul (by linarith) (hn P hP) diff_on_diff_exists_lem_8 (by linarith)
    linarith
  have h_lt_hyp_1714 : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.zmodZmodDef P (ζ.Y X)) (w.combinatoricsGraphDef_32.cone_2 P n a E')
      ≤ dist (w.zmodZmodDef P (ζ.Y X)) (w.combinatoricsGraphDef_32.cone_2 P n a E) + dist (w.combinatoricsGraphDef_32.cone_2 P n a E) (w.combinatoricsGraphDef_32.cone_2 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * artinGaloisDef_72 (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * artinGaloisDef_72 (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * artinGaloisDef_72 (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
