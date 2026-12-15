module
public import Proofs.ConvexMeasure.AnalyticZeroFreeDrop
public import Proofs.ConvexMeasure.AnalyticZeroFreeSplitZmodZmodLt
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyAbsLe1040
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart7
public import Proofs.CoreArithmetic.AnalyticZeroFreeMonoPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ModelMvpolyPolyEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs24ArtinGaloisNs38Part3
import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

attribute [-instance] Heights.instNeZeroNatHPowValPrime_proofs

private theorem witt_subspace_eq_of_zmod_lem_30 {Γ : Type} [Fintype Γ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) : MatrixLinearNs1134 fun o (_ : Unit) => E o := by
  have h' := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

private theorem convex_measure_eq_of_zmod_lem_394 {m : ℕ} [NeZero m] {τ : ℝ} {E : towerBound → ZMod m} {V : towerBound → ℤ} (h : ConvexMeasureNs634 τ E V) :
    CombinatoricsGraphNs150 τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨witt_subspace_eq_of_zmod_lem_30 h.1, fun _ => h.2⟩

private theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_10 (w : CombinatoricsGraphNs232) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → towerBound → ZMod ((P : ℕ) ^ n)) : w.ideal_mem_of_mvpoly_poly_lem P n (fun _ : Unit => a) E = w.cone_2 P n a (E ()) := by
  unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem core_arithmetic_prop_lem_1546
  simp [Finset.univ_unique, convex_measure_eq_lem_2852]

private theorem convex_measure_prop_of_zmod_lem_246 {m : ℕ} [NeZero m] {τ : ℝ} {E : towerBound → ZMod m} {V : towerBound → ℤ} (hV : Loc V) (g : convexMeasureDef_312)
    (h : ConvexMeasureNs634 τ E (convex_measure_eq_lem_1760 g V)) : ConvexMeasureNs634 τ (convex_measure_eq_lem_1760 g⁻¹ E) V := by
  refine ⟨h.1.convex_measure_eq_lem_1760 g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ matrixLinearDef_666 m (convex_measure_eq_lem_1760 g V) o := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := hV.convex_measure_eq_lem_1760 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : convex_measure_eq_lem_1760 g V o = convex_measure_eq_lem_1760 g V o' :=
      matrix_eq_zero_lem_168 fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [matrixLinearDef_666, h1, h2]
  have e : (fun o => convex_measure_eq_lem_1760 g⁻¹ E o ≠ matrixLinearDef_666 m V o) = convex_measure_eq_lem_1760 g⁻¹ (fun o => E o ≠ matrixLinearDef_666 m (convex_measure_eq_lem_1760 g V) o) := by
    conv_lhs => rw [← CombinatoricsGraphNs104.convex_measure_eq_lem_930 g⁻¹ V, inv_inv]
    rfl
  rw [e, convex_measure_eq_lem_3330 g⁻¹ hA]
  exact h.2

private theorem CombinatoricsGraphNs232.convex_measure_prop_of_zmod_lem_278 (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, ConvexMeasureNs1910 n a) {q : ℕ} [NeZero q] {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {x : w.A.M.F}
    {e τ ε : ℝ} (h : w.WittSubspaceNs1054 ω n a X x e τ ε) (g : convexMeasureDef_312) : w.WittSubspaceNs1054 ω n a (convex_measure_eq_lem_1760 g X) (g • x) e τ ε := by
  have hV : Loc (core_arithmetic_iff_lem_206 X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      unfold core_arithmetic_iff_lem_206
      rw [h']⟩
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
  have h_exp_le_hyp_114 : ConvexMeasureNs634 τ (convex_measure_eq_lem_1760 g⁻¹ E) (core_arithmetic_iff_lem_206 X) := convex_measure_prop_of_zmod_lem_246 hV g hE
  have hU : MatrixLinearNs1134 fun o (_ : Unit) => convex_measure_eq_lem_1760 g⁻¹ E o := witt_subspace_eq_of_zmod_lem_30 h_exp_le_hyp_114.1
  have hm := w.convex_measure_eq_of_zmod_lem_664 P h7 (fun _ : Unit => ha P hP) g hU
  rw [w.convex_measure_eq_of_prime_zmod_lem_10, w.convex_measure_eq_of_prime_zmod_lem_10] at hm
  simp only [CombinatoricsGraphNs104.convex_measure_eq_lem_930] at hm
  rw [convex_measure_eq_lem_3732, ← hm, _root_.dist_smul]
  exact hQ _ h_exp_le_hyp_114

private theorem convex_measure_eq_of_prime_zmod_lem_20 (w : CombinatoricsGraphNs232) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : towerBound → ZMod ((P : ℕ) ^ n)) : w.ideal_mem_of_mvpoly_poly_lem P n (fun _ : Unit => a) (fun _ => E) = w.cone_2 P n a E := by
  simp [CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem, core_arithmetic_prop_lem_1546, convex_measure_eq_lem_2852]

private theorem convex_measure_le_lem_240 {τ₁ τ₂ h₁ h₂ : ℝ} (h_step_hyp_15398 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hh₀ : 0 ≤ h₁) (hh : h₁ ≤ h₂) :
    artinGaloisDef_72 τ₁ h₁ ≤ artinGaloisDef_72 τ₂ h₂ := by
  unfold artinGaloisDef_72
  apply Real.sqrt_le_sqrt
  have h1 : τ₁ ^ ((3 : ℝ) / 4) ≤ τ₂ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_step_hyp_15398 hτ (by norm_num)
  have h2 : τ₁ * h₁ ≤ τ₂ * h₂ := mul_le_mul hτ hh hh₀ (h_step_hyp_15398.trans hτ)
  linarith

private theorem core_arithmetic_le_lem_4690 (w : CombinatoricsGraphNs232) {y : w.A.M.F} {R B : ℝ} (hy : IsRat w.d y R B) : norm_integral_eq_of_measurable_lem y ≤ R :=
  ConvexMeasureNs2096.convex_measure_le_lem_708 w.A.mass (CoreArithmeticNs24.IsRat.core_arithmetic_eventually_lem_16 hy) hy.range

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.exit {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : ArtinGaloisNs1154 ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.ConvexMeasureNs74 ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) (fun _ : Unit => q) B e) :
    Nonempty (w.ArtinGaloisNs814 ω q n a (S ^ 3 + 1) (B + S ^ 30) (Real.sqrt (e + 1 / S) + 1 / S) (tau_2 S)
      (Real.sqrt (e + 1 / S) + 1 / S)) := by
  classical
  have hS : 100 ≤ S := hreg.1
  have h_step_hyp_57512 : S ^ 50 ≤ G := hreg.2.1
  by_cases h_step_hyp_40824 : ∃ X₀ : towerBound → ZMod q, MatrixLinearNs1134 X₀
  swap
  · have h_step_hyp_27792 : ∀ X₀ : towerBound → ZMod q, ¬ MatrixLinearNs1134 X₀ := fun X₀ hX => h_step_hyp_40824 ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (h_step_hyp_27792 E), fun X hX => absurd hX (h_step_hyp_27792 X),
      fun X hX => absurd hX (h_step_hyp_27792 X), fun X hX => absurd hX (h_step_hyp_27792 X), fun X hX => absurd hX (h_step_hyp_27792 X)⟩⟩
  obtain ⟨X₀, h_step_hyp_40824⟩ := h_step_hyp_40824
  have hS0 : (0 : ℝ) < S := by linarith
  have h_ne_zero_hyp_1506 : 0 ≤ G := le_trans (by positivity) h_step_hyp_57512
  have hU₀ : MatrixLinearNs1134 fun o (_ : Unit) => X₀ o := witt_subspace_eq_of_zmod_lem_30 h_step_hyp_40824
  have hat := h (fun _ => X₀) hU₀
  have ht : ArtinGaloisNs2378 ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) fun _ => core_arithmetic_iff_lem_206 X₀ :=
    artin_galois_prop_lem_3100 (by linarith) ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, hfd⟩ := hat.zmod_prop_of_prime_sum_lem_2 hreg ht (by linarith) (by linarith)
  set Z₀ : towerBound → Unit → ℤ := fun o _ => core_arithmetic_iff_lem_206 X₀ o with h_le_hyp_14048
  set z := absDef_484 Z₀ y with hz
  have h_step_hyp_45738 : ConvexMeasureConeNs2 Z₀ z := by
    exact CoreArithmeticNs24.convex_measure_le_lem_1530 Z₀ y
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [h_le_hyp_14048, core_arithmetic_iff_lem_206, ho]
  have hfix : ConvexMeasureConeNs2 X₀ z := h_step_hyp_45738.mono h_eq_hyp_9734
  have h_norm_lt_hyp_44 : dist y z ≤ 1 / S := hyz
  set s := Real.sqrt (e + 1 / S) with hs
  have core_arithmetic_eq_lem_4516 : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 core_arithmetic_eq_lem_4516
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt core_arithmetic_eq_lem_4516.le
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
  have h_step_hyp_38256 : w.WittSubspaceNs1054 ω n a X₀ z (s + 1 / S) (tau_2 S) (s + 1 / S) := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω artin_galois_eq_lem_782 (by linarith [one_div_pos.2 hS0]) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (convex_measure_eq_of_zmod_lem_394 hE)
    rw [w.convex_measure_eq_of_prime_zmod_lem_10] at hd
    calc dist (w.A.primeDef_126 P z) (w.cone_2 P n a E)
        ≤ dist (w.A.primeDef_126 P z) (w.A.primeDef_126 P y) + dist (w.A.primeDef_126 P y) (w.cone_2 P n a E) := dist_triangle _ _ _
      _ ≤ dist z y + f P := add_le_add (convex_measure_le_lem_2554 P z y) hd
      _ ≤ 1 / S + s := by rw [dist_comm]; linarith
      _ = s + 1 / S := add_comm _ _
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := convex_measure_eq_lem_4758 h_step_hyp_40824 hfix
  refine ⟨⟨IsConvexMeasureIffPred24 X₀ z, matrix_linear_eq_of_mvpoly_poly_lem_12.1, fun X hX => ?_, fun X hX => matrix_linear_eq_of_mvpoly_poly_lem_12.1.polynomial_rings_exists_lem hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := MatrixLinearNs1134.conj h_step_hyp_40824 hX
    rw [convex_measure_exists_lem_258 hfix g, (convex_measure_eq_lem_924 g z).2]
    exact CoreArithmeticNs24.core_arithmetic_eq_zero_lem_502 Z₀ hy.mean
  · obtain ⟨g, rfl⟩ := MatrixLinearNs1134.conj h_step_hyp_40824 hX
    rw [convex_measure_exists_lem_258 hfix g]
    refine ⟨g • y, IsRat.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 hy g, ?_⟩
    rw [_root_.dist_smul]
    linarith [hs0.le]
  · obtain ⟨g, rfl⟩ := MatrixLinearNs1134.conj h_step_hyp_40824 hX
    rw [convex_measure_exists_lem_258 hfix g]
    exact w.convex_measure_prop_of_zmod_lem_278 (fun P hP => (ha.1 P hP).1 ()) h_step_hyp_40824 h_step_hyp_38256 g

theorem CombinatoricsGraphNs232.ArtinGaloisNs814.artin_galois_nonempty_of_log_zmod_lem {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ConvexMeasureNs1910 n a) {ϱ : ℝ≥0} (h_lt_hyp_82 : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (h_eq_hyp_4374 : ∀ X : towerBound → ZMod q, MatrixLinearNs1134 X → ∀ P ∈ ω.S, ∃ E : towerBound → ZMod ((P : ℕ) ^ n), ConvexMeasureNs634 τ E (core_arithmetic_iff_lem_206 X))
    (h : Nonempty (w.ArtinGaloisNs814 ω q n a R B e τ ε)) :
    Nonempty (w.ArtinGaloisNs814 ω q n a R B (e + 4 * ϱ * artinGaloisDef_72 (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have h_le_hyp_5262 : 0 ≤ 4 * (ϱ : ℝ) * artinGaloisDef_72 (2 * τ') S := by
    unfold artinGaloisDef_72
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.mean, ζ.fix,
    fun X hX => CombinatoricsGraphNs232.ConvexMeasureNs14.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold CombinatoricsGraphNs232.WittSubspaceNs1054 at hN ⊢
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hN le_rfl ?_
  intro P hP hQ E' h_exp_le_hyp_114
  obtain ⟨E, hE⟩ := h_eq_hyp_4374 X hX P hP
  have d1 := hQ E hE
  have hpr := ConvexMeasureNs634.convex_measure_eq_zero_lem_774 hE h_exp_le_hyp_114
  have hp0 : 0 ≤ τ := (CombinatoricsGraphNs104.convex_measure_le_lem_3616 _).trans hE.2
  have diff_on_diff_exists_lem_8 : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := CombinatoricsGraphNs232.log_card_le_of_prime_zmod_lem w P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast h_lt_hyp_82 m μ) (witt_subspace_eq_of_zmod_lem_30 hE.1) (witt_subspace_eq_of_zmod_lem_30 h_exp_le_hyp_114.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [convex_measure_eq_of_prime_zmod_lem_20, convex_measure_eq_of_prime_zmod_lem_20] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : artinGaloisDef_72 (τ + τ') (n * Real.log P) ≤ artinGaloisDef_72 (2 * τ') S :=
    convex_measure_le_lem_240 (by linarith) (by linarith) diff_on_diff_exists_lem_8 (hn P hP)
  have h_lt_hyp_1714 : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.A.primeDef_126 P (ζ.Y X)) (w.cone_2 P n a E')
      ≤ dist (w.A.primeDef_126 P (ζ.Y X)) (w.cone_2 P n a E) + dist (w.cone_2 P n a E) (w.cone_2 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * artinGaloisDef_72 (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * artinGaloisDef_72 (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * artinGaloisDef_72 (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end AnalyticZeroFree
