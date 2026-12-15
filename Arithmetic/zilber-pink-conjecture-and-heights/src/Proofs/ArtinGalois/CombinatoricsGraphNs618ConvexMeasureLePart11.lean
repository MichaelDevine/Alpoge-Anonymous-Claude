module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe308
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FieldConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem convex_measure_le_of_prime_sum_lem (ω : ConvexMeasureNs10) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {M t : ℝ} (ht : 0 < t)
    (hM : ∑ P ∈ ω.S, ω.w P * f P ≤ M) : ω.ConvexMeasureNs2124 (M / t) fun P => f P ≤ t := by
  unfold ConvexMeasureNs10.ConvexMeasureNs2124
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine le_trans (le_trans (Finset.sum_le_sum fun P hP => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P _ _ => mul_nonneg (ω.nonneg P) (hf P))) hM
  exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 (Finset.mem_filter.1 hP).2)) (ω.nonneg P)

private theorem artin_galois_eq_of_prime_lem_86 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (y : w.W.M.F) :
    w.zmodZmodDef P y = w.primeDef_126 (w.convexMeasureDef_482 P hP) y := by
  unfold CombinatoricsGraphNs232.zmodZmodDef
  rw [dif_pos hP]
  rfl

private theorem artin_galois_eq_of_prime_lem_90 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {S : Subgroup convexMeasureDef_312} {N : ℕ}
    (θ : Fin N → S) (v : w.W.M.F) (i : ℕ) :
    w.zmodZmodDef P (Lift.IsConvexMeasureLePred50 θ v i) = Lift.IsConvexMeasureLePred50 θ (w.zmodZmodDef P v) i := by
  rw [artin_galois_eq_of_prime_lem_86 w hP, artin_galois_eq_of_prime_lem_86 w hP]
  unfold Lift.IsConvexMeasureLePred50
  by_cases hi : i < N
  · simp only [hi, ↓reduceDIte, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureReductionNs.convex_measure_eq_lem_7158]
    rfl
  · simp only [hi, ↓reduceDIte]
    rfl

theorem log_sqrt_exists_lem (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.artinGaloisDef_1328 ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {v : w.W.M.F} (core_arithmetic_eq_lem_15176 : w.IsRat v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (h_step_hyp_15786 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, w.IsRat u (R + δ) (B + 400 * w.artinGaloisDef_1328 * N * (R + 1) * Real.log S) ∧
      dist u (absDef_484 Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.ConvexMeasureNs2124 (σ + δ) fun P => dist (w.zmodZmodDef P u) (absDef_484 Z (w.zmodZmodDef P v)) ≤ δ + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_eq_hyp_8556 : norm_integral_eq_of_measurable_lem v ≤ R := (core_arithmetic_eq_lem_15176.range.abs_le_lem_2132 w.W.mass).1
  have h_step_hyp_14068 : 0 ≤ R := core_arithmetic_eq_lem_15176.range.convex_measure_le_lem_52 w.W.mass
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hε : 0 < δ / 4 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.convex_measure_eventually_lem_156 IsConvexMeasureExistsPred82 v hε).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.convex_measure_eventually_lem_156 IsConvexMeasureExistsPred82 (w.zmodZmodDef P v) hε)).exists
  haveI : Finite (Lift.convexMeasureDef_714 Z I) := Lift.convex_measure_eq_lem_994 Z I
  letI : Fintype (Lift.convexMeasureDef_714 Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.convexMeasureDef_714 Z I) → ℝ := fun θ =>
    dist (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ v) N) (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.convexMeasureDef_714 Z I) → ℝ := fun P θ =>
    dist (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ (w.zmodZmodDef P v)) N) (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) (w.zmodZmodDef P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.convex_measure_le_lem_3490 _ h_eq_hyp_8556 hN₀
  have coreArithmeticDef_660 : ∀ P ∈ ω.S, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P hP =>
    Lift.convex_measure_le_lem_3490 _ (by
      rw [artin_galois_eq_of_prime_lem_86 w (hω hP)]; exact (ConvexMeasureReductionNs.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs _ v).2.trans_le h_eq_hyp_8556) hN₀
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P hP => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (coreArithmeticDef_660 P hP) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.artin_galois_eq_of_sum_lem_26, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have hS2 : 100 ≤ S ^ 2 := by nlinarith
  have norm_le_lem_26 : w.artinGaloisDef_1328 ≤ S ^ 2 := by nlinarith
  have h_le_hyp_6056 : 1 ≤ δ * S := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hδ2 : 1 / S ^ 2 ≤ δ / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hu : ∀ i < N, w.IsRat (Lift.IsConvexMeasureLePred50 θ v i) R B := fun i hi => by
    unfold Lift.IsConvexMeasureLePred50
    rw [dif_pos hi, ConvexMeasureNs210.convex_measure_eq_lem_14]
    exact core_arithmetic_eq_lem_15176.matrix_linear_eq_lem_120 _
  obtain ⟨y, hy, h_step_hyp_37684, h_step_hyp_10622⟩ := log_exists_lem_4 w ω hω hS2 norm_le_lem_26 hδ2 (by linarith) hN₀ (by nlinarith) hu
    (by nlinarith) (by nlinarith) (by rw [← pow_mul]; exact hΛ)
  have diff_on_diff_exists_lem_8 : Real.log (S ^ 2) = 2 * Real.log S := by rw [Real.log_pow]; norm_num
  have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt h_le_hyp_1950.le]; ring
  have h_mem_hyp_1210 : 0 ≤ R ^ 2 / N := by positivity
  have h₁ : dist (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ v) N) (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) v) ≤ 2 * R / Real.sqrt N :=
    key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
  refine ⟨y, hy.mono (by linarith) (le_of_eq (by rw [diff_on_diff_exists_lem_8]; ring)), ?_, ?_⟩
  · linarith [dist_triangle4 y (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ v) N) (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) v) (absDef_484 Z v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + δ ^ 2 / 16 with h_step_hyp_29808
    have h_le_hyp_1318 : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos h_le_hyp_1318 (by positivity)
    have hMk := convex_measure_le_of_prime_sum_lem ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have h_abs_lt_hyp_28 : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, h_step_hyp_29808, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ δ ^ 2 / 16 * σ := by positivity
      linarith
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω h_step_hyp_10622 hMk) (by linarith) fun P hP hQ => ?_
    obtain ⟨h₂, h₃⟩ := hQ
    have e : (fun i => w.zmodZmodDef P (Lift.IsConvexMeasureLePred50 θ v i)) = Lift.IsConvexMeasureLePred50 θ (w.zmodZmodDef P v) :=
      funext fun i => artin_galois_eq_of_prime_lem_90 w (hω hP) θ v i
    rw [e] at h₂
    have h_le_hyp_10342 : 0 ≤ (N : ℝ) * σ := mul_nonneg h_le_hyp_1950.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt h_le_hyp_10342]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ (w.zmodZmodDef P v)) N) (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) (w.zmodZmodDef P v)) ≤
        2 * R / Real.sqrt (N * σ) + δ / 4 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := h₃
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε.le]
    linarith [hIP P hP, dist_triangle4 (w.zmodZmodDef P y) (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ (w.zmodZmodDef P v)) N)
      (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) (w.zmodZmodDef P v)) (absDef_484 Z (w.zmodZmodDef P v))]

theorem CombinatoricsGraphNs232.convex_measure_prop_of_log_sqrt_lem_2 (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.artinGaloisDef_1328 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {v : w.W.M.F} (core_arithmetic_eq_lem_15176 : w.IsRat v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (h_step_hyp_15786 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, w.IsRat u (R + δ) (B + 400 * w.artinGaloisDef_1328 * N * (R + 1) * Real.log S) ∧
      dist u (absDef_484 Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.ConvexMeasureNs2124 (σ + δ) fun P => ∀ x : (w.core P).W'.M.F,
        dist (w.zmodZmodDef P u) ((w.core P).convexMeasureDef_4 (absDef_484 Z x)) ≤
          dist (w.zmodZmodDef P v) ((w.core P).convexMeasureDef_4 x) + (δ + 2 * R / Real.sqrt (N * σ)) := by
  obtain ⟨u, hu, hud, h_mem_hyp_1978⟩ := log_sqrt_exists_lem w ω hω hS hc hδ hδ₁ hR hB IsConvexMeasureExistsPred82 core_arithmetic_eq_lem_15176 hN₀ hN hσ h_step_hyp_15786 hΛ
  refine ⟨u, hu, hud, ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h_mem_hyp_1978 le_rfl fun P _ hP x => ?_⟩
  rw [convex_measure_eq_lem_6622 (w.core P) IsConvexMeasureExistsPred82 x]
  have hl : dist (absDef_484 Z (w.zmodZmodDef P v)) (absDef_484 Z ((w.core P).convexMeasureDef_4 x)) ≤ dist (w.zmodZmodDef P v) ((w.core P).convexMeasureDef_4 x) := by
    have := (CoreArithmeticNs176.convex_measure_exists_lem_332 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2)).dist_le_mul (w.zmodZmodDef P v) ((w.core P).convexMeasureDef_4 x)
    simpa [absDef_484] using this
  linarith [dist_triangle (w.zmodZmodDef P u) (absDef_484 Z (w.zmodZmodDef P v)) (absDef_484 Z ((w.core P).convexMeasureDef_4 x))]

end AnalyticZeroFree.Field.Quantitative
