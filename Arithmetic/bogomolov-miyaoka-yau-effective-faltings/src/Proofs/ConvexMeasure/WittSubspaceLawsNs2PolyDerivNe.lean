import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs1744

def poly_deriv_ne_zero_of_inf_place_finrank_lem (R : ℝ) : Set ℂ := ball (0 : ℂ) (R + 1) \ closedBall 0 R

lemma measurable_lt_lem_10 (R : ℝ) : MeasurableSet (poly_deriv_ne_zero_of_inf_place_finrank_lem R) :=
  measurableSet_ball.diff measurableSet_closedBall

lemma convex_measure_le_lem_528 (R : ℝ) : volume (poly_deriv_ne_zero_of_inf_place_finrank_lem R) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt measure_ball_lt_top

lemma convex_measure_lt_lem_238 (R : ℝ) (hR : 0 ≤ R) : 0 < volume (poly_deriv_ne_zero_of_inf_place_finrank_lem R) := by
  refine (isOpen_ball.sdiff isClosed_closedBall).measure_pos (μ := volume) ?_
  refine ⟨((R + 1 / 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

lemma integral_eq_zero_lem_12 (R : ℝ) (i : ℕ) (hi : 0 < i) : ∫ T in poly_deriv_ne_zero_of_inf_place_finrank_lem R, T ^ i = 0 := by
  set L : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp (Real.pi / i)) with h_log_abs_hyp_20
  have h_step_hyp_44300 : ((Circle.exp (Real.pi / i) : Circle) : ℂ) ^ i = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    have : (i : ℂ) * (↑(Real.pi / i) * Complex.I) = Real.pi * Complex.I := by
      have : (i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I]
  have hL : MeasurePreserving L volume volume := L.measurePreserving
  have hpre : L ⁻¹' poly_deriv_ne_zero_of_inf_place_finrank_lem R = poly_deriv_ne_zero_of_inf_place_finrank_lem R := by
    ext T
    simp only [poly_deriv_ne_zero_of_inf_place_finrank_lem, mem_preimage, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
      L.norm_map]
  have := hL.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding (fun T => T ^ i) (poly_deriv_ne_zero_of_inf_place_finrank_lem R)
  rw [hpre] at this
  simp only [h_log_abs_hyp_20, rotation_apply, mul_pow, h_step_hyp_44300] at this
  rw [integral_const_mul] at this
  linear_combination (-1 / 2 : ℂ) * this

lemma coeff_integral_eq_lem (R : ℝ) (Q : ℂ[X]) :
    ∫ T in poly_deriv_ne_zero_of_inf_place_finrank_lem R, Q.eval T = (volume (poly_deriv_ne_zero_of_inf_place_finrank_lem R)).toReal * Q.coeff 0 := by
  have hint : ∀ i, IntegrableOn (fun T : ℂ => Q.coeff i * T ^ i) (poly_deriv_ne_zero_of_inf_place_finrank_lem R) := fun i =>
    (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 (R + 1))
      (by fun_prop)).mono_set (sdiff_subset.trans ball_subset_closedBall)
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  rw [Finset.sum_eq_single 0]
  · simp [measureReal_def]
  · intro i _ hi; rw [integral_const_mul, integral_eq_zero_lem_12 R i (Nat.pos_of_ne_zero hi), mul_zero]
  · intro h; simp at h

lemma det_eq_of_matrix_lem_146 {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (K : ℝ) (hK : 0 < K)
    (h : ∀ c : Fin g → ℂ, ∑ b, ‖c b‖ ^ 2 ≤ K * (star c ⬝ᵥ H.mulVec c).re) :
    K⁻¹ ^ g ≤ H.det.re := by
  have hh := hH.1
  have core_arithmetic_eq_of_has_deriv_lem_2 : H.det.re = ∏ i, hh.eigenvalues i := by
    rw [hh.det_eq_prod_eigenvalues]
    rw [← RCLike.ofReal_prod]; rfl
  rw [core_arithmetic_eq_of_has_deriv_lem_2]
  calc K⁻¹ ^ g = ∏ _i : Fin g, K⁻¹ := by simp
    _ ≤ ∏ i, hh.eigenvalues i := ?_
  gcongr with i
  have core_arithmetic_eq_lem_15176 := h (hh.eigenvectorBasis i)
  have he := hh.eigenvalues_eq i
  have hn : ∑ b, ‖(hh.eigenvectorBasis i) b‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hh.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [hn] at core_arithmetic_eq_lem_15176
  simp only [RCLike.re_to_complex] at he
  rw [← he] at core_arithmetic_eq_lem_15176
  rw [inv_le_iff_one_le_mul₀' hK]; linarith

end ConvexMeasureNs1744

namespace ConvexMeasureNs1744

lemma matrix_linear_eq_of_coeff_lem_16 {k : ℕ} {y : ℂ⸨X⸩} (h : CoreArithmeticEchelonNs2 k y) : y.order = -(k : ℤ) := by
  have hy : y ≠ 0 := by
    intro h0; have := h.1; rw [h0] at this; simp at this
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [h.1]; exact one_ne_zero)
  · by_contra hlt
    push Not at hlt
    have h1 := h.2 _ hlt
    rw [← HahnSeries.leadingCoeff_eq] at h1
    exact HahnSeries.leadingCoeff_ne_zero.mpr hy h1

lemma artin_galois_le_lem_3392 {z : ℂ⸨X⸩} (hz : z ≠ 0) (h : ∀ n < 0, z.coeff n = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have h1 := h _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at h1
  exact HahnSeries.leadingCoeff_ne_zero.mpr hz h1

lemma coeff_eq_zero_lem_348 {k : ℕ} {φ z : ℂ⸨X⸩} (hφ : CoreArithmeticEchelonNs2 k φ)
    (h : ∀ n < -(k : ℤ), (z * φ).coeff n = 0) : ∀ n < 0, z.coeff n = 0 := by
  intro n hn
  by_contra hz
  have h_step_hyp_21172 : z ≠ 0 := by rintro rfl; simp at hz
  have ho : z.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hz
  have hm := HahnSeries.coeff_mul_order_add_order z φ
  rw [matrix_linear_eq_of_coeff_lem_16 hφ] at hm
  rw [h _ (by omega)] at hm
  have hφ1 : φ.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, matrix_linear_eq_of_coeff_lem_16 hφ, hφ.1]
  rw [hφ1, mul_one] at hm
  exact HahnSeries.leadingCoeff_ne_zero.mpr h_step_hyp_21172 hm.symm

lemma polynomial_rings_eq_zero_lem_280 {u ω : ℂ⸨X⸩} (hu : ∀ n < 0, u.coeff n = 0) (hω : ∀ n < 0, ω.coeff n = 0) :
    (u * ω).coeff (-1) = 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases h_step_hyp_2520 : ω = 0
  · simp [h_step_hyp_2520]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hu0 h_step_hyp_2520]
  have := artin_galois_le_lem_3392 hu0 hu
  have := artin_galois_le_lem_3392 h_step_hyp_2520 hω
  omega

lemma coeff_eq_lem_502 {k : ℕ} (n : ℤ) {φ y ω : ℂ⸨X⸩} (hφ : CoreArithmeticEchelonNs2 k φ) (hω : ∀ m < 0, ω.coeff m = 0)
    (hy : ∀ m < -(k : ℤ), (y - φ * HahnSeries.single (-n) 1).coeff m = 0) :
    (y * ω / φ).coeff (-1) = ω.coeff (n - 1) := by
  have h_ne_zero_hyp_34 : φ ≠ 0 := by
    intro h0; have := hφ.1; rw [h0] at this; simp at this
  set δ := y - φ * HahnSeries.single (-n) 1 with hδ
  have hsplit : y * ω / φ = HahnSeries.single (-n) 1 * ω + (δ / φ) * ω := by
    rw [hδ]; field_simp; ring
  have hq : ∀ m < 0, (δ / φ).coeff m = 0 := by
    apply coeff_eq_zero_lem_348 hφ
    rw [div_mul_cancel₀ _ h_ne_zero_hyp_34]; exact hy
  rw [hsplit, HahnSeries.coeff_add, polynomial_rings_eq_zero_lem_280 hq hω, add_zero]
  have := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := ω) (a := n - 1) (b := -n)
  rw [show n - 1 + -n = -1 by ring, one_mul] at this
  exact this

def IsTensorLiouvilleEqPred8 {R : Type} [CommRing R] (ρ : R →+* ℂ) : R⸨X⸩ →+* ℂ⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by
    ext n
    simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* ℂ)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

lemma convex_measure_eq_lem_66 {R : Type} [CommRing R] (ρ : R →+* ℂ) (y : R⸨X⸩) : IsTensorLiouvilleEqPred8 ρ y = y.map ρ := rfl

lemma mvpoly_poly_eq_lem_1858 {R : Type} [CommRing R] (ρ : R →+* ℂ) (P : R[X]) (φ : R⸨X⸩) :
    IsTensorLiouvilleEqPred8 ρ (aeval φ P) = aeval (IsTensorLiouvilleEqPred8 ρ φ) (P.map ρ) := by
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  ext a n
  simp only [RingHom.comp_apply, matrix_linear_le_lem_1900, convex_measure_eq_lem_66]
  show ρ ((HahnSeries.single (0 : ℤ) a).coeff n) = _
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

def core_arithmetic_eq_lem_244 (P : Type) : Subalgebra ℂ (P → ℂ) where
  carrier := {h | ∃ M, ∀ p, ‖h p‖ ≤ M}
  mul_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, fun p => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM p) (hN p) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  add_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun p => (norm_add_le _ _).trans (add_le_add (hM p) (hN p))⟩
  algebraMap_mem' c := ⟨‖c‖, fun p => le_of_eq (by simp)⟩

abbrev ev {P : Type} (p : P) : core_arithmetic_eq_lem_244 P →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp (core_arithmetic_eq_lem_244 P).val.toRingHom

lemma witt_subspace_eq_lem_2214 {P : Type} (p : P) (h : core_arithmetic_eq_lem_244 P) : ev p h = (h : P → ℂ) p := rfl

lemma norm_le_lem_994 {P : Type} (Q : (core_arithmetic_eq_lem_244 P)[X]) (R : ℝ) :
    ∃ M, ∀ p (T : ℂ), ‖T‖ ≤ R → ‖Q.eval₂ (ev p) T‖ ≤ M := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((Q.coeff i : core_arithmetic_eq_lem_244 P) : P → ℂ) p‖ ≤ M := fun i => (Q.coeff i).2
  choose M hM using hc
  refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1), |M i| * |R| ^ i, fun p T hT => ?_⟩
  rw [eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow, witt_subspace_eq_lem_2214]
  exact mul_le_mul ((hM i p).trans (le_abs_self _))
    (pow_le_pow_left₀ (norm_nonneg _) (hT.trans (le_abs_self _)) i) (by positivity) (abs_nonneg _)

lemma norm_exists_lem_124 {P : Type} (χ : (core_arithmetic_eq_lem_244 P)[X]) (hχ : χ.Monic) :
    ∃ R ≥ (1 : ℝ), ∀ p (T : ℂ), R ≤ ‖T‖ → 1 ≤ ‖χ.eval₂ (ev p) T‖ := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((χ.coeff i : core_arithmetic_eq_lem_244 P) : P → ℂ) p‖ ≤ M := fun i => (χ.coeff i).2
  choose M hM using hc
  set n := χ.natDegree
  set M' := ∑ i ∈ Finset.range n, |M i|
  have hM' : 0 ≤ M' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M' + 1, by linarith, fun p T hT => ?_⟩
  have val_fld_5822 : 1 ≤ ‖T‖ := by linarith
  have hsum : ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤ M' * ‖T‖ ^ (n - 1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow, witt_subspace_eq_lem_2214]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    exact mul_le_mul ((hM i p).trans (le_abs_self _)) (pow_le_pow_right₀ val_fld_5822 hi')
      (by positivity) (abs_nonneg _)
  have heval : χ.eval₂ (ev p) T = T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i := by
    conv_lhs => rw [hχ.as_sum]
    simp [eval₂_finsetSum, n]
  rw [heval]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  have deriv_coeff_nat_deg_le_lem_6 : ‖T‖ ^ n = ‖T‖ * ‖T‖ ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 : 1 ≤ ‖T‖ ^ (n - 1) := one_le_pow₀ val_fld_5822
  have h2 : ‖T ^ n‖ - ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤
      ‖T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ := by
    have := norm_sub_norm_le (T ^ n) (-(∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i))
    rwa [norm_neg, sub_neg_eq_add] at this
  rw [norm_pow, deriv_coeff_nat_deg_le_lem_6] at h2
  nlinarith

end ConvexMeasureNs1744

namespace ConvexMeasureNs1744

lemma convex_measure_le_lem_380 (u h ε : ℝ) (hε : 0 < ε) : u * h ≤ u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) := by
  have h0 : 0 ≤ (u * ε - h) ^ 2 / (2 * ε) := by positivity
  have e : (u * ε - h) ^ 2 / (2 * ε) = u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) - u * h := by
    field_simp; ring
  linarith

lemma convex_measure_le_lem_1356 {q α β : ℝ} (hq : 0 ≤ q) (hα : 0 < α) (hβ : 0 ≤ β)
    (h : ∀ ε > 0, q ≤ α * ε + β / ε) : q ^ 2 ≤ 4 * α * β := by
  rcases hq.eq_or_lt with h0 | hpos
  · rw [← h0]; nlinarith
  have h1 := h (q / (2 * α)) (by positivity)
  have e1 : β / (q / (2 * α)) = 2 * α * β / q := by field_simp
  have e2 : α * (q / (2 * α)) = q / 2 := by field_simp
  rw [e1, e2] at h1
  have h3 : q / 2 ≤ 2 * α * β / q := by linarith
  rw [le_div_iff₀ hpos] at h3
  nlinarith

lemma coeff_norm_le_of_ncard_lem {A : Subalgebra ℂ ℂ⸨X⸩} (φ a y : A) (D Q : ℂ[X]) (k : ℕ) (B R : ℝ)
    (hR : 0 ≤ R) (hD : D ≠ 0) (hB0 : 0 < B) (hk : 0 < k)
    (hQ : ∀ᶠ T in cofinite, ∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x y * x a = D.eval T * Q.eval T)
    (hfin : ∀ᶠ T in cofinite, (matrix_linear_nonempty_lem_12 φ T).Finite ∧ (matrix_linear_nonempty_lem_12 φ T).ncard ≤ k)
    (hB : ∀ T ∈ poly_deriv_ne_zero_of_inf_place_finrank_lem R, ∀ x ∈ matrix_linear_nonempty_lem_12 φ T, ‖x y‖ ≤ B) (hE : derivIntegralDef φ a D ≠ ⊤) :
    ‖Q.coeff 0‖ ^ 2 * (volume (poly_deriv_ne_zero_of_inf_place_finrank_lem R)).toReal ≤ k * B ^ 2 * (derivIntegralDef φ a D).toReal := by
  set V := (volume (poly_deriv_ne_zero_of_inf_place_finrank_lem R)).toReal with hV
  have h_lt_hyp_1538 : 0 < V := ENNReal.toReal_pos (convex_measure_lt_lem_238 R hR).ne' (convex_measure_le_lem_528 R).ne
  set E := (derivIntegralDef φ a D).toReal with h_step_hyp_46612
  have h_step_hyp_4904 : 0 ≤ E := ENNReal.toReal_nonneg
  set G : ℂ → ℝ≥0∞ := fun T => ∑' x : matrix_linear_nonempty_lem_12 φ T, ‖x.1 a / D.eval T‖ₑ ^ 2 with hG
  have h_step_hyp_44528 : derivIntegralDef φ a D = ∫⁻ T, G T := rfl
  have hD' : ∀ᶠ T in cofinite, D.eval T ≠ 0 := by
    rw [Filter.eventually_cofinite]
    exact (Polynomial.finite_setOfPred_isRoot hD).subset (fun T hT => by simpa using hT)
  have h_step_hyp_58940 := hD'.and (hQ.and hfin)
  rw [Filter.eventually_cofinite] at h_step_hyp_58940
  have hae : ∀ᵐ T ∂volume, D.eval T ≠ 0 ∧
      (∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x y * x a = D.eval T * Q.eval T) ∧
      ((matrix_linear_nonempty_lem_12 φ T).Finite ∧ (matrix_linear_nonempty_lem_12 φ T).ncard ≤ k) := by
    rw [ae_iff]; exact h_step_hyp_58940.measure_zero _
  have h_eq_hyp_322 : ∀ ε > 0, ‖Q.coeff 0‖ ≤ (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
    intro ε hε
    set c1 := k * B ^ 2 * ε / 2 with hc1
    have matrix_linear_exists_lem_288 : ∀ᵐ T ∂(volume.restrict (poly_deriv_ne_zero_of_inf_place_finrank_lem R)), ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (measurable_lt_lem_10 R)] with
        T ⟨h_step_hyp_27566, h_step_hyp_55370, hf, hk'⟩ h_step_hyp_45404
      set Fs := hf.toFinset with hFs
      have h_step_hyp_14776 : G T = ∑ x ∈ Fs, ‖x a / D.eval T‖ₑ ^ 2 := by
        simp only [hG]
        rw [tsum_subtype (matrix_linear_nonempty_lem_12 φ T) (fun x => ‖x a / D.eval T‖ₑ ^ 2)]
        rw [tsum_eq_sum (s := Fs) (fun x hx => Set.indicator_of_notMem (by simpa [hFs] using hx) _)]
        exact Finset.sum_congr rfl (fun x hx => Set.indicator_of_mem (by simpa [hFs] using hx) _)
      have hQe : Q.eval T = ∑ x ∈ Fs, x y * (x a / D.eval T) := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hf] at h_step_hyp_55370
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, h_step_hyp_55370]
        field_simp
      have hcard : (Fs.card : ℝ) ≤ k := by
        rw [hFs, ← Set.ncard_eq_toFinset_card _ hf]; exact_mod_cast hk'
      have h_eq_hyp_6764 : ‖Q.eval T‖ ≤ c1 + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
        rw [hQe]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ x ∈ Fs, ‖x y * (x a / D.eval T)‖
            ≤ ∑ x ∈ Fs, (B ^ 2 * ε / 2 + ‖x a / D.eval T‖ ^ 2 / (2 * ε)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [norm_mul]
              have hxp : x ∈ matrix_linear_nonempty_lem_12 φ T := by simpa [hFs] using hx
              calc ‖x y‖ * ‖x a / D.eval T‖ ≤ B * ‖x a / D.eval T‖ :=
                    mul_le_mul_of_nonneg_right (hB T h_step_hyp_45404 x hxp) (norm_nonneg _)
                _ ≤ _ := convex_measure_le_lem_380 _ _ _ hε
          _ = Fs.card * (B ^ 2 * ε / 2) + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              ring
          _ ≤ c1 + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
              rw [hc1]
              have : (Fs.card : ℝ) * (B ^ 2 * ε / 2) ≤ k * (B ^ 2 * ε / 2) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
              linarith
      rw [h_step_hyp_14776]
      refine (ENNReal.ofReal_le_ofReal h_eq_hyp_6764).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hint : ∫⁻ T in poly_deriv_ne_zero_of_inf_place_finrank_lem R, ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 * volume (poly_deriv_ne_zero_of_inf_place_finrank_lem R) + ENNReal.ofReal (1 / (2 * ε)) * derivIntegralDef φ a D := by
      calc _ ≤ ∫⁻ T in poly_deriv_ne_zero_of_inf_place_finrank_lem R, (ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T) :=
            lintegral_mono_ae matrix_linear_exists_lem_288
        _ = ENNReal.ofReal c1 * volume (poly_deriv_ne_zero_of_inf_place_finrank_lem R) +
              ENNReal.ofReal (1 / (2 * ε)) * ∫⁻ T in poly_deriv_ne_zero_of_inf_place_finrank_lem R, G T := by
            rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            rw [h_step_hyp_44528]
            exact add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le)
    have hfinite : ENNReal.ofReal c1 * volume (poly_deriv_ne_zero_of_inf_place_finrank_lem R) + ENNReal.ofReal (1 / (2 * ε)) * derivIntegralDef φ a D
        ≠ ⊤ := by
      apply ENNReal.add_ne_top.mpr
      exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (convex_measure_le_lem_528 R).ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE⟩
    have h3 := ENNReal.toReal_mono hfinite hint
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (convex_measure_le_lem_528 R).ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h3
    have h1 : ‖Q.coeff 0‖ * V = ‖∫ T in poly_deriv_ne_zero_of_inf_place_finrank_lem R, Q.eval T‖ := by
      rw [coeff_integral_eq_lem, norm_mul, Complex.norm_real, Real.norm_of_nonneg h_lt_hyp_1538.le]; ring
    have h2 := norm_integral_le_lintegral_norm (μ := volume.restrict (poly_deriv_ne_zero_of_inf_place_finrank_lem R)) (fun T => Q.eval T)
    rw [← h1] at h2
    have h4 : ‖Q.coeff 0‖ * V ≤ c1 * V + 1 / (2 * ε) * E := by
      rw [← hV, ← h_step_hyp_46612] at h3; linarith
    have h5 : ‖Q.coeff 0‖ ≤ c1 + (1 / (2 * ε) * E) / V := by
      rw [← sub_nonneg]
      have : c1 + (1 / (2 * ε) * E) / V - ‖Q.coeff 0‖ =
          (c1 * V + 1 / (2 * ε) * E - ‖Q.coeff 0‖ * V) / V := by field_simp
      rw [this]; apply div_nonneg (by linarith) h_lt_hyp_1538.le
    have e : c1 + (1 / (2 * ε) * E) / V = (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
      rw [hc1]; field_simp
    linarith
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have := convex_measure_le_lem_1356 (norm_nonneg _) (by positivity) (by positivity) h_eq_hyp_322
  have e : 4 * (k * B ^ 2 / 2) * (E / (2 * V)) = k * B ^ 2 * E / V := by field_simp; ring
  rw [e, le_div_iff₀ h_lt_hyp_1538] at this
  linarith

end ConvexMeasureNs1744

namespace ConvexMeasureNs1744

lemma convex_measure_prop_lem_26 (val_fld_4704 : LinearRecurrenceNs130.LinearRecurrenceNs64) {R : Type} [CommRing R] {g : ℕ} (C : CoreArithmeticNs2430 R g)
    (hC : C.CoreArithmeticModelNs) (j : ℕ) (hj : 2 * g ≤ j) : CoreArithmeticEchelonNs2 j (C.f j) := by
  have val_fld_2332 : j ∉ C.card_le_of_prime_lem_16 := fun h => by have := (hC.range j h).2; omega
  refine ⟨?_, fun n hn => (val_fld_4704 g R C hC).2.2.1 j n hn (by push_cast; omega)⟩
  simpa using hC.mvpoly_poly_submodule_exists_lem_28 j val_fld_2332 j val_fld_2332

lemma convex_measure_mem_lem_242 {R : Type} [CommRing R] {g : ℕ} (C : CoreArithmeticNs2430 R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

def lift {g : ℕ} (C : CoreArithmeticNs2430 ℂ g) (n : ℕ) : C.ring :=
  ∑ i ∈ Finset.range (n + 1),
    algebraMap ℂ C.ring (C.c (2 * g) ((n - i : ℕ) : ℤ)) * ⟨C.f (2 * g + i), convex_measure_mem_lem_242 C _⟩

lemma artin_galois_eq_of_coeff_lem_22 {g : ℕ} (C : CoreArithmeticNs2430 ℂ g) (n : ℕ) : (lift C n).1 =
    ∑ i ∈ Finset.range (n + 1), C.c (2 * g) ((n - i : ℕ) : ℤ) • C.f (2 * g + i) := by
  unfold lift
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomial_rings_eq_lem_646]

lemma coeff_eq_zero_lem_210 (val_fld_4704 : LinearRecurrenceNs130.LinearRecurrenceNs64) {g : ℕ} (C : CoreArithmeticNs2430 ℂ g) (hC : C.CoreArithmeticModelNs) (n : ℕ) :
    ∀ m < -((2 * g : ℕ) : ℤ),
      ((lift C n).1 - C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m = 0 := by
  intro m hm
  have h3 := (val_fld_4704 g ℂ C hC).2.2.1
  have h_step_hyp_18768 := convex_measure_prop_lem_26 val_fld_4704 C hC (2 * g) le_rfl
  have hng : ∀ j, 2 * g ≤ j → j ∉ C.card_le_of_prime_lem_16 := fun j hj h => by have := (hC.range j h).2; omega
  rw [artin_galois_eq_of_coeff_lem_22, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  have hmul : (C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m =
      (C.f (2 * g)).coeff (m + n) := by
    have := HahnSeries.coeff_mul_single_add (x := C.f (2 * g)) (r := (1 : ℂ)) (a := m + n)
      (b := -(n : ℤ))
    rw [show m + n + -(n : ℤ) = m by ring, mul_one] at this
    exact this
  rw [hmul]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases polynomial_rings_le_of_mvpoly_poly_lem_152 : m < -((2 * g + n : ℕ) : ℤ)
  · rw [Finset.sum_eq_zero, h_step_hyp_18768.2 _ (by push_cast at polynomial_rings_le_of_mvpoly_poly_lem_152 ⊢; omega)]
    · simp
    intro i hi
    have := Finset.mem_range.mp hi
    rw [h3 (2 * g + i) m (by push_cast at polynomial_rings_le_of_mvpoly_poly_lem_152 ⊢; omega) (by push_cast at hm ⊢; omega), mul_zero]
  · push Not at polynomial_rings_le_of_mvpoly_poly_lem_152
    set i0 := (-m - 2 * g).toNat with matrix_linear_eq_zero_lem_1390
    have h_step_hyp_52224 : m = -((2 * g + i0 : ℕ) : ℤ) := by push_cast at hm polynomial_rings_le_of_mvpoly_poly_lem_152 ⊢; omega
    have h_le_hyp_9066 : i0 ≤ n := by push_cast at hm polynomial_rings_le_of_mvpoly_poly_lem_152 ⊢; omega
    rw [Finset.sum_eq_single i0]
    · rw [h_step_hyp_52224, hC.mvpoly_poly_submodule_exists_lem_28 _ (hng _ (by omega)) _ (hng _ (by omega)),
        ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one,
        CoreArithmeticNs2430.c]
      rw [sub_eq_zero]
      congr 1
      push_cast [Nat.cast_sub h_le_hyp_9066]
      ring
    · intro i _ coeff_ne_zero_of_val_lem
      rw [h_step_hyp_52224, hC.mvpoly_poly_submodule_exists_lem_28 _ (hng _ (by omega)) _ (hng _ (by omega)), if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end ConvexMeasureNs1744

namespace ConvexMeasureNs1744

lemma convex_measure_le_of_matrix_lem_8 {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (c : Fin g → ℂ) :
    0 ≤ (star c ⬝ᵥ H.mulVec c).re := by
  have := hH.posSemidef.dotProduct_mulVec_nonneg c
  exact (by simpa using (Complex.le_def.mp this).1)

set_option maxHeartbeats 800000 in
theorem ideal_exists_of_prime_lem : IsLinearRecurrenceEqPred190 := by
  intro _hL hE hF h_step_hyp_36800 g C hg sumDef_588
  obtain ⟨r, hr, hdiff, zmodDef_48⟩ := sumDef_588
  have core_arithmetic_exists_lem_758 : 0 < 2 * g := by omega
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, core_arithmetic_exists_lem_758⟩⟩
  have val_fld_4704 := hE.val_fld_2524
  set P : Set ℂ := closedBall (0 : ℂ) (r / 2) with h_step_hyp_50862
  have h_step_hyp_63062 : ∀ p : P, (p : ℂ) ∈ ball (0 : ℂ) r :=
    fun p => closedBall_subset_ball (by linarith) p.2
  have : Nonempty P := ⟨⟨0, mem_closedBall_self (by linarith)⟩⟩
  have hcb : ∀ j (w : ℤ), (fun p : P => (C p).c j w) ∈ ConvexMeasureNs1744.core_arithmetic_eq_lem_244 P := by
    intro j w
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn
      ((hdiff j w).continuousOn.mono (closedBall_subset_ball (by linarith)))
    exact ⟨M, fun p => hM p p.2⟩
  have mvpolyPolyMatrixDef_154 : ∀ p : P, (C p).CoreArithmeticModelNs ∧ (C p).card_le_of_prime_lem_16 = (C 0).card_le_of_prime_lem_16 :=
    fun p => ⟨(zmodDef_48 p (h_step_hyp_63062 p)).2, (zmodDef_48 p (h_step_hyp_63062 p)).1⟩
  obtain ⟨C₀, h_step_hyp_53678, hC₀⟩ := hE.family g P (ConvexMeasureNs1744.core_arithmetic_eq_lem_244 P) (C 0).card_le_of_prime_lem_16 (fun p => C p) mvpolyPolyMatrixDef_154 hcb
  have hf : ∀ (p : P) j, (C p).f j = ConvexMeasureNs1744.IsTensorLiouvilleEqPred8 (ConvexMeasureNs1744.ev p) (C₀.f j) :=
    fun p j => by rw [← hC₀ p]; rfl
  obtain ⟨χ, hχ, hq, -⟩ := hE.lattice g (2 * g) _ C₀ (C₀.f (2 * g)) h_step_hyp_53678 core_arithmetic_exists_lem_758
    (ConvexMeasureNs1744.convex_measure_mem_lem_242 C₀ _) (ConvexMeasureNs1744.convex_measure_prop_lem_26 val_fld_4704 C₀ h_step_hyp_53678 _ le_rfl)
  have norm_le_lem_540 : ∀ a0 a1 : Fin (2 * g), ∃ q : Fin (2 * g) → (ConvexMeasureNs1744.core_arithmetic_eq_lem_244 P)[X],
      aeval (C₀.f (2 * g)) χ * (C₀.f (2 * g + a0) * C₀.f (2 * g + a1)) =
        ∑ a, aeval (C₀.f (2 * g)) (q a) * C₀.f (2 * g + a) :=
    fun a0 a1 => hq _ (Subalgebra.mul_mem _ (ConvexMeasureNs1744.convex_measure_mem_lem_242 C₀ _)
      (ConvexMeasureNs1744.convex_measure_mem_lem_242 C₀ _))
  choose q norm_le_lem_540 using norm_le_lem_540
  obtain ⟨R, hR1, h_step_hyp_13448⟩ := ConvexMeasureNs1744.norm_exists_lem_124 χ hχ
  have hqb : ∀ a0 a1 a, ∃ M, ∀ (p : P) (T : ℂ), ‖T‖ ≤ R + 1 →
      ‖(q a0 a1 a).eval₂ (ConvexMeasureNs1744.ev p) T‖ ≤ M :=
    fun a0 a1 a => ConvexMeasureNs1744.norm_le_lem_994 _ _
  choose Mq hMq using hqb
  set MatrixLinearNs2724 := ∑ a0, ∑ a1, ∑ a, |Mq a0 a1 a| with h_step_hyp_5328
  have h_le_hyp_11626 : 0 ≤ MatrixLinearNs2724 := by positivity
  have hsub : ∀ a0 a1, ∑ a, |Mq a0 a1 a| ≤ MatrixLinearNs2724 := by
    intro a0 a1
    calc ∑ a, |Mq a0 a1 a| ≤ ∑ h_le_hyp_4932, ∑ a, |Mq a0 h_le_hyp_4932 a| :=
          Finset.single_le_sum (f := fun h_le_hyp_4932 => ∑ a, |Mq a0 h_le_hyp_4932 a|)
            (fun _ _ => by positivity) (Finset.mem_univ a1)
      _ ≤ MatrixLinearNs2724 := Finset.single_le_sum (f := fun h_ne_zero_hyp_606 => ∑ h_le_hyp_4932, ∑ a, |Mq h_ne_zero_hyp_606 h_le_hyp_4932 a|)
            (fun _ _ => by positivity) (Finset.mem_univ a0)
  have artin_galois_eq_lem_6348 : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ ConvexMeasureNs1744.poly_deriv_ne_zero_of_inf_place_finrank_lem R →
      x ⟨(C p).f (2 * g), ConvexMeasureNs1744.convex_measure_mem_lem_242 _ _⟩ = T → ∀ a : Fin (2 * g),
        ‖x ⟨(C p).f (2 * g + a), ConvexMeasureNs1744.convex_measure_mem_lem_242 _ _⟩‖ ≤ MatrixLinearNs2724 := by
    intro p x T hT h_step_hyp_16180
    set v : Fin (2 * g) → ℂ := fun a => x ⟨(C p).f (2 * g + a), ConvexMeasureNs1744.convex_measure_mem_lem_242 _ _⟩
      with core_arithmetic_eq_lem_15176
    have hrel : ∀ a0 a1, χ.eval₂ (ConvexMeasureNs1744.ev p) T * (v a0 * v a1) =
        ∑ a, (q a0 a1 a).eval₂ (ConvexMeasureNs1744.ev p) T * v a := by
      intro a0 a1
      have h := congrArg (ConvexMeasureNs1744.IsTensorLiouvilleEqPred8 (ConvexMeasureNs1744.ev p)) (norm_le_lem_540 a0 a1)
      simp only [map_mul, map_sum, ConvexMeasureNs1744.mvpoly_poly_eq_lem_1858, ← hf] at h
      have hA : aeval (⟨(C p).f (2 * g), ConvexMeasureNs1744.convex_measure_mem_lem_242 _ _⟩ : (C p).ring)
            (χ.map (ConvexMeasureNs1744.ev p)) *
          ((⟨(C p).f (2 * g + a0), ConvexMeasureNs1744.convex_measure_mem_lem_242 _ _⟩ : (C p).ring) *
            ⟨(C p).f (2 * g + a1), ConvexMeasureNs1744.convex_measure_mem_lem_242 _ _⟩) =
          ∑ a, aeval (⟨(C p).f (2 * g), ConvexMeasureNs1744.convex_measure_mem_lem_242 _ _⟩ : (C p).ring)
            ((q a0 a1 a).map (ConvexMeasureNs1744.ev p)) *
            ⟨(C p).f (2 * g + a), ConvexMeasureNs1744.convex_measure_mem_lem_242 _ _⟩ := by
        apply Subtype.ext
        push_cast [aeval_subalgebra_coe]
        exact h
      have hx := congrArg x hA
      simp only [map_mul, map_sum, ← aeval_algHom_apply, h_step_hyp_16180] at hx
      simpa [coe_aeval_eq_eval, eval_map, core_arithmetic_eq_lem_15176] using hx
    obtain ⟨am, ham⟩ := Finite.exists_max (fun a => ‖v a‖)
    have abs_sum_le_lem_246 : v ⟨0, core_arithmetic_exists_lem_758⟩ = T := by simp [core_arithmetic_eq_lem_15176, h_step_hyp_16180]
    have h_le_hyp_12414 : R < ‖T‖ ∧ ‖T‖ < R + 1 := by
      simp only [ConvexMeasureNs1744.poly_deriv_ne_zero_of_inf_place_finrank_lem, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
        not_le] at hT
      exact ⟨hT.2, hT.1⟩
    have hvm : 0 < ‖v am‖ := lt_of_lt_of_le (by rw [abs_sum_le_lem_246]; linarith) (ham ⟨0, core_arithmetic_exists_lem_758⟩)
    intro a0
    have h1 : 1 ≤ ‖χ.eval₂ (ConvexMeasureNs1744.ev p) T‖ := h_step_hyp_13448 p T h_le_hyp_12414.1.le
    have h2 : ‖χ.eval₂ (ConvexMeasureNs1744.ev p) T‖ * ‖v a0‖ * ‖v am‖ ≤ MatrixLinearNs2724 * ‖v am‖ := by
      have := congrArg norm (hrel a0 am)
      rw [norm_mul, norm_mul, ← mul_assoc] at this
      rw [this]
      calc ‖∑ a, (q a0 am a).eval₂ (ConvexMeasureNs1744.ev p) T * v a‖
          ≤ ∑ a, ‖(q a0 am a).eval₂ (ConvexMeasureNs1744.ev p) T‖ * ‖v a‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            simp only [norm_mul]
        _ ≤ ∑ a, |Mq a0 am a| * ‖v am‖ := Finset.sum_le_sum fun a _ =>
            mul_le_mul ((hMq a0 am a p T h_le_hyp_12414.2.le).trans (le_abs_self _)) (ham a) (norm_nonneg _)
              (abs_nonneg _)
        _ = (∑ a, |Mq a0 am a|) * ‖v am‖ := by rw [Finset.sum_mul]
        _ ≤ MatrixLinearNs2724 * ‖v am‖ := mul_le_mul_of_nonneg_right (hsub a0 am) (norm_nonneg _)
    have h3 : ‖χ.eval₂ (ConvexMeasureNs1744.ev p) T‖ * ‖v a0‖ ≤ MatrixLinearNs2724 := le_of_mul_le_mul_right h2 hvm
    calc ‖v a0‖ ≤ ‖χ.eval₂ (ConvexMeasureNs1744.ev p) T‖ * ‖v a0‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h1
      _ ≤ MatrixLinearNs2724 := h3
  have h_step_hyp_22396 : ∀ w : ℕ, ∃ M, ∀ p : P, ‖(C p).c (2 * g) (w : ℤ)‖ ≤ M := fun w => hcb (2 * g) w
  choose abelianHeightsDef_240 h_ne_zero_hyp_806 using h_step_hyp_22396
  set h_abs_sum_mem_hyp := ∑ w ∈ Finset.range (2 * g + 1), |abelianHeightsDef_240 w| with h_step_hyp_6836
  have h_le_hyp_11552 : 0 ≤ h_abs_sum_mem_hyp := by positivity
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B : ℝ, B = 2 * g * h_abs_sum_mem_hyp * MatrixLinearNs2724 + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [h_step_hyp_21066]; positivity
  have core_arithmetic_eq_of_matrix_lem_356 : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ ConvexMeasureNs1744.poly_deriv_ne_zero_of_inf_place_finrank_lem R →
      x ⟨(C p).f (2 * g), ConvexMeasureNs1744.convex_measure_mem_lem_242 _ _⟩ = T → ∀ n < 2 * g,
        ‖x (ConvexMeasureNs1744.lift (C p) n)‖ ≤ B := by
    intro p x T hT h_step_hyp_16180 n hn
    simp only [ConvexMeasureNs1744.lift, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), ‖(C p).c (2 * g) ((n - i : ℕ) : ℤ) *
          x ⟨(C p).f (2 * g + i), ConvexMeasureNs1744.convex_measure_mem_lem_242 _ _⟩‖
        ≤ ∑ i ∈ Finset.range (n + 1), h_abs_sum_mem_hyp * MatrixLinearNs2724 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i < 2 * g := by have := Finset.mem_range.mp hi; omega
          rw [norm_mul]
          refine mul_le_mul ?_ (artin_galois_eq_lem_6348 p x T hT h_step_hyp_16180 ⟨i, hi'⟩) (norm_nonneg _) h_le_hyp_11552
          calc _ ≤ |abelianHeightsDef_240 (n - i)| := (h_ne_zero_hyp_806 (n - i) p).trans (le_abs_self _)
            _ ≤ h_abs_sum_mem_hyp := Finset.single_le_sum (f := fun w => |abelianHeightsDef_240 w|) (fun _ _ => abs_nonneg _)
                (Finset.mem_range.mpr (by omega))
      _ = (n + 1) * (h_abs_sum_mem_hyp * MatrixLinearNs2724) := by simp
      _ ≤ B := by
          have : ((n : ℝ) + 1) ≤ 2 * g := by exact_mod_cast hn
          have : 0 ≤ h_abs_sum_mem_hyp * MatrixLinearNs2724 := by positivity
          rw [h_step_hyp_21066]; nlinarith
  obtain ⟨V, h_step_hyp_56340⟩ : ∃ V : ℝ, V = (volume (ConvexMeasureNs1744.poly_deriv_ne_zero_of_inf_place_finrank_lem R)).toReal := ⟨_, rfl⟩
  have hV : 0 < V := h_step_hyp_56340 ▸ ENNReal.toReal_pos (ConvexMeasureNs1744.convex_measure_lt_lem_238 R (by linarith)).ne'
    (ConvexMeasureNs1744.convex_measure_le_lem_528 R).ne
  have h_deriv_dvd_hyp : ∀ s ∈ ball (0 : ℂ) (r / 2), ∀ H, IsSumMatrixLtPred (C s) H → ∀ (c : Fin g → ℂ) (b : Fin g),
      ‖c b‖ ^ 2 * V ≤ ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re := by
    intro s hs H hH c b
    set p : P := ⟨s, ball_subset_closedBall hs⟩ with hp
    have hvs : (C s).CoreArithmeticModelNs := (mvpolyPolyMatrixDef_154 p).1
    set Φ : (C s).ring := ⟨(C s).f (2 * g), ConvexMeasureNs1744.convex_measure_mem_lem_242 _ _⟩ with hΦ
    set f1 : (C s).ring := ⟨(C s).f (2 * g + 1), ConvexMeasureNs1744.convex_measure_mem_lem_242 _ _⟩ with hf1
    have h_step_hyp_30238 : CoreArithmeticEchelonNs (C s).ring g := hE.val_fld_2382.1 g (C s) hvs
    have h_step_hyp_38216 : CoreArithmeticEchelonNs2 (2 * g) Φ.1 := ConvexMeasureNs1744.convex_measure_prop_lem_26 val_fld_4704 _ hvs _ le_rfl
    have h_measurable_hyp_2 : CoreArithmeticEchelonNs2 (2 * g + 1) f1.1 := ConvexMeasureNs1744.convex_measure_prop_lem_26 val_fld_4704 _ hvs _ (by omega)
    have coreArithmeticDef_1042 := hF g (C s) hvs
    set ω := ∑ i, c i • IsConvexMeasureLePred (C s) i with hω
    have hωc : ∀ a, ω.coeff (nat_deg_exists_lem_2 (C s) a - 1 : ℤ) = c a := by
      intro a
      rw [hω, HahnSeries.coeff_sum]
      simp only [HahnSeries.coeff_smul, smul_eq_mul, coreArithmeticDef_1042.1, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have sumDef_264 : ω ∈ forms (C s).ring := by
      rw [coreArithmeticDef_1042.2.1]
      simp_rw [hωc]
      exact hω
    obtain ⟨D, h_le_hyp_4568⟩ : ∃ D, CoreArithmeticNs946 (2 * g) Φ D := by
      obtain ⟨D, ⟨-, hD⟩, -⟩ := (hE.val_fld_4598 _ g (2 * g) Φ f1 h_step_hyp_30238 core_arithmetic_exists_lem_758 h_step_hyp_38216 h_measurable_hyp_2).1
      exact ⟨D, hD⟩
    have hdu := h_step_hyp_36800 _ g (2 * g) Φ f1 ω h_step_hyp_30238 core_arithmetic_exists_lem_758 h_step_hyp_38216 h_measurable_hyp_2
    obtain ⟨a', hrep⟩ := (hdu.1 sumDef_264.2).1 D h_le_hyp_4568
    have hpos : 1 ≤ nat_deg_exists_lem_2 (C s) b ∧ nat_deg_exists_lem_2 (C s) b < 2 * g := by
      have h_mem_hyp_2002 : nat_deg_exists_lem_2 (C s) b ∈ ((C s).card_le_of_prime_lem_16 : Set ℕ) := by rw [← coreArithmeticDef_1042.2.2.1.2.2]; exact ⟨b, rfl⟩
      have hmem : nat_deg_exists_lem_2 (C s) b ∈ (C s).card_le_of_prime_lem_16 := Finset.mem_coe.mp h_mem_hyp_2002
      exact hvs.range _ hmem
    obtain ⟨Q, h_ne_zero_hyp_604, hQ⟩ := (hdu.1 sumDef_264.2).2 a' D (ConvexMeasureNs1744.lift (C s) (nat_deg_exists_lem_2 (C s) b)) hrep
    have hres : ((ConvexMeasureNs1744.lift (C s) (nat_deg_exists_lem_2 (C s) b)).1 * ω / Φ.1).coeff (-1) = c b := by
      rw [ConvexMeasureNs1744.coeff_eq_lem_502 (k := 2 * g) (nat_deg_exists_lem_2 (C s) b : ℤ) h_step_hyp_38216 sumDef_264.1
        (ConvexMeasureNs1744.coeff_eq_zero_lem_210 val_fld_4704 (C s) hvs _), ← hωc b]
    have matrix_linear_eq_lem_12664 : ‖Q.coeff 0‖ = ‖c b‖ := by rw [h_ne_zero_hyp_604, hres, norm_neg]
    have h_step_hyp_9926 := hH.2 c Φ a' D (by rw [ConvexMeasureNs1744.matrix_linear_eq_of_coeff_lem_16 h_step_hyp_38216]; omega) hrep
    have hfin : ∀ᶠ T in cofinite, (matrix_linear_nonempty_lem_12 Φ T).Finite ∧ (matrix_linear_nonempty_lem_12 Φ T).ncard ≤ 2 * g := by
      have prop_fld_480 := hE.val_fld_3280 _ g (2 * g) Φ f1 h_step_hyp_30238 core_arithmetic_exists_lem_758 h_step_hyp_38216 h_measurable_hyp_2
      obtain ⟨c0, hc0, -⟩ := prop_fld_480.2.1
      have hu := prop_fld_480.2.2.2 0 (c0, Fin.elim0) hc0
      filter_upwards [hu.1] with T hT
      refine ⟨prop_fld_480.2.2.1 T, ?_⟩
      obtain ⟨-, IsPolyCoeffNatDegLePred6, hbij⟩ := hu.2 T
      rw [(hbij hT).ncard_eq]
      exact (Polynomial.ncard_rootSet_le _ _).trans IsPolyCoeffNatDegLePred6.le
    have hB' : ∀ T ∈ ConvexMeasureNs1744.poly_deriv_ne_zero_of_inf_place_finrank_lem R, ∀ x ∈ matrix_linear_nonempty_lem_12 Φ T,
        ‖x (ConvexMeasureNs1744.lift (C s) (nat_deg_exists_lem_2 (C s) b))‖ ≤ B :=
      fun T hT x hx => core_arithmetic_eq_of_matrix_lem_356 p x T hT hx _ hpos.2
    have h_step_hyp_35400 : derivIntegralDef Φ a' D ≠ ⊤ := by rw [h_step_hyp_9926]; exact ENNReal.ofReal_ne_top
    have norm_le_lem_740 := ConvexMeasureNs1744.coeff_norm_le_of_ncard_lem Φ a' _ D Q (2 * g) B R (by linarith) hrep.1 hB0 core_arithmetic_exists_lem_758
      hQ hfin hB' h_step_hyp_35400
    rw [h_step_hyp_9926, matrix_linear_eq_lem_12664, ENNReal.toReal_ofReal (ConvexMeasureNs1744.convex_measure_le_of_matrix_lem_8 H hH.1 c), ← h_step_hyp_56340] at norm_le_lem_740
    exact norm_le_lem_740
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = g * (((2 * g : ℕ) : ℝ) * B ^ 2) / V := ⟨_, rfl⟩
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨K⁻¹ ^ g, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) (by linarith : 0 < r / 2)] with s hs H hH
  apply ConvexMeasureNs1744.det_eq_of_matrix_lem_146 H hH.1 K hK0
  intro c
  calc ∑ b, ‖c b‖ ^ 2
      ≤ ∑ _b : Fin g, ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re / V := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [le_div_iff₀ hV]; exact h_deriv_dvd_hyp s hs H hH c b
    _ = K * (star c ⬝ᵥ H.mulVec c).re := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
        ring

end ConvexMeasureNs1744

theorem ConvexMeasureNs1744 : IsLinearRecurrenceEqPred190 := by
  exact ConvexMeasureNs1744.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
