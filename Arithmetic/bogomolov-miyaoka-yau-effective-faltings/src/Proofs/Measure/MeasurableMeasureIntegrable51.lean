import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.Measure.MeasureIntegralMvpoly7

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs5449

def aux_decl_558 (R : ℝ) : Set ℂ := ball (0 : ℂ) (R + 1) \ closedBall 0 R

lemma measurable_lem_101 (R : ℝ) : MeasurableSet (aux_decl_558 R) :=
  measurableSet_ball.diff measurableSet_closedBall

lemma measure_lt_lem_2 (R : ℝ) : volume (aux_decl_558 R) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt measure_ball_lt_top

lemma measure_lt_lem_5 (R : ℝ) (hR : 0 ≤ R) : 0 < volume (aux_decl_558 R) := by
  refine (isOpen_ball.sdiff isClosed_closedBall).measure_pos (μ := volume) ?_
  refine ⟨((R + 1 / 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

lemma aux_sym_4721 (R : ℝ) (i : ℕ) (hi : 0 < i) : ∫ T in aux_decl_558 R, T ^ i = 0 := by
  set L : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp (Real.pi / i)) with h_step_47527
  have h_step_39142 : ((Circle.exp (Real.pi / i) : Circle) : ℂ) ^ i = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    have : (i : ℂ) * (↑(Real.pi / i) * Complex.I) = Real.pi * Complex.I := by
      have : (i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I]
  have hL : MeasurePreserving L volume volume := L.measurePreserving
  have hpre : L ⁻¹' aux_decl_558 R = aux_decl_558 R := by
    ext T
    simp only [aux_decl_558, mem_preimage, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
      L.norm_map]
  have := hL.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding (fun T => T ^ i) (aux_decl_558 R)
  rw [hpre] at this
  simp only [h_step_47527, rotation_apply, mul_pow, h_step_39142] at this
  rw [integral_const_mul] at this
  linear_combination (-1 / 2 : ℂ) * this

lemma measure_integral_eq_of_poly_lem (R : ℝ) (Q : ℂ[X]) :
    ∫ T in aux_decl_558 R, Q.eval T = (volume (aux_decl_558 R)).toReal * Q.coeff 0 := by
  have hint : ∀ i, IntegrableOn (fun T : ℂ => Q.coeff i * T ^ i) (aux_decl_558 R) := fun i =>
    (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 (R + 1))
      (by fun_prop)).mono_set (sdiff_subset.trans ball_subset_closedBall)
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  rw [Finset.sum_eq_single 0]
  · simp [measureReal_def]
  · intro i _ hi; rw [integral_const_mul, aux_sym_4721 R i (Nat.pos_of_ne_zero hi), mul_zero]
  · intro h; simp at h

lemma det_of_matrix_lem_9 {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (K : ℝ) (hK : 0 < K)
    (h : ∀ c : Fin g → ℂ, ∑ b, ‖c b‖ ^ 2 ≤ K * (star c ⬝ᵥ H.mulVec c).re) :
    K⁻¹ ^ g ≤ H.det.re := by
  have hh := hH.1
  have aux_sym_8919 : H.det.re = ∏ i, hh.eigenvalues i := by
    rw [hh.det_eq_prod_eigenvalues]
    rw [← RCLike.ofReal_prod]; rfl
  rw [aux_sym_8919]
  calc K⁻¹ ^ g = ∏ _i : Fin g, K⁻¹ := by simp
    _ ≤ ∏ i, hh.eigenvalues i := ?_
  gcongr with i
  have aux_sym_6589 := h (hh.eigenvectorBasis i)
  have he := hh.eigenvalues_eq i
  have hn : ∑ b, ‖(hh.eigenvectorBasis i) b‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hh.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [hn] at aux_sym_6589
  simp only [RCLike.re_to_complex] at he
  rw [← he] at aux_sym_6589
  rw [inv_le_iff_one_le_mul₀' hK]; linarith

end AuxNs5449

namespace AuxNs5449

lemma eq_of_laurent_lem_19 {k : ℕ} {y : ℂ⸨X⸩} (h : AuxNs2916 k y) : y.order = -(k : ℤ) := by
  have hy : y ≠ 0 := by
    intro h0; have := h.1; rw [h0] at this; simp at this
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [h.1]; exact one_ne_zero)
  · by_contra hlt
    push Not at hlt
    have h1 := h.2 _ hlt
    rw [← HahnSeries.leadingCoeff_eq] at h1
    exact HahnSeries.leadingCoeff_ne_zero.mpr hy h1

lemma aux_le_lem_9660 {z : ℂ⸨X⸩} (hz : z ≠ 0) (h : ∀ n < 0, z.coeff n = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have h1 := h _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at h1
  exact HahnSeries.leadingCoeff_ne_zero.mpr hz h1

lemma coeff_eq_zero_of_laurent_complex_lem_6 {k : ℕ} {φ z : ℂ⸨X⸩} (hφ : AuxNs2916 k φ)
    (h : ∀ n < -(k : ℤ), (z * φ).coeff n = 0) : ∀ n < 0, z.coeff n = 0 := by
  intro n hn
  by_contra hz
  have h_step_18726 : z ≠ 0 := by rintro rfl; simp at hz
  have ho : z.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hz
  have hm := HahnSeries.coeff_mul_order_add_order z φ
  rw [eq_of_laurent_lem_19 hφ] at hm
  rw [h _ (by omega)] at hm
  have hφ1 : φ.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, eq_of_laurent_lem_19 hφ, hφ.1]
  rw [hφ1, mul_one] at hm
  exact HahnSeries.leadingCoeff_ne_zero.mpr h_step_18726 hm.symm

lemma aux_eq_zero_lem_1071 {u ω : ℂ⸨X⸩} (hu : ∀ n < 0, u.coeff n = 0) (hω : ∀ n < 0, ω.coeff n = 0) :
    (u * ω).coeff (-1) = 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases h_step_2164 : ω = 0
  · simp [h_step_2164]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hu0 h_step_2164]
  have := aux_le_lem_9660 hu0 hu
  have := aux_le_lem_9660 h_step_2164 hω
  omega

lemma coeff_eq_of_laurent_complex_lem_2 {k : ℕ} (n : ℤ) {φ y ω : ℂ⸨X⸩} (hφ : AuxNs2916 k φ) (hω : ∀ m < 0, ω.coeff m = 0)
    (hy : ∀ m < -(k : ℤ), (y - φ * HahnSeries.single (-n) 1).coeff m = 0) :
    (y * ω / φ).coeff (-1) = ω.coeff (n - 1) := by
  have h_step_1004 : φ ≠ 0 := by
    intro h0; have := hφ.1; rw [h0] at this; simp at this
  set δ := y - φ * HahnSeries.single (-n) 1 with hδ
  have hsplit : y * ω / φ = HahnSeries.single (-n) 1 * ω + (δ / φ) * ω := by
    rw [hδ]; field_simp; ring
  have hq : ∀ m < 0, (δ / φ).coeff m = 0 := by
    apply coeff_eq_zero_of_laurent_complex_lem_6 hφ
    rw [div_mul_cancel₀ _ h_step_1004]; exact hy
  rw [hsplit, HahnSeries.coeff_add, aux_eq_zero_lem_1071 hq hω, add_zero]
  have := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := ω) (a := n - 1) (b := -n)
  rw [show n - 1 + -n = -1 by ring, one_mul] at this
  exact this

def aux_decl_402 {R : Type} [CommRing R] (ρ : R →+* ℂ) : R⸨X⸩ →+* ℂ⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by
    ext n
    simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* ℂ)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

lemma eq_of_laurent_ring_hom_lem {R : Type} [CommRing R] (ρ : R →+* ℂ) (y : R⸨X⸩) : aux_decl_402 ρ y = y.map ρ := rfl

lemma aeval_eq_of_laurent_ring_hom_lem_2 {R : Type} [CommRing R] (ρ : R →+* ℂ) (P : R[X]) (φ : R⸨X⸩) :
    aux_decl_402 ρ (aeval φ P) = aeval (aux_decl_402 ρ φ) (P.map ρ) := by
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  ext a n
  simp only [RingHom.comp_apply, laurent_alg_hom_eq_lem_28, eq_of_laurent_ring_hom_lem]
  show ρ ((HahnSeries.single (0 : ℤ) a).coeff n) = _
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

def aux_decl_379 (P : Type) : Subalgebra ℂ (P → ℂ) where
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

abbrev ev {P : Type} (p : P) : aux_decl_379 P →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp (aux_decl_379 P).val.toRingHom

lemma aux_eq_lem_10329 {P : Type} (p : P) (h : aux_decl_379 P) : ev p h = (h : P → ℂ) p := rfl

lemma norm_le_lem_256 {P : Type} (Q : (aux_decl_379 P)[X]) (R : ℝ) :
    ∃ M, ∀ p (T : ℂ), ‖T‖ ≤ R → ‖Q.eval₂ (ev p) T‖ ≤ M := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((Q.coeff i : aux_decl_379 P) : P → ℂ) p‖ ≤ M := fun i => (Q.coeff i).2
  choose M hM using hc
  refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1), |M i| * |R| ^ i, fun p T hT => ?_⟩
  rw [eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow, aux_eq_lem_10329]
  exact mul_le_mul ((hM i p).trans (le_abs_self _))
    (pow_le_pow_left₀ (norm_nonneg _) (hT.trans (le_abs_self _)) i) (by positivity) (abs_nonneg _)

lemma complex_norm_le_of_poly_lem_2 {P : Type} (χ : (aux_decl_379 P)[X]) (hχ : χ.Monic) :
    ∃ R ≥ (1 : ℝ), ∀ p (T : ℂ), R ≤ ‖T‖ → 1 ≤ ‖χ.eval₂ (ev p) T‖ := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((χ.coeff i : aux_decl_379 P) : P → ℂ) p‖ ≤ M := fun i => (χ.coeff i).2
  choose M hM using hc
  set n := χ.natDegree
  set M' := ∑ i ∈ Finset.range n, |M i|
  have hM' : 0 ≤ M' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M' + 1, by linarith, fun p T hT => ?_⟩
  have aux_sym_9572 : 1 ≤ ‖T‖ := by linarith
  have hsum : ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤ M' * ‖T‖ ^ (n - 1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow, aux_eq_lem_10329]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    exact mul_le_mul ((hM i p).trans (le_abs_self _)) (pow_le_pow_right₀ aux_sym_9572 hi')
      (by positivity) (abs_nonneg _)
  have heval : χ.eval₂ (ev p) T = T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i := by
    conv_lhs => rw [hχ.as_sum]
    simp [eval₂_finsetSum, n]
  rw [heval]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  have aux_sym_5406 : ‖T‖ ^ n = ‖T‖ * ‖T‖ ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 : 1 ≤ ‖T‖ ^ (n - 1) := one_le_pow₀ aux_sym_9572
  have h2 : ‖T ^ n‖ - ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤
      ‖T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ := by
    have := norm_sub_norm_le (T ^ n) (-(∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i))
    rwa [norm_neg, sub_neg_eq_add] at this
  rw [norm_pow, aux_sym_5406] at h2
  nlinarith

end AuxNs5449

namespace AuxNs5449

lemma aux_le_lem_873 (u h ε : ℝ) (hε : 0 < ε) : u * h ≤ u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) := by
  have h0 : 0 ≤ (u * ε - h) ^ 2 / (2 * ε) := by positivity
  have e : (u * ε - h) ^ 2 / (2 * ε) = u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) - u * h := by
    field_simp; ring
  linarith

lemma aux_le_lem_3380 {q α β : ℝ} (hq : 0 ≤ q) (hα : 0 < α) (hβ : 0 ≤ β)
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

lemma measure_norm_le_of_poly_lem {A : Subalgebra ℂ ℂ⸨X⸩} (φ a y : A) (D Q : ℂ[X]) (k : ℕ) (B R : ℝ)
    (hR : 0 ≤ R) (hD : D ≠ 0) (hB0 : 0 < B) (hk : 0 < k)
    (hQ : ∀ᶠ T in cofinite, ∑ᶠ x ∈ aux_sym_8060 φ T, x y * x a = D.eval T * Q.eval T)
    (hfin : ∀ᶠ T in cofinite, (aux_sym_8060 φ T).Finite ∧ (aux_sym_8060 φ T).ncard ≤ k)
    (hB : ∀ T ∈ aux_decl_558 R, ∀ x ∈ aux_sym_8060 φ T, ‖x y‖ ≤ B) (hE : aux_sym_1195 φ a D ≠ ⊤) :
    ‖Q.coeff 0‖ ^ 2 * (volume (aux_decl_558 R)).toReal ≤ k * B ^ 2 * (aux_sym_1195 φ a D).toReal := by
  set V := (volume (aux_decl_558 R)).toReal with hV
  have h_step_37292 : 0 < V := ENNReal.toReal_pos (measure_lt_lem_5 R hR).ne' (measure_lt_lem_2 R).ne
  set E := (aux_sym_1195 φ a D).toReal with h_step_41183
  have h_step_4308 : 0 ≤ E := ENNReal.toReal_nonneg
  set G : ℂ → ℝ≥0∞ := fun T => ∑' x : aux_sym_8060 φ T, ‖x.1 a / D.eval T‖ₑ ^ 2 with hG
  have h_step_39328 : aux_sym_1195 φ a D = ∫⁻ T, G T := rfl
  have hD' : ∀ᶠ T in cofinite, D.eval T ≠ 0 := by
    rw [Filter.eventually_cofinite]
    exact (Polynomial.finite_setOfPred_isRoot hD).subset (fun T hT => by simpa using hT)
  have h_step_52168 := hD'.and (hQ.and hfin)
  rw [Filter.eventually_cofinite] at h_step_52168
  have hae : ∀ᵐ T ∂volume, D.eval T ≠ 0 ∧
      (∑ᶠ x ∈ aux_sym_8060 φ T, x y * x a = D.eval T * Q.eval T) ∧
      ((aux_sym_8060 φ T).Finite ∧ (aux_sym_8060 φ T).ncard ≤ k) := by
    rw [ae_iff]; exact h_step_52168.measure_zero _
  have h_step_2030 : ∀ ε > 0, ‖Q.coeff 0‖ ≤ (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
    intro ε hε
    set c1 := k * B ^ 2 * ε / 2 with hc1
    have aux_sym_2202 : ∀ᵐ T ∂(volume.restrict (aux_decl_558 R)), ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (measurable_lem_101 R)] with
        T ⟨h_step_24382, h_step_49029, hf, hk'⟩ h_step_40075
      set Fs := hf.toFinset with hFs
      have h_step_13020 : G T = ∑ x ∈ Fs, ‖x a / D.eval T‖ₑ ^ 2 := by
        simp only [hG]
        rw [tsum_subtype (aux_sym_8060 φ T) (fun x => ‖x a / D.eval T‖ₑ ^ 2)]
        rw [tsum_eq_sum (s := Fs) (fun x hx => Set.indicator_of_notMem (by simpa [hFs] using hx) _)]
        exact Finset.sum_congr rfl (fun x hx => Set.indicator_of_mem (by simpa [hFs] using hx) _)
      have hQe : Q.eval T = ∑ x ∈ Fs, x y * (x a / D.eval T) := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hf] at h_step_49029
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, h_step_49029]
        field_simp
      have hcard : (Fs.card : ℝ) ≤ k := by
        rw [hFs, ← Set.ncard_eq_toFinset_card _ hf]; exact_mod_cast hk'
      have h_step_38824 : ‖Q.eval T‖ ≤ c1 + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
        rw [hQe]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ x ∈ Fs, ‖x y * (x a / D.eval T)‖
            ≤ ∑ x ∈ Fs, (B ^ 2 * ε / 2 + ‖x a / D.eval T‖ ^ 2 / (2 * ε)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [norm_mul]
              have hxp : x ∈ aux_sym_8060 φ T := by simpa [hFs] using hx
              calc ‖x y‖ * ‖x a / D.eval T‖ ≤ B * ‖x a / D.eval T‖ :=
                    mul_le_mul_of_nonneg_right (hB T h_step_40075 x hxp) (norm_nonneg _)
                _ ≤ _ := aux_le_lem_873 _ _ _ hε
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
      rw [h_step_13020]
      refine (ENNReal.ofReal_le_ofReal h_step_38824).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hint : ∫⁻ T in aux_decl_558 R, ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 * volume (aux_decl_558 R) + ENNReal.ofReal (1 / (2 * ε)) * aux_sym_1195 φ a D := by
      calc _ ≤ ∫⁻ T in aux_decl_558 R, (ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T) :=
            lintegral_mono_ae aux_sym_2202
        _ = ENNReal.ofReal c1 * volume (aux_decl_558 R) +
              ENNReal.ofReal (1 / (2 * ε)) * ∫⁻ T in aux_decl_558 R, G T := by
            rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            rw [h_step_39328]
            exact add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le)
    have hfinite : ENNReal.ofReal c1 * volume (aux_decl_558 R) + ENNReal.ofReal (1 / (2 * ε)) * aux_sym_1195 φ a D
        ≠ ⊤ := by
      apply ENNReal.add_ne_top.mpr
      exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_lem_2 R).ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE⟩
    have h3 := ENNReal.toReal_mono hfinite hint
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_lem_2 R).ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h3
    have h1 : ‖Q.coeff 0‖ * V = ‖∫ T in aux_decl_558 R, Q.eval T‖ := by
      rw [measure_integral_eq_of_poly_lem, norm_mul, Complex.norm_real, Real.norm_of_nonneg h_step_37292.le]; ring
    have h2 := norm_integral_le_lintegral_norm (μ := volume.restrict (aux_decl_558 R)) (fun T => Q.eval T)
    rw [← h1] at h2
    have h4 : ‖Q.coeff 0‖ * V ≤ c1 * V + 1 / (2 * ε) * E := by
      rw [← hV, ← h_step_41183] at h3; linarith
    have h5 : ‖Q.coeff 0‖ ≤ c1 + (1 / (2 * ε) * E) / V := by
      rw [← sub_nonneg]
      have : c1 + (1 / (2 * ε) * E) / V - ‖Q.coeff 0‖ =
          (c1 * V + 1 / (2 * ε) * E - ‖Q.coeff 0‖ * V) / V := by field_simp
      rw [this]; apply div_nonneg (by linarith) h_step_37292.le
    have e : c1 + (1 / (2 * ε) * E) / V = (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
      rw [hc1]; field_simp
    linarith
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  have := aux_le_lem_3380 (norm_nonneg _) (by positivity) (by positivity) h_step_2030
  have e : 4 * (k * B ^ 2 / 2) * (E / (2 * V)) = k * B ^ 2 * E / V := by field_simp; ring
  rw [e, le_div_iff₀ h_step_37292] at this
  linarith

end AuxNs5449

namespace AuxNs5449

lemma aux_lem_568 (aux_sym_7773 : AuxNs5282.AuxNs2638) {R : Type} [CommRing R] {g : ℕ} (C : AuxStruct209 R g)
    (hC : C.AuxNs91) (j : ℕ) (hj : 2 * g ≤ j) : AuxNs2916 j (C.f j) := by
  have aux_sym_3898 : j ∉ C.aux_sym_7455 := fun h => by have := (hC.range j h).2; omega
  refine ⟨?_, fun n hn => (aux_sym_7773 g R C hC).2.2.1 j n hn (by push_cast; omega)⟩
  simpa using hC.aux_sym_8234 j aux_sym_3898 j aux_sym_3898

lemma aux_mem_lem_1185 {R : Type} [CommRing R] {g : ℕ} (C : AuxStruct209 R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

def lift {g : ℕ} (C : AuxStruct209 ℂ g) (n : ℕ) : C.ring :=
  ∑ i ∈ Finset.range (n + 1),
    algebraMap ℂ C.ring (C.c (2 * g) ((n - i : ℕ) : ℤ)) * ⟨C.f (2 * g + i), aux_mem_lem_1185 C _⟩

lemma aux_lem_27337 {g : ℕ} (C : AuxStruct209 ℂ g) (n : ℕ) : (lift C n).1 =
    ∑ i ∈ Finset.range (n + 1), C.c (2 * g) ((n - i : ℕ) : ℤ) • C.f (2 * g + i) := by
  unfold lift
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [laurent_alg_hom_eq_lem_5]

lemma laurent_coeff_eq_zero_of_complex_lem (aux_sym_7773 : AuxNs5282.AuxNs2638) {g : ℕ} (C : AuxStruct209 ℂ g) (hC : C.AuxNs91) (n : ℕ) :
    ∀ m < -((2 * g : ℕ) : ℤ),
      ((lift C n).1 - C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m = 0 := by
  intro m hm
  have h3 := (aux_sym_7773 g ℂ C hC).2.2.1
  have h_step_16576 := aux_lem_568 aux_sym_7773 C hC (2 * g) le_rfl
  have hng : ∀ j, 2 * g ≤ j → j ∉ C.aux_sym_7455 := fun j hj h => by have := (hC.range j h).2; omega
  rw [aux_lem_27337, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  have hmul : (C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m =
      (C.f (2 * g)).coeff (m + n) := by
    have := HahnSeries.coeff_mul_single_add (x := C.f (2 * g)) (r := (1 : ℂ)) (a := m + n)
      (b := -(n : ℤ))
    rw [show m + n + -(n : ℤ) = m by ring, mul_one] at this
    exact this
  rw [hmul]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases aux_sym_8976 : m < -((2 * g + n : ℕ) : ℤ)
  · rw [Finset.sum_eq_zero, h_step_16576.2 _ (by push_cast at aux_sym_8976 ⊢; omega)]
    · simp
    intro i hi
    have := Finset.mem_range.mp hi
    rw [h3 (2 * g + i) m (by push_cast at aux_sym_8976 ⊢; omega) (by push_cast at hm ⊢; omega), mul_zero]
  · push Not at aux_sym_8976
    set i0 := (-m - 2 * g).toNat with aux_sym_8999
    have h_step_46229 : m = -((2 * g + i0 : ℕ) : ℤ) := by push_cast at hm aux_sym_8976 ⊢; omega
    have h_step_32362 : i0 ≤ n := by push_cast at hm aux_sym_8976 ⊢; omega
    rw [Finset.sum_eq_single i0]
    · rw [h_step_46229, hC.aux_sym_8234 _ (hng _ (by omega)) _ (hng _ (by omega)),
        ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one,
        AuxStruct209.c]
      rw [sub_eq_zero]
      congr 1
      push_cast [Nat.cast_sub h_step_32362]
      ring
    · intro i _ aux_sym_8036
      rw [h_step_46229, hC.aux_sym_8234 _ (hng _ (by omega)) _ (hng _ (by omega)), if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end AuxNs5449

namespace AuxNs5449

lemma matrix_le_of_complex_lem {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (c : Fin g → ℂ) :
    0 ≤ (star c ⬝ᵥ H.mulVec c).re := by
  have := hH.posSemidef.dotProduct_mulVec_nonneg c
  exact (by simpa using (Complex.le_def.mp this).1)

set_option maxHeartbeats 800000 in
theorem aux_decl_21 : auxDef_11399 := by
  intro _hL hE hF h_step_32482 g C hg aux_sym_9871
  obtain ⟨r, hr, hdiff, aux_sym_1515⟩ := aux_sym_9871
  have aux_sym_6142 : 0 < 2 * g := by omega
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, aux_sym_6142⟩⟩
  have aux_sym_7773 := hE.fld_1119
  set P : Set ℂ := closedBall (0 : ℂ) (r / 2) with h_step_45036
  have h_step_55832 : ∀ p : P, (p : ℂ) ∈ ball (0 : ℂ) r :=
    fun p => closedBall_subset_ball (by linarith) p.2
  have : Nonempty P := ⟨⟨0, mem_closedBall_self (by linarith)⟩⟩
  have hcb : ∀ j (w : ℤ), (fun p : P => (C p).c j w) ∈ AuxNs5449.aux_decl_379 P := by
    intro j w
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn
      ((hdiff j w).continuousOn.mono (closedBall_subset_ball (by linarith)))
    exact ⟨M, fun p => hM p p.2⟩
  have aux_sym_10432 : ∀ p : P, (C p).AuxNs91 ∧ (C p).aux_sym_7455 = (C 0).aux_sym_7455 :=
    fun p => ⟨(aux_sym_1515 p (h_step_55832 p)).2, (aux_sym_1515 p (h_step_55832 p)).1⟩
  obtain ⟨C₀, h_step_47506, hC₀⟩ := hE.family g P (AuxNs5449.aux_decl_379 P) (C 0).aux_sym_7455 (fun p => C p) aux_sym_10432 hcb
  have hf : ∀ (p : P) j, (C p).f j = AuxNs5449.aux_decl_402 (AuxNs5449.ev p) (C₀.f j) :=
    fun p j => by rw [← hC₀ p]; rfl
  obtain ⟨χ, hχ, hq, -⟩ := hE.lattice g (2 * g) _ C₀ (C₀.f (2 * g)) h_step_47506 aux_sym_6142
    (AuxNs5449.aux_mem_lem_1185 C₀ _) (AuxNs5449.aux_lem_568 aux_sym_7773 C₀ h_step_47506 _ le_rfl)
  have aux_sym_5010 : ∀ a0 a1 : Fin (2 * g), ∃ q : Fin (2 * g) → (AuxNs5449.aux_decl_379 P)[X],
      aeval (C₀.f (2 * g)) χ * (C₀.f (2 * g + a0) * C₀.f (2 * g + a1)) =
        ∑ a, aeval (C₀.f (2 * g)) (q a) * C₀.f (2 * g + a) :=
    fun a0 a1 => hq _ (Subalgebra.mul_mem _ (AuxNs5449.aux_mem_lem_1185 C₀ _)
      (AuxNs5449.aux_mem_lem_1185 C₀ _))
  choose q aux_sym_5010 using aux_sym_5010
  obtain ⟨R, hR1, h_step_11848⟩ := AuxNs5449.complex_norm_le_of_poly_lem_2 χ hχ
  have hqb : ∀ a0 a1 a, ∃ M, ∀ (p : P) (T : ℂ), ‖T‖ ≤ R + 1 →
      ‖(q a0 a1 a).eval₂ (AuxNs5449.ev p) T‖ ≤ M :=
    fun a0 a1 a => AuxNs5449.norm_le_lem_256 _ _
  choose Mq hMq using hqb
  set aux_sym_10200 := ∑ a0, ∑ a1, ∑ a, |Mq a0 a1 a| with h_step_4686
  have h_step_41789 : 0 ≤ aux_sym_10200 := by positivity
  have hsub : ∀ a0 a1, ∑ a, |Mq a0 a1 a| ≤ aux_sym_10200 := by
    intro a0 a1
    calc ∑ a, |Mq a0 a1 a| ≤ ∑ h_step_17768, ∑ a, |Mq a0 h_step_17768 a| :=
          Finset.single_le_sum (f := fun h_step_17768 => ∑ a, |Mq a0 h_step_17768 a|)
            (fun _ _ => by positivity) (Finset.mem_univ a1)
      _ ≤ aux_sym_10200 := Finset.single_le_sum (f := fun h_step_17221 => ∑ h_step_17768, ∑ a, |Mq h_step_17221 h_step_17768 a|)
            (fun _ _ => by positivity) (Finset.mem_univ a0)
  have aux_sym_6793 : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ AuxNs5449.aux_decl_558 R →
      x ⟨(C p).f (2 * g), AuxNs5449.aux_mem_lem_1185 _ _⟩ = T → ∀ a : Fin (2 * g),
        ‖x ⟨(C p).f (2 * g + a), AuxNs5449.aux_mem_lem_1185 _ _⟩‖ ≤ aux_sym_10200 := by
    intro p x T hT h_step_14262
    set v : Fin (2 * g) → ℂ := fun a => x ⟨(C p).f (2 * g + a), AuxNs5449.aux_mem_lem_1185 _ _⟩
      with aux_sym_6589
    have hrel : ∀ a0 a1, χ.eval₂ (AuxNs5449.ev p) T * (v a0 * v a1) =
        ∑ a, (q a0 a1 a).eval₂ (AuxNs5449.ev p) T * v a := by
      intro a0 a1
      have h := congrArg (AuxNs5449.aux_decl_402 (AuxNs5449.ev p)) (aux_sym_5010 a0 a1)
      simp only [map_mul, map_sum, AuxNs5449.aeval_eq_of_laurent_ring_hom_lem_2, ← hf] at h
      have hA : aeval (⟨(C p).f (2 * g), AuxNs5449.aux_mem_lem_1185 _ _⟩ : (C p).ring)
            (χ.map (AuxNs5449.ev p)) *
          ((⟨(C p).f (2 * g + a0), AuxNs5449.aux_mem_lem_1185 _ _⟩ : (C p).ring) *
            ⟨(C p).f (2 * g + a1), AuxNs5449.aux_mem_lem_1185 _ _⟩) =
          ∑ a, aeval (⟨(C p).f (2 * g), AuxNs5449.aux_mem_lem_1185 _ _⟩ : (C p).ring)
            ((q a0 a1 a).map (AuxNs5449.ev p)) *
            ⟨(C p).f (2 * g + a), AuxNs5449.aux_mem_lem_1185 _ _⟩ := by
        apply Subtype.ext
        push_cast [aeval_subalgebra_coe]
        exact h
      have hx := congrArg x hA
      simp only [map_mul, map_sum, ← aeval_algHom_apply, h_step_14262] at hx
      simpa [coe_aeval_eq_eval, eval_map, aux_sym_6589] using hx
    obtain ⟨am, ham⟩ := Finite.exists_max (fun a => ‖v a‖)
    have aux_sym_10642 : v ⟨0, aux_sym_6142⟩ = T := by simp [aux_sym_6589, h_step_14262]
    have h_step_44532 : R < ‖T‖ ∧ ‖T‖ < R + 1 := by
      simp only [AuxNs5449.aux_decl_558, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
        not_le] at hT
      exact ⟨hT.2, hT.1⟩
    have hvm : 0 < ‖v am‖ := lt_of_lt_of_le (by rw [aux_sym_10642]; linarith) (ham ⟨0, aux_sym_6142⟩)
    intro a0
    have h1 : 1 ≤ ‖χ.eval₂ (AuxNs5449.ev p) T‖ := h_step_11848 p T h_step_44532.1.le
    have h2 : ‖χ.eval₂ (AuxNs5449.ev p) T‖ * ‖v a0‖ * ‖v am‖ ≤ aux_sym_10200 * ‖v am‖ := by
      have := congrArg norm (hrel a0 am)
      rw [norm_mul, norm_mul, ← mul_assoc] at this
      rw [this]
      calc ‖∑ a, (q a0 am a).eval₂ (AuxNs5449.ev p) T * v a‖
          ≤ ∑ a, ‖(q a0 am a).eval₂ (AuxNs5449.ev p) T‖ * ‖v a‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            simp only [norm_mul]
        _ ≤ ∑ a, |Mq a0 am a| * ‖v am‖ := Finset.sum_le_sum fun a _ =>
            mul_le_mul ((hMq a0 am a p T h_step_44532.2.le).trans (le_abs_self _)) (ham a) (norm_nonneg _)
              (abs_nonneg _)
        _ = (∑ a, |Mq a0 am a|) * ‖v am‖ := by rw [Finset.sum_mul]
        _ ≤ aux_sym_10200 * ‖v am‖ := mul_le_mul_of_nonneg_right (hsub a0 am) (norm_nonneg _)
    have h3 : ‖χ.eval₂ (AuxNs5449.ev p) T‖ * ‖v a0‖ ≤ aux_sym_10200 := le_of_mul_le_mul_right h2 hvm
    calc ‖v a0‖ ≤ ‖χ.eval₂ (AuxNs5449.ev p) T‖ * ‖v a0‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h1
      _ ≤ aux_sym_10200 := h3
  have h_step_19795 : ∀ w : ℕ, ∃ M, ∀ p : P, ‖(C p).c (2 * g) (w : ℤ)‖ ≤ M := fun w => hcb (2 * g) w
  choose aux_sym_2850 h_step_22929 using h_step_19795
  set h_step_24454 := ∑ w ∈ Finset.range (2 * g + 1), |aux_sym_2850 w| with h_step_5977
  have h_step_41534 : 0 ≤ h_step_24454 := by positivity
  obtain ⟨B, h_step_18648⟩ : ∃ B : ℝ, B = 2 * g * h_step_24454 * aux_sym_10200 + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [h_step_18648]; positivity
  have aux_sym_4295 : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ AuxNs5449.aux_decl_558 R →
      x ⟨(C p).f (2 * g), AuxNs5449.aux_mem_lem_1185 _ _⟩ = T → ∀ n < 2 * g,
        ‖x (AuxNs5449.lift (C p) n)‖ ≤ B := by
    intro p x T hT h_step_14262 n hn
    simp only [AuxNs5449.lift, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), ‖(C p).c (2 * g) ((n - i : ℕ) : ℤ) *
          x ⟨(C p).f (2 * g + i), AuxNs5449.aux_mem_lem_1185 _ _⟩‖
        ≤ ∑ i ∈ Finset.range (n + 1), h_step_24454 * aux_sym_10200 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i < 2 * g := by have := Finset.mem_range.mp hi; omega
          rw [norm_mul]
          refine mul_le_mul ?_ (aux_sym_6793 p x T hT h_step_14262 ⟨i, hi'⟩) (norm_nonneg _) h_step_41534
          calc _ ≤ |aux_sym_2850 (n - i)| := (h_step_22929 (n - i) p).trans (le_abs_self _)
            _ ≤ h_step_24454 := Finset.single_le_sum (f := fun w => |aux_sym_2850 w|) (fun _ _ => abs_nonneg _)
                (Finset.mem_range.mpr (by omega))
      _ = (n + 1) * (h_step_24454 * aux_sym_10200) := by simp
      _ ≤ B := by
          have : ((n : ℝ) + 1) ≤ 2 * g := by exact_mod_cast hn
          have : 0 ≤ h_step_24454 * aux_sym_10200 := by positivity
          rw [h_step_18648]; nlinarith
  obtain ⟨V, h_step_49860⟩ : ∃ V : ℝ, V = (volume (AuxNs5449.aux_decl_558 R)).toReal := ⟨_, rfl⟩
  have hV : 0 < V := h_step_49860 ▸ ENNReal.toReal_pos (AuxNs5449.measure_lt_lem_5 R (by linarith)).ne'
    (AuxNs5449.measure_lt_lem_2 R).ne
  have h_step_32319 : ∀ s ∈ ball (0 : ℂ) (r / 2), ∀ H, polyMatrixComplexDef_2 (C s) H → ∀ (c : Fin g → ℂ) (b : Fin g),
      ‖c b‖ ^ 2 * V ≤ ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re := by
    intro s hs H hH c b
    set p : P := ⟨s, ball_subset_closedBall hs⟩ with hp
    have hvs : (C s).AuxNs91 := (aux_sym_10432 p).1
    set Φ : (C s).ring := ⟨(C s).f (2 * g), AuxNs5449.aux_mem_lem_1185 _ _⟩ with hΦ
    set f1 : (C s).ring := ⟨(C s).f (2 * g + 1), AuxNs5449.aux_mem_lem_1185 _ _⟩ with hf1
    have h_step_26686 : AuxNs923 (C s).ring g := hE.aux_sym_4016.1 g (C s) hvs
    have h_step_33748 : AuxNs2916 (2 * g) Φ.1 := AuxNs5449.aux_lem_568 aux_sym_7773 _ hvs _ le_rfl
    have h_step_1458 : AuxNs2916 (2 * g + 1) f1.1 := AuxNs5449.aux_lem_568 aux_sym_7773 _ hvs _ (by omega)
    have aux_sym_3875 := hF g (C s) hvs
    set ω := ∑ i, c i • aux_sym_36 (C s) i with hω
    have hωc : ∀ a, ω.coeff (aux_sym_233 (C s) a - 1 : ℤ) = c a := by
      intro a
      rw [hω, HahnSeries.coeff_sum]
      simp only [HahnSeries.coeff_smul, smul_eq_mul, aux_sym_3875.1, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have aux_sym_4336 : ω ∈ aux_sym_4531 (C s).ring := by
      rw [aux_sym_3875.2.1]
      simp_rw [hωc]
      exact hω
    obtain ⟨D, h_step_16601⟩ : ∃ D, AuxNs1743 (2 * g) Φ D := by
      obtain ⟨D, ⟨-, hD⟩, -⟩ := (hE.aux_sym_7593 _ g (2 * g) Φ f1 h_step_26686 aux_sym_6142 h_step_33748 h_step_1458).1
      exact ⟨D, hD⟩
    have hdu := h_step_32482 _ g (2 * g) Φ f1 ω h_step_26686 aux_sym_6142 h_step_33748 h_step_1458
    obtain ⟨a', hrep⟩ := (hdu.1 aux_sym_4336.2).1 D h_step_16601
    have hpos : 1 ≤ aux_sym_233 (C s) b ∧ aux_sym_233 (C s) b < 2 * g := by
      have h_step_25680 : aux_sym_233 (C s) b ∈ ((C s).aux_sym_7455 : Set ℕ) := by rw [← aux_sym_3875.2.2.1.2.2]; exact ⟨b, rfl⟩
      have hmem : aux_sym_233 (C s) b ∈ (C s).aux_sym_7455 := Finset.mem_coe.mp h_step_25680
      exact hvs.range _ hmem
    obtain ⟨Q, h_step_17208, hQ⟩ := (hdu.1 aux_sym_4336.2).2 a' D (AuxNs5449.lift (C s) (aux_sym_233 (C s) b)) hrep
    have hres : ((AuxNs5449.lift (C s) (aux_sym_233 (C s) b)).1 * ω / Φ.1).coeff (-1) = c b := by
      rw [AuxNs5449.coeff_eq_of_laurent_complex_lem_2 (k := 2 * g) (aux_sym_233 (C s) b : ℤ) h_step_33748 aux_sym_4336.1
        (AuxNs5449.laurent_coeff_eq_zero_of_complex_lem aux_sym_7773 (C s) hvs _), ← hωc b]
    have aux_sym_9943 : ‖Q.coeff 0‖ = ‖c b‖ := by rw [h_step_17208, hres, norm_neg]
    have h_step_8739 := hH.2 c Φ a' D (by rw [AuxNs5449.eq_of_laurent_lem_19 h_step_33748]; omega) hrep
    have hfin : ∀ᶠ T in cofinite, (aux_sym_8060 Φ T).Finite ∧ (aux_sym_8060 Φ T).ncard ≤ 2 * g := by
      have aux_sym_2575 := hE.fld_1465 _ g (2 * g) Φ f1 h_step_26686 aux_sym_6142 h_step_33748 h_step_1458
      obtain ⟨c0, hc0, -⟩ := aux_sym_2575.2.1
      have hu := aux_sym_2575.2.2.2 0 (c0, Fin.elim0) hc0
      filter_upwards [hu.1] with T hT
      refine ⟨aux_sym_2575.2.2.1 T, ?_⟩
      obtain ⟨-, aux_sym_8921, hbij⟩ := hu.2 T
      rw [(hbij hT).ncard_eq]
      exact (Polynomial.ncard_rootSet_le _ _).trans aux_sym_8921.le
    have hB' : ∀ T ∈ AuxNs5449.aux_decl_558 R, ∀ x ∈ aux_sym_8060 Φ T,
        ‖x (AuxNs5449.lift (C s) (aux_sym_233 (C s) b))‖ ≤ B :=
      fun T hT x hx => aux_sym_4295 p x T hT hx _ hpos.2
    have h_step_31211 : aux_sym_1195 Φ a' D ≠ ⊤ := by rw [h_step_8739]; exact ENNReal.ofReal_ne_top
    have aux_sym_6827 := AuxNs5449.measure_norm_le_of_poly_lem Φ a' _ D Q (2 * g) B R (by linarith) hrep.1 hB0 aux_sym_6142
      hQ hfin hB' h_step_31211
    rw [h_step_8739, aux_sym_9943, ENNReal.toReal_ofReal (AuxNs5449.matrix_le_of_complex_lem H hH.1 c), ← h_step_49860] at aux_sym_6827
    exact aux_sym_6827
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = g * (((2 * g : ℕ) : ℝ) * B ^ 2) / V := ⟨_, rfl⟩
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨K⁻¹ ^ g, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) (by linarith : 0 < r / 2)] with s hs H hH
  apply AuxNs5449.det_of_matrix_lem_9 H hH.1 K hK0
  intro c
  calc ∑ b, ‖c b‖ ^ 2
      ≤ ∑ _b : Fin g, ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re / V := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [le_div_iff₀ hV]; exact h_step_32319 s hs H hH c b
    _ = K * (star c ⬝ᵥ H.mulVec c).re := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
        ring

end AuxNs5449

theorem AuxNs5449 : auxDef_11399 := by
  exact AuxNs5449.aux_decl_21

end aux_sym_5167.aux_sym_7962.aux_sym_3661
