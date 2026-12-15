module
public import Proofs.WittSubspace.TensorLiouvilleTellNsPolyFinrankTendsto
public import Mathlib

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs
open NumberField Module Matrix

namespace MatrixLinearNs1388

variable {F : Type} [Field F] [NumberField F]

theorem sum_le_lem_18 (w : FinitePlace F) {ι : Type} (s : Finset ι) (x : ι → F) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i ∈ s, w (x i) ≤ R) : w (∑ i ∈ s, x i) ≤ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hR
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (FinitePlace.add_le w _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem inf_place_log_eq_zero_of_fin_place_lem (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have core_arithmetic_eq_lem_15176 : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have mvpoly_poly_tot_deg_le_lem_206 := NumberField.prod_abs_eq_one hψ
  rw [hfin] at mvpoly_poly_tot_deg_le_lem_206
  have h := congrArg Real.log mvpoly_poly_tot_deg_le_lem_206
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (core_arithmetic_eq_lem_15176 v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (core_arithmetic_eq_lem_15176 v) _).ne'

omit [NumberField F] in
theorem det_exp_le_of_inf_place_matrix_lem {Φ : Type} [Fintype Φ] (n N M : ℕ) (hΦ : Fintype.card Φ ≤ M) (v : InfinitePlace F)
    (ℓ : Matrix (Fin n) (Fin n) F) (m : Φ → Fin n → ℚ) (Λ : ℝ) (hm : ∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ)
    (h : ∀ k, Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs.IsSumExistsPred144 (fun a => ℓ a k) (fun φ a => (m φ a : F)) fun _ γ => v γ ≤ N) :
    v ℓ.det ≤ (n.factorial : ℝ) * (((M + 1) * N : ℕ) * Real.exp Λ) ^ n := by
  have hentry : ∀ a k, v.1 (ℓ a k) ≤ ((M + 1) * N : ℕ) * Real.exp Λ := by
    intro a k
    obtain ⟨γ, hγ, hQ⟩ := h k
    have h1 : v.1 (ℓ a k) ≤ ∑ φ, v.1 (γ φ * (m φ a : F)) := by
      rw [show ℓ a k = ∑ φ, γ φ * (m φ a : F) from hγ a]
      exact v.1.sum_le _ _
    have h2 : ∀ φ, v.1 (γ φ * (m φ a : F)) ≤ N * Real.exp Λ := by
      intro φ
      rw [map_mul]
      have hr : v.1 ((m φ a : ℚ) : F) = |(m φ a : ℝ)| := by
        have := InfinitePlace.map_ratCast v (m φ a)
        rw [← Rat.norm_cast_real, Real.norm_eq_abs] at this
        exact this
      rw [hr]
      exact mul_le_mul (hQ φ) (hm φ a) (abs_nonneg _) (Nat.cast_nonneg _)
    have h3 : ∑ φ, v.1 (γ φ * (m φ a : F)) ≤ Fintype.card Φ * (N * Real.exp Λ) := by
      calc ∑ φ, v.1 (γ φ * (m φ a : F)) ≤ ∑ _φ : Φ, N * Real.exp Λ := Finset.sum_le_sum fun φ _ => h2 φ
        _ = Fintype.card Φ * (N * Real.exp Λ) := by simp
    have h4 : (Fintype.card Φ : ℝ) ≤ M + 1 := by
      have : (Fintype.card Φ : ℝ) ≤ M := by exact_mod_cast hΦ
      linarith
    have h5 : (0 : ℝ) ≤ N * Real.exp Λ := by positivity
    calc v.1 (ℓ a k) ≤ Fintype.card Φ * (N * Real.exp Λ) := h1.trans h3
      _ ≤ (M + 1) * (N * Real.exp Λ) := mul_le_mul_of_nonneg_right h4 h5
      _ = ((M + 1) * N : ℕ) * Real.exp Λ := by push_cast; ring
  calc v ℓ.det ≤ (Fintype.card (Fin n)).factorial • (((M + 1) * N : ℕ) * Real.exp Λ) ^ Fintype.card (Fin n) :=
        Matrix.det_le (abv := v.1) hentry
    _ = (n.factorial : ℝ) * (((M + 1) * N : ℕ) * Real.exp Λ) ^ n := by rw [Fintype.card_fin, nsmul_eq_mul]

theorem det_log_le_of_matrix_lem_2 (rankOne : CombinatoricsGraphNs708) (w : FinitePlace F) (n N : ℕ) (hN : 0 < N)
    (ℓ A : Matrix (Fin n) (Fin n) F) (ρ g : Fin n → F) (R : ℝ) (hR : 1 ≤ R) (hA : ∀ a k, w (A a k) ≤ 1)
    (h_step_hyp_36242 : ∀ a k, w (ρ a * g k) ≤ R) (h_eq_hyp_322 : (N : F) • ℓ = A + vecMulVec ρ g) (diff_det_eq_of_matrix_lem_6 : ℓ.det ≠ 0) :
    Real.log (w ℓ.det) ≤ Real.log R - n * Real.log (w (N : F)) := by
  have h := rankOne F w.1 n A ρ g R (fun x y => FinitePlace.add_le w x y) hR hA h_step_hyp_36242
  rw [← h_eq_hyp_322, Matrix.det_smul, Fintype.card_fin, map_mul, map_pow] at h
  change w (N : F) ^ n * w ℓ.det ≤ R at h
  have val_fld_4070 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have h_le_hyp_9900 : 0 < w (N : F) := FinitePlace.pos_iff.mpr val_fld_4070
  have h_deriv_hyp_20 : 0 < w ℓ.det := FinitePlace.pos_iff.mpr diff_det_eq_of_matrix_lem_6
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) h_deriv_hyp_20.ne', Real.log_pow] at h2
  linarith

theorem witt_subspace_prop_of_fin_place_padic_norm_lem {Φ : Type} [Fintype Φ] (rankOne : CombinatoricsGraphNs708) (n N : ℕ) (hN : 0 < N) (w : FinitePlace F)
    (q : Nat.Primes) (e : ℕ) (he : 0 < e) (zmodDef_48 : ∀ x : ℚ, w (x : F) = ((padicNorm q x : ℚ) : ℝ) ^ e)
    (hnorm : Ideal.absNorm w.maximalIdeal.asIdeal ≤ (q : ℕ) ^ e)
    (hlt : ∀ x : F, w x < 1 → w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)
    (E : Finset Nat.Primes) (h_step_hyp_62672 : (q : ℕ) ∣ N → q ∈ E) (f : Φ → ℚ) (hf : ∀ φ, f φ ≠ 0)
    (m : Φ → Fin n → ℚ) (ρ : Fin n → ℚ) (h_step_hyp_31890 : q ∈ E → ρ = 0) (hρ : ∀ a, padicNorm q (ρ a) ≤ (q : ℕ))
    (hm : ∀ φ a, padicNorm q (m φ a - padicValRat q (f φ) * ρ a) ≤ 1)
    (ℓ : Matrix (Fin n) (Fin n) F) (u : Fin n → F) (diff_det_eq_of_matrix_lem_6 : ℓ.det ≠ 0)
    (h : ∀ k, IsSumExistsPred144 (fun a => ℓ a k) (fun φ a => (m φ a : F)) fun φ γ =>
      w (N * γ) ≤ 1 ∧ (w (N : F) = 1 → w (u k) = 1 → w (f φ : F) = 1 ∨ w γ < 1))
    (convexMeasureDef_234 : ℝ) (h_le_hyp_6782 : 0 ≤ convexMeasureDef_234)
    (h_step_hyp_59480 : (∃ i, w (u i) ≠ 1) → convexMeasureDef_234 = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    (q ∈ E → Real.log (w ℓ.det) - convexMeasureDef_234 ≤ -(n * Real.log (w (N : F)))) ∧
    (q ∉ E → Real.log (w ℓ.det) - convexMeasureDef_234 ≤ -(n * Real.log (w (N : F))) +
      (e * Real.log (q : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))) := by
  have := Fact.mk q.2
  have h_ideal_norm_ideal_le_hyp : (1 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    have h0 : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact w.maximalIdeal.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have h_ideal_norm_ideal_le_hyp_18 : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ ((q : ℕ) : ℝ) ^ e := by exact_mod_cast hnorm
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have hnn : ∀ x : ℚ, (0 : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ) := fun x => by exact_mod_cast padicNorm.nonneg x
  have hint : ∀ z : ℤ, w ((z : ℚ) : F) ≤ 1 := fun z => by
    rw [zmodDef_48]
    exact pow_le_one₀ (hnn _) (by exact_mod_cast padicNorm.of_int z)
  have hm' : ∀ φ a, w ((m φ a - padicValRat q (f φ) * ρ a : ℚ) : F) ≤ 1 := fun φ a => by
    rw [zmodDef_48]
    exact pow_le_one₀ (hnn _) (by exact_mod_cast hm φ a)
  have h_weighted_homog_hyp : ∀ a, w ((ρ a : ℚ) : F) ≤ ((q : ℕ) : ℝ) ^ e := fun a => by
    rw [zmodDef_48]
    exact pow_le_pow_left₀ (hnn _) (by exact_mod_cast hρ a) e
  have hunit : ∀ φ, w ((f φ : ℚ) : F) = 1 → padicValRat q (f φ) = 0 := by
    intro φ h1
    rw [zmodDef_48] at h1
    have h2 : ((padicNorm q (f φ) : ℚ) : ℝ) = 1 := (pow_eq_one_iff_of_nonneg (hnn _) he.ne').mp h1
    have h3 : padicNorm q (f φ) = 1 := by exact_mod_cast h2
    rw [padicNorm.eq_zpow_of_nonzero (hf φ)] at h3
    have h4 := (zpow_eq_one_iff_right₀ (by positivity) (by exact_mod_cast q.2.one_lt.ne')).mp h3
    omega
  simp only [IsSumExistsPred144] at h
  choose γ hγ hQ using h
  have h_eq_hyp_322 : (N : F) • ℓ = Matrix.of (fun a k => ∑ φ, (N : F) * γ k φ *
      ((m φ a - padicValRat q (f φ) * ρ a : ℚ) : F)) + vecMulVec (fun a => ((ρ a : ℚ) : F))
      (fun k => ∑ φ, (N : F) * γ k φ * ((padicValRat q (f φ) : ℚ) : F)) := by
    ext a k
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, vecMulVec_apply, smul_eq_mul, hγ k a,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ => ?_
    push_cast
    ring
  have hA : ∀ a k, w (Matrix.of (fun a k => ∑ φ, (N : F) * γ k φ *
      ((m φ a - padicValRat q (f φ) * ρ a : ℚ) : F)) a k) ≤ 1 := by
    intro a k
    rw [Matrix.of_apply]
    refine sum_le_lem_18 w _ _ zero_le_one fun φ _ => ?_
    rw [map_mul]
    calc _ ≤ 1 * 1 := mul_le_mul (hQ k φ).1 (hm' φ a) (apply_nonneg w _) zero_le_one
      _ = 1 := one_mul 1
  have h_log_le_hyp_352 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_nonneg h_ideal_norm_ideal_le_hyp
  constructor
  · intro h_ne_zero_hyp_1862
    have h_lt_hyp_894 := h_step_hyp_31890 h_ne_zero_hyp_1862
    have h1 := det_log_le_of_matrix_lem_2 rankOne w n N hN ℓ _ _ _ 1 le_rfl hA (fun a k => by simp [h_lt_hyp_894]) h_eq_hyp_322 diff_det_eq_of_matrix_lem_6
    rw [Real.log_one] at h1
    linarith
  · intro h_ne_zero_hyp_1862
    by_cases hu : ∃ i, w (u i) ≠ 1
    · rw [h_step_hyp_59480 hu]
      have hg : ∀ k, w (∑ φ, (N : F) * γ k φ * ((padicValRat q (f φ) : ℚ) : F)) ≤ 1 := fun k =>
        sum_le_lem_18 w _ _ zero_le_one fun φ _ => by
          rw [map_mul]
          calc _ ≤ 1 * 1 := mul_le_mul (hQ k φ).1 (hint _) (apply_nonneg w _) zero_le_one
            _ = 1 := one_mul 1
      have h1 := det_log_le_of_matrix_lem_2 rankOne w n N hN ℓ _ _ _ (((q : ℕ) : ℝ) ^ e) (one_le_pow₀ polynomial_rings_eq_lem_774) hA
        (fun a k => by
          rw [map_mul]
          calc _ ≤ ((q : ℕ) : ℝ) ^ e * 1 := mul_le_mul (h_weighted_homog_hyp a) (hg k) (apply_nonneg w _) (by positivity)
            _ = _ := mul_one _) h_eq_hyp_322 diff_det_eq_of_matrix_lem_6
      rw [Real.log_pow] at h1
      linarith
    · push Not at hu
      have h_dvd_hyp_110 : ¬ (q : ℕ) ∣ N := fun hd => h_ne_zero_hyp_1862 (h_step_hyp_62672 hd)
      have h_le_hyp_9900 : w (N : F) = 1 := by
        have h1 := zmodDef_48 (N : ℚ)
        rw [Rat.cast_natCast] at h1
        rw [h1, (padicNorm.nat_eq_one_iff N).mpr h_dvd_hyp_110]
        simp
      have hg : ∀ k, w (∑ φ, (N : F) * γ k φ * ((padicValRat q (f φ) : ℚ) : F)) ≤
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := fun k =>
        sum_le_lem_18 w _ _ (by positivity) fun φ _ => by
          rcases (hQ k φ).2 h_le_hyp_9900 (hu k) with h1 | h1
          · rw [hunit φ h1]
            simp
          · rw [map_mul, map_mul, h_le_hyp_9900, one_mul]
            calc _ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ * 1 :=
                  mul_le_mul (hlt _ h1) (hint _) (apply_nonneg w _) (by positivity)
              _ = _ := mul_one _
      have hR : 1 ≤ ((q : ℕ) : ℝ) ^ e / (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      have h1 := det_log_le_of_matrix_lem_2 rankOne w n N hN ℓ _ _ _ _ hR hA
        (fun a k => by
          rw [map_mul, div_eq_mul_inv]
          exact mul_le_mul (h_weighted_homog_hyp a) (hg k) (apply_nonneg w _) (by positivity)) h_eq_hyp_322 diff_det_eq_of_matrix_lem_6
      rw [Real.log_div (by positivity) (by linarith), Real.log_pow] at h1
      linarith

end MatrixLinearNs1388

open MatrixLinearNs1388 Classical in
theorem witt_subspace_eq_lem_1792 : MatrixLinearNs1388 := by
  intro card_le_lem_860 rankOne n N M hN
  refine ⟨Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Real.log N, ?_⟩
  intro F B Φ _ _ _ _ j u ℓ c f m E Λ hΦ hc h_ne_zero_hyp_330 hf h_le_hyp_8370 h_step_hyp_59630 matrix_linear_eq_lem_5150 a b
  obtain ⟨h_step_hyp_35734, primeSpectrumIdealPrimeSpectrumDef_10, hw, hD⟩ := card_le_lem_860 F
  obtain ⟨h_mem_hyp_494, h_norm_mem_hyp_2⟩ := h_step_hyp_59630
  simp only [ArtinGaloisNs134] at matrix_linear_eq_lem_5150
  have diff_det_eq_of_matrix_lem_6 : ∀ β, (ℓ β).det = c * j β := fun β => ((h_ne_zero_hyp_330 β).2.2).symm
  have h_matrix_det_eq_zero_hyp : ∀ β, (ℓ β).det ≠ 0 := fun β => by
    rw [diff_det_eq_of_matrix_lem_6]
    exact mul_ne_zero hc (h_ne_zero_hyp_330 β).1
  have val_fld_4070 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hfin : (Function.mulSupport (fun w : FinitePlace F => w c) ∪
      Function.mulSupport (fun w : FinitePlace F => w (N : F)) ∪
      ⋃ β, (Function.mulSupport (fun w : FinitePlace F => w (j β)) ∪
        ⋃ k, Function.mulSupport (fun w : FinitePlace F => w (u β k)))).Finite :=
    ((FinitePlace.hasFiniteMulSupport hc).union (FinitePlace.hasFiniteMulSupport val_fld_4070)).union
      (Set.finite_iUnion fun β => (FinitePlace.hasFiniteMulSupport (h_ne_zero_hyp_330 β).1).union
        (Set.finite_iUnion fun k => FinitePlace.hasFiniteMulSupport ((h_ne_zero_hyp_330 β).2.1 k)))
  have hout : ∀ w, w ∉ hfin.toFinset → w c = 1 ∧ w (N : F) = 1 ∧ ∀ β, w (j β) = 1 ∧ ∀ k, w (u β k) = 1 := by
    intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or,
      not_exists, not_not] at hw
    exact ⟨hw.1.1, hw.1.2, fun β => ⟨(hw.2 β).1, (hw.2 β).2⟩⟩
  unfold Arithmetic2.V.infPlaceFinPlaceDef_4
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?sub]
  case sub =>
    intro w hw
    by_contra h_step_hyp_60128
    obtain ⟨_, _, hj⟩ := hout w h_step_hyp_60128
    apply hw
    simp [(hj (b w)).1, (hj (b w)).2]
  have hinf : ∀ v : InfinitePlace F, Real.log (v (ℓ (a v)).det) ≤
      Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ := by
    intro v
    have h1 := det_exp_le_of_inf_place_matrix_lem n N M hΦ v (ℓ (a v)) m Λ h_mem_hyp_494 fun k => (matrix_linear_eq_lem_5150 (a v) k).1 v
    have hpos : 0 < v (ℓ (a v)).det := InfinitePlace.pos_iff.mpr (h_matrix_det_eq_zero_hyp _)
    have hMN : (0 : ℝ) < ((M + 1) * N : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos M) hN
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul hfac.ne' (by positivity), Real.log_pow, Real.log_mul hMN.ne' (Real.exp_pos Λ).ne',
      Real.log_exp] at h2
    linarith
  refine le_trans (add_le_add (Finset.sum_le_sum (g := fun v : InfinitePlace F => (v.mult : ℝ) *
      (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c))) fun v _ => ?_)
    (Finset.sum_le_sum (g := fun w : FinitePlace F => -Real.log (w c) - n * Real.log (w (N : F)) +
      (if h_step_hyp_35734 w ∉ E then primeSpectrumIdealPrimeSpectrumDef_10 w * Real.log (h_step_hyp_35734 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))
      fun w _ => ?_)) ?_
  · have core_arithmetic_eq_lem_15176 : Real.log (v (j (a v))) = Real.log (v (ℓ (a v)).det) - Real.log (v c) := by
      rw [diff_det_eq_of_matrix_lem_6, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hc).ne'
        (InfinitePlace.pos_iff.mpr (h_ne_zero_hyp_330 _).1).ne']
      ring
    rw [core_arithmetic_eq_lem_15176]
    exact mul_le_mul_of_nonneg_left (by linarith [hinf v]) (Nat.cast_nonneg _)
  · obtain ⟨h_lt_hyp_36, zmodDef_48, hnorm, hlt⟩ := hw w
    obtain ⟨ρ, h_step_hyp_31890, hρ, hm⟩ := h_norm_mem_hyp_2 (h_step_hyp_35734 w)
    have hj : Real.log (w (j (b w))) = Real.log (w (ℓ (b w)).det) - Real.log (w c) := by
      rw [diff_det_eq_of_matrix_lem_6, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr hc).ne'
        (FinitePlace.pos_iff.mpr (h_ne_zero_hyp_330 _).1).ne']
      ring
    have h_deg_tot_deg_le_hyp : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
    rw [hj]
    split_ifs with hu h_ne_zero_hyp_1862 h_ne_zero_hyp_1862
    · have key := witt_subspace_prop_of_fin_place_padic_norm_lem rankOne n N hN w (h_step_hyp_35734 w) (primeSpectrumIdealPrimeSpectrumDef_10 w) h_lt_hyp_36 zmodDef_48 hnorm hlt E (h_le_hyp_8370 _) f hf m ρ h_step_hyp_31890 hρ hm
        (ℓ (b w)) (u (b w)) (h_matrix_det_eq_zero_hyp _) (fun k => (matrix_linear_eq_lem_5150 (b w) k).2 w) _ h_deg_tot_deg_le_hyp fun _ => rfl
      linarith [key.1 h_ne_zero_hyp_1862]
    · have key := witt_subspace_prop_of_fin_place_padic_norm_lem rankOne n N hN w (h_step_hyp_35734 w) (primeSpectrumIdealPrimeSpectrumDef_10 w) h_lt_hyp_36 zmodDef_48 hnorm hlt E (h_le_hyp_8370 _) f hf m ρ h_step_hyp_31890 hρ hm
        (ℓ (b w)) (u (b w)) (h_matrix_det_eq_zero_hyp _) (fun k => (matrix_linear_eq_lem_5150 (b w) k).2 w) _ h_deg_tot_deg_le_hyp fun _ => rfl
      linarith [key.2 h_ne_zero_hyp_1862]
    · have key := witt_subspace_prop_of_fin_place_padic_norm_lem rankOne n N hN w (h_step_hyp_35734 w) (primeSpectrumIdealPrimeSpectrumDef_10 w) h_lt_hyp_36 zmodDef_48 hnorm hlt E (h_le_hyp_8370 _) f hf m ρ h_step_hyp_31890 hρ hm
        (ℓ (b w)) (u (b w)) (h_matrix_det_eq_zero_hyp _) (fun k => (matrix_linear_eq_lem_5150 (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.1 h_ne_zero_hyp_1862]
    · have key := witt_subspace_prop_of_fin_place_padic_norm_lem rankOne n N hN w (h_step_hyp_35734 w) (primeSpectrumIdealPrimeSpectrumDef_10 w) h_lt_hyp_36 zmodDef_48 hnorm hlt E (h_le_hyp_8370 _) f hf m ρ h_step_hyp_31890 hρ hm
        (ℓ (b w)) (u (b w)) (h_matrix_det_eq_zero_hyp _) (fun k => (matrix_linear_eq_lem_5150 (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.2 h_ne_zero_hyp_1862]
  · set S := hfin.toFinset
    have hpc := inf_place_log_eq_zero_of_fin_place_lem c hc S fun w hw => (hout w hw).1
    have h_dvd_hyp_62 := inf_place_log_eq_zero_of_fin_place_lem (N : F) val_fld_4070 S fun w hw => (hout w hw).2.1
    have h_step_hyp_6248 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    simp only [InfinitePlace.map_natCast] at h_dvd_hyp_62
    rw [← Finset.sum_mul, h_step_hyp_6248] at h_dvd_hyp_62
    have hD' := hD (S.filter fun w => h_step_hyp_35734 w ∉ E)
    rw [Finset.sum_filter] at hD'
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c)) =
        finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248]
    have h2 : ∑ w ∈ S, (-Real.log (w c) - n * Real.log (w (N : F)) +
        (if h_step_hyp_35734 w ∉ E then primeSpectrumIdealPrimeSpectrumDef_10 w * Real.log (h_step_hyp_35734 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) =
        -∑ w ∈ S, Real.log (w c) - n * ∑ w ∈ S, Real.log (w (N : F)) +
          ∑ w ∈ S, (if h_step_hyp_35734 w ∉ E then primeSpectrumIdealPrimeSpectrumDef_10 w * Real.log (h_step_hyp_35734 w : ℕ) -
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
    have h3 : (n : ℝ) * ∑ w ∈ S, Real.log (w (N : F)) = -(n * (finrank ℚ F * Real.log N)) := by
      rw [show ∑ w ∈ S, Real.log (w (N : F)) = -(finrank ℚ F * Real.log N) by linarith]
      ring
    rw [h1, h2, h3]
    have h4 : (finrank ℚ F : ℝ) * (n * Λ + (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) +
        n * Real.log N)) = finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) +
          n * (finrank ℚ F * Real.log N) := by ring
    rw [h4]
    linarith

end Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs
