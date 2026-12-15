module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
public import Proofs.WittSubspace.AbelianHeightsLogHeightFinrank

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

namespace WittSubspaceNs254

open MvPolynomial NumberField Height Module

def value_2 (P B Z PolynomialRingsNs2010 W₁ k l δ d Δ c : ℝ) : ℝ :=
  let CoreArithmeticNs2664 := PolynomialRingsNs2010 + B * W₁
  let CoreArithmeticNs1612 := l + CoreArithmeticNs2664 * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + CoreArithmeticNs1612) + Δ + 1) + B + 1
  (P + 1) + (CoreArithmeticNs2664 + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (CoreArithmeticNs2664 + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + CoreArithmeticNs1612) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

def wittSubspaceDef_1034 (P B Z PolynomialRingsNs2010 W₁ k l δ d Δ c : ℕ) : ℕ :=
  let CoreArithmeticNs2664 := PolynomialRingsNs2010 + B * W₁
  let CoreArithmeticNs1612 := l + CoreArithmeticNs2664 * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + CoreArithmeticNs1612) + Δ + 1) + B + 1
  (P + 1) + (CoreArithmeticNs2664 + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (CoreArithmeticNs2664 + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + CoreArithmeticNs1612) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

lemma witt_subspace_eq_lem_3018 (P B Z PolynomialRingsNs2010 W₁ k l δ d Δ c : ℕ) :
    ((wittSubspaceDef_1034 P B Z PolynomialRingsNs2010 W₁ k l δ d Δ c : ℕ) : ℝ) = value_2 P B Z PolynomialRingsNs2010 W₁ k l δ d Δ c := by
  simp only [wittSubspaceDef_1034, value_2]
  push_cast
  ring

lemma witt_subspace_prop_lem_148 {P B Z PolynomialRingsNs2010 W₁ k l δ d Δ c P' B' Z' h_step_hyp_5258 W₁' k' l' δ' d' Δ' c' : ℝ}
    (hP0 : 0 ≤ P) (hB0 : 0 ≤ B) (h_diff_hyp : 0 ≤ Z) (h_le_hyp_4022 : 0 ≤ PolynomialRingsNs2010) (h_prod_ne_zero_hyp_6 : 0 ≤ W₁) (core_arithmetic_exists_lem_758 : 0 ≤ k)
    (h_ne_zero_hyp_608 : 0 ≤ l) (prop_fld_1244 : 0 ≤ δ) (core_arithmetic_exists_lem_828 : 0 ≤ d) (h_le_hyp_10234 : 0 ≤ Δ) (hc0 : 0 ≤ c)
    (hP : P ≤ P') (hB : B ≤ B') (IsConvexMeasureExistsPred82 : Z ≤ Z') (hL : PolynomialRingsNs2010 ≤ h_step_hyp_5258) (hW : W₁ ≤ W₁') (hk : k ≤ k')
    (hl : l ≤ l') (hδ : δ ≤ δ') (hd : d ≤ d') (hΔ : Δ ≤ Δ') (hc : c ≤ c') :
    value_2 P B Z PolynomialRingsNs2010 W₁ k l δ d Δ c ≤ value_2 P' B' Z' h_step_hyp_5258 W₁' k' l' δ' d' Δ' c' := by
  have h_le_hyp_6594 : 0 ≤ P' := hP0.trans hP
  have h_deg_ne_hyp : 0 ≤ B' := hB0.trans hB
  have h_le_hyp_4826 : 0 ≤ Z' := h_diff_hyp.trans IsConvexMeasureExistsPred82
  have h_le_hyp_7344 : 0 ≤ h_step_hyp_5258 := h_le_hyp_4022.trans hL
  have h_le_hyp_708 : 0 ≤ W₁' := h_prod_ne_zero_hyp_6.trans hW
  have h_le_hyp_568 : 0 ≤ k' := core_arithmetic_exists_lem_758.trans hk
  have h_le_hyp_14200 : 0 ≤ l' := h_ne_zero_hyp_608.trans hl
  have h_le_hyp_8880 : 0 ≤ δ' := prop_fld_1244.trans hδ
  have h_le_hyp_5720 : 0 ≤ d' := core_arithmetic_exists_lem_828.trans hd
  have h_le_hyp_4066 : 0 ≤ Δ' := h_le_hyp_10234.trans hΔ
  have h_le_hyp_10988 : 0 ≤ c' := hc0.trans hc
  simp only [value_2]
  gcongr

lemma card_supp_le_of_mvpoly_poly_lem_30 {σ : Type} [Fintype σ] (p : MvPolynomial σ ℤ) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have hmaps : Set.MapsTo (fun (e : σ →₀ ℕ) (i : σ) => e i) (p.support : Set (σ →₀ ℕ))
      (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1) : Set (σ → ℕ)) := by
    intro e he
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_add_one_iff]
    intro i
    exact (monomial_le_degreeOf i he).trans (degreeOf_le_totalDegree p i)
  calc p.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps fun e _ e' _ h => DFunLike.coe_injective h
    _ = _ := by simp

lemma supp_coeff_abs_le_lem_6 (𝒞 : Cone) {N : ℕ} (hs : 𝒞.AbelianHeightsNs38 N) :
    ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
  obtain ⟨_, _, _, _, _, _, h_le_hyp_7372, h_le_hyp_1516, h_nat_deg_lt_hyp_10, _, _, _, h_le_hyp_8788, _⟩ := hs
  have hf : ∀ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
    intro f
    have hcard : (𝒞.W f).support.card ≤ (N + 1) ^ (2 * N) := by
      have h2 : (𝒞.W f).totalDegree + 1 ≤ N + 1 := by have := (h_le_hyp_8788 f).1; omega
      have h3 : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
      exact (card_supp_le_of_mvpoly_poly_lem_30 (𝒞.W f)).trans
        ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h3))
    calc ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤ ∑ _e ∈ (𝒞.W f).support, (N : ℝ) :=
          Finset.sum_le_sum fun e _ => by
            rw [← Int.cast_abs]
            exact_mod_cast (h_le_hyp_8788 f).2 e
      _ = (𝒞.W f).support.card * N := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
          push_cast
          gcongr
          exact_mod_cast hcard
  calc _ ≤ ∑ _f : 𝒞.Φ, (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := Finset.sum_le_sum fun f _ => hf f
    _ = Fintype.card 𝒞.Φ * (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        push_cast
        gcongr

def logCardSuppDef (𝒞 : Cone) (P B Z PolynomialRingsNs2010 MatrixLinearNs1104 d K : ℕ) : ℝ :=
  value_2 P B Z PolynomialRingsNs2010 (1 + ∑ j, (𝒞.wt j : ℝ)) 𝒞.k₁
    (Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1))
    (∑ f, (𝒞.W f).totalDegree : ℕ) d (d * (K + MatrixLinearNs1104)) (Fintype.card 𝒞.Φ)

def bound (FP IsFinrankExistsPred178 IsMvpolyPolyIdealEqZeroPred12 coreArithmeticDef_1042 MatrixLinearNs1232 : ℕ → ℕ) (N : ℕ) : ℕ :=
  wittSubspaceDef_1034 (FP N) (IsFinrankExistsPred178 N) (IsMvpolyPolyIdealEqZeroPred12 N) (coreArithmeticDef_1042 N) (1 + N * N) N (N * ((N + 1) ^ (2 * N) * N)) (N * N) N
    (N * (N + MatrixLinearNs1232 N)) N

lemma witt_subspace_le_lem_606 {FP IsFinrankExistsPred178 IsMvpolyPolyIdealEqZeroPred12 coreArithmeticDef_1042 MatrixLinearNs1232 : ℕ → ℕ} {𝒞 : Cone} {N d K : ℕ}
    (hs : 𝒞.AbelianHeightsNs38 N) (hd : d ≤ N) (hK : K ≤ N) :
    logCardSuppDef 𝒞 (FP N) (IsFinrankExistsPred178 N) (IsMvpolyPolyIdealEqZeroPred12 N) (coreArithmeticDef_1042 N) (MatrixLinearNs1232 N) d K ≤ bound FP IsFinrankExistsPred178 IsMvpolyPolyIdealEqZeroPred12 coreArithmeticDef_1042 MatrixLinearNs1232 N := by
  have h_step_hyp_13802 := supp_coeff_abs_le_lem_6 𝒞 hs
  obtain ⟨_, _, _, _, _, _, _, h_le_hyp_1516, h_nat_deg_lt_hyp_10, _, h_step_hyp_13564, h_le_hyp_13218, h_le_hyp_8788, _⟩ := hs
  have h_sum_le_hyp_104 : 0 ≤ ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hwt : 1 + ∑ j, 𝒞.wt j ≤ 1 + N * N := by
    have : ∑ j, 𝒞.wt j ≤ ∑ _j : 𝒞.η, N := Finset.sum_le_sum fun j _ => h_step_hyp_13564 j
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    have := Nat.mul_le_mul_right N h_le_hyp_1516
    omega
  have IsPolyCoeffNatDegLePred6 : ∑ f, (𝒞.W f).totalDegree ≤ N * N := by
    have : ∑ f, (𝒞.W f).totalDegree ≤ ∑ _f : 𝒞.Φ, N := Finset.sum_le_sum fun f _ => (h_le_hyp_8788 f).1
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right N h_nat_deg_lt_hyp_10)
  have diff_on_diff_exists_lem_8 : Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1) ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < _ + 1)
    linarith
  rw [bound, witt_subspace_eq_lem_3018, logCardSuppDef]
  refine witt_subspace_prop_lem_148 (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (Real.log_nonneg (by linarith)) (by positivity) (by positivity)
    (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl ?_ (by exact_mod_cast h_le_hyp_13218) diff_on_diff_exists_lem_8
    (by exact_mod_cast IsPolyCoeffNatDegLePred6) (by exact_mod_cast hd) ?_ (by exact_mod_cast h_nat_deg_lt_hyp_10)
  · exact_mod_cast hwt
  · exact_mod_cast Nat.mul_le_mul hd (Nat.add_le_add_right hK _)

lemma computable_prop_lem_98 {FP IsFinrankExistsPred178 IsMvpolyPolyIdealEqZeroPred12 coreArithmeticDef_1042 MatrixLinearNs1232 : ℕ → ℕ} (hP : Computable FP)
    (hB : Computable IsFinrankExistsPred178) (IsConvexMeasureExistsPred82 : Computable IsMvpolyPolyIdealEqZeroPred12) (hL : Computable coreArithmeticDef_1042) (hD : Computable MatrixLinearNs1232) :
    Computable (bound FP IsFinrankExistsPred178 IsMvpolyPolyIdealEqZeroPred12 coreArithmeticDef_1042 MatrixLinearNs1232) := by
  have matrix_linear_le_lem_250 : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n + g n :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n * g n :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have deriv_coeff_nat_deg_le_lem_6 : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n ^ g n :=
    fun hf hg => (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have hconst : ∀ c : ℕ, Computable fun _ : ℕ => c := fun c => Computable.const c
  change Computable fun N => bound FP IsFinrankExistsPred178 IsMvpolyPolyIdealEqZeroPred12 coreArithmeticDef_1042 MatrixLinearNs1232 N
  simp only [bound, wittSubspaceDef_1034]
  repeat' first
    | apply matrix_linear_le_lem_250 | apply hmul | apply deriv_coeff_nat_deg_le_lem_6 | exact hP | exact hB | exact IsConvexMeasureExistsPred82 | exact hL | exact hD
    | exact Computable.id | exact hconst 1 | exact hconst 2

lemma witt_subspace_prop_lem_186 {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : CoreArithmeticNs3828 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.IsExpNormExistsPred14 C t y) :
    D.IsExpNormExistsPred14 C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, h_le_hyp_11920, b₆, h_le_hyp_15390⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (h_le_hyp_15390 φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, core_arithmetic_eq_lem_7230⟩ := h_le_hyp_11920 φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (core_arithmetic_eq_lem_7230 v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, core_arithmetic_eq_lem_7230⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (core_arithmetic_eq_lem_7230 f).trans h₁⟩

lemma log_height_eq_lem_6 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

lemma witt_subspace_prop_of_log_height_log_lem {L' : Type} [Field L'] [NumberField L'] {ι : Type}
    [Fintype ι] (g : ℕ)
    (u : ι → L') {s' : L'} (hs' : s' ≠ 0) {H' B' bu IsDiffExistsPred4 : ℝ} (hB' : 0 ≤ B') (h_lt_hyp_1960 : B' < H')
    {N : ℕ} (val_fld_4070 : 0 < N) (hN1 : Real.exp H' ≤ N) (hN2 : (N : ℝ) ≤ Real.exp (H' + 1))
    (hint : ∀ f, IsIntegral ℤ (s' * u f))
    (h_step_hyp_48842 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B')
    (h_log_height_hyp_38 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * bu)
    (h_step_hyp_11636 : ∀ (ω : ι → L') (B : ℝ), (∀ φ : L' →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L' →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L', ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (IsDiffExistsPred4 * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L'), A f] ≤ IsDiffExistsPred4 * (∑ f', logHeight ![(1 : L'), ω f'] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B + 1))) :
    ∃ (G : L') (A : ι → L'), G ≠ 0 ∧ ∑ f, A f * u f ^ g = G ^ g ∧
      (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖) ∧
        ∀ f, ‖φ (u f / G)‖ ≤ Real.exp B') ∧
      (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (|IsDiffExistsPred4| * (B' + 2))) ∧
      logHeight ![(1 : L'), G] ≤ finrank ℚ L' * (2 * H' + B' + 1 + bu) ∧
      ∀ f, logHeight ![(1 : L'), A f] ≤
        |IsDiffExistsPred4| * (Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2)) := by
  classical
  have h_ne_zero_hyp_1684 : (N : L') ≠ 0 := by exact_mod_cast val_fld_4070.ne'
  have h_le_hyp_11796 : (0 : ℝ) < N := by exact_mod_cast val_fld_4070
  have h_log_le_hyp_632 : Real.log N ≤ H' + 1 := by
    rw [Real.log_le_iff_le_exp h_le_hyp_11796]; exact hN2
  set G : L' := (N : L') / s' with hG
  have h_ne_zero_hyp_1506 : G ≠ 0 := div_ne_zero h_ne_zero_hyp_1684 hs'
  have hω : ∀ f, u f / G = s' * u f / N := by
    intro f; rw [hG]; field_simp
  have hnorm : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ = ‖φ (s' * u f)‖ / N := by
    intro φ f; rw [hω, map_div₀, norm_div, map_natCast, Complex.norm_natCast]
  have mvpoly_poly_ideal_exists_lem_42 : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ ≤ Real.exp B' := by
    intro φ f
    obtain ⟨_, _, h2⟩ := h_step_hyp_48842 φ
    rw [hnorm, div_le_iff₀ h_le_hyp_11796]
    calc ‖φ (s' * u f)‖ ≤ Real.exp (H' + B') := log_exp_norm_le_lem_2 (h2 f)
      _ = Real.exp B' * Real.exp H' := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp B' * N := by gcongr
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ φ : L' →+* ℂ, ∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖ := by
    intro φ
    obtain ⟨f, h1, _⟩ := h_step_hyp_48842 φ
    refine ⟨f, ?_⟩
    rw [hnorm, le_div_iff₀ h_le_hyp_11796]
    calc Real.exp (-(B' + 1)) * N ≤ Real.exp (-(B' + 1)) * Real.exp (H' + 1) := by gcongr
      _ = Real.exp (H' - B') := by rw [← Real.exp_add]; ring_nf
      _ ≤ ‖φ (s' * u f)‖ := exp_norm_le_of_log_lem (by linarith) h1
  obtain ⟨A, hA1, hA2, val_fld_2980⟩ := h_step_hyp_11636 (fun f => u f / G) (B' + 1) (fun φ => by simpa using polynomial_rings_le_of_mvpoly_poly_lem_152 φ)
    (fun φ f => (mvpoly_poly_ideal_exists_lem_42 φ f).trans (Real.exp_le_exp.mpr (by linarith)))
  have hn : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hhN : logHeight₁ (N : L') ≤ finrank ℚ L' * (H' + 1) :=
    (log_height_finrank_log_le_lem_42 N val_fld_4070.ne').trans (mul_le_mul_of_nonneg_left h_log_le_hyp_632 hn)
  have artin_galois_eq_lem_9628 : ∀ f, logHeight₁ (s' * u f) ≤ finrank ℚ L' * (H' + B') := by
    intro f
    refine log_height_finrank_le_of_exp_norm_lem (hint f) (by linarith) fun φ => ?_
    obtain ⟨_, _, h2⟩ := h_step_hyp_48842 φ
    exact log_exp_norm_le_lem_2 (h2 f)
  have h_log_height_hyp_26 : ∀ f, logHeight₁ (u f / G) ≤ finrank ℚ L' * (2 * H' + B' + 1) := by
    intro f
    rw [hω, div_eq_mul_inv]
    calc logHeight₁ (s' * u f * (N : L')⁻¹)
        ≤ logHeight₁ (s' * u f) + logHeight₁ ((N : L')⁻¹) := logHeight₁_mul_le _ _
      _ = logHeight₁ (s' * u f) + logHeight₁ (N : L') := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * (H' + 1) := add_le_add (artin_galois_eq_lem_9628 f) hhN
      _ = finrank ℚ L' * (2 * H' + B' + 1) := by ring
  have hdisc : 0 ≤ Real.log |(discr L' : ℝ)| := by
    apply Real.log_nonneg
    have h0 := NumberField.discr_ne_zero L'
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  refine ⟨G, A, h_ne_zero_hyp_1506, ?_, fun φ => ⟨polynomial_rings_le_of_mvpoly_poly_lem_152 φ, mvpoly_poly_ideal_exists_lem_42 φ⟩, ?_, ?_, ?_⟩
  · have hu' : ∀ f, u f = G * (u f / G) := fun f => by field_simp
    calc ∑ f, A f * u f ^ g = ∑ f, G ^ g * (A f * (u f / G) ^ g) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          conv_lhs => rw [hu' f]
          ring
      _ = G ^ g := by rw [← Finset.mul_sum, hA1, mul_one]
  · intro φ f
    refine (hA2 φ f).trans (Real.exp_le_exp.mpr ?_)
    have : IsDiffExistsPred4 * (B' + 1 + 1) ≤ |IsDiffExistsPred4| * (B' + 1 + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    linarith
  · rw [log_height_eq_lem_6]
    let φ₀ : L' →+* ℂ := (Classical.arbitrary (InfinitePlace L')).embedding
    obtain ⟨f, h1, _⟩ := h_step_hyp_48842 φ₀
    have h_ne_zero_hyp_970 : s' * u f ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero, Real.log_zero] at h1
      linarith
    have huf : u f ≠ 0 := right_ne_zero_of_mul h_ne_zero_hyp_970
    have h_log_height_finrank_le_hyp_4 : logHeight₁ s' ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * bu := by
      calc logHeight₁ s' = logHeight₁ (s' * u f * (u f)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ huf, mul_one]
        _ ≤ logHeight₁ (s' * u f) + logHeight₁ (u f)⁻¹ := logHeight₁_mul_le _ _
        _ = logHeight₁ (s' * u f) + logHeight₁ (u f) := by rw [logHeight₁_inv]
        _ ≤ _ := add_le_add (artin_galois_eq_lem_9628 f) (h_log_height_hyp_38 f)
    calc logHeight₁ G = logHeight₁ ((N : L') * s'⁻¹) := by rw [hG, div_eq_mul_inv]
      _ ≤ logHeight₁ (N : L') + logHeight₁ s'⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ (N : L') + logHeight₁ s' := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + 1) + (finrank ℚ L' * (H' + B') + finrank ℚ L' * bu) :=
          add_le_add hhN h_log_height_finrank_le_hyp_4
      _ = finrank ℚ L' * (2 * H' + B' + 1 + bu) := by ring
  · intro f
    have hsum : ∑ f', logHeight ![(1 : L'), u f' / G] ≤
        Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) := by
      simp_rw [log_height_eq_lem_6]
      calc ∑ f', logHeight₁ (u f' / G) ≤ ∑ _f' : ι, finrank ℚ L' * (2 * H' + B' + 1) :=
            Finset.sum_le_sum fun f' _ => h_log_height_hyp_26 f'
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs0 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] :=
      Finset.sum_nonneg fun f' _ => logHeight_nonneg _
    have h_step_hyp_61424 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (B' + 1 + 1) := by
      have : 0 ≤ (finrank ℚ L' : ℝ) * (B' + 1 + 1) := mul_nonneg hn (by linarith)
      linarith
    calc logHeight ![(1 : L'), A f] ≤ IsDiffExistsPred4 * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) := val_fld_2980 f
      _ ≤ |IsDiffExistsPred4| * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h_step_hyp_61424
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have : (finrank ℚ L' : ℝ) * (B' + 1 + 1) = finrank ℚ L' * (B' + 2) := by ring
          linarith

end WittSubspaceNs254

end Arithmetic2.AbelianHeights
