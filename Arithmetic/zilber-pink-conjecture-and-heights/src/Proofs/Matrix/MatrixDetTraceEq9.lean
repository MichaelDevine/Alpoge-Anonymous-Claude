import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix3
import Proofs.Matrix.MatrixDetRingHom14
import Proofs.Matrix.MatrixTraceFinrank3
import Proofs.Matrix.MatrixDetTrace7
import Proofs.Polynomial.PolyMatrixDetMem2
import Proofs.Matrix.MatrixComplexContinuous3
import Proofs.Matrix.MatrixDetTraceEq13
import Proofs.MvPolynomial.MvpolyPolyMatrixEq41
import Proofs.Calculus.ComplexDerivFilterLe2
import Proofs.Matrix.MatrixDetComplexEq9
import Proofs.Matrix.MatrixDetComplex8

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex
variable {g : ℕ}

private lemma aux_sym_2869 (a b : AuxNs196 g ℤ) : aux_sym_345 (a * b) = aux_sym_345 a * aux_sym_345 b := by
  simp only [aux_sym_345]
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma aux_eq_lem_9282 : aux_sym_345 (1 : AuxNs196 g ℤ) = 1 := by
  simp [aux_sym_345]

private lemma aux_sym_10662 (a b : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (a * b).1 τ = aux_sym_47 a.1 (aux_sym_47 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := aux_lem_15994 g
  rw [h1, h1, h1, Submonoid.coe_mul, aux_sym_2869]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma aux_sym_9938 (a : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 a.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨h1, h2, -, h4⟩ := aux_lem_15994 g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1

private lemma aux_sym_324 {τ : aux_sym_3628 g} : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := aux_lem_15994 g
  rw [h1, OneMemClass.coe_one, aux_eq_lem_9282]
  exact (h3 τ).1

private lemma aux_eq_lem_11418 (a : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 a⁻¹.1 (aux_sym_47 a.1 τ) = τ := by
  rw [← aux_sym_10662 _ _ hτ, inv_mul_cancel, aux_sym_324]

private lemma aux_eq_lem_444 (a : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 a.1 (aux_sym_47 a⁻¹.1 τ) = τ := by
  rw [← aux_sym_10662 _ _ hτ, mul_inv_cancel, aux_sym_324]

private lemma continuous_lem_223 (a : aux_sym_5458 g) : ContinuousOn (aux_sym_47 a.1) (aux_sym_5808 g) := by
  obtain ⟨h1, h2, -, h4⟩ := aux_lem_15994 g
  rw [show aux_sym_47 a.1 = complexDef_601 (aux_sym_345 a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

private lemma trace_complex_eq_of_matrix_lem (σ : aux_sym_3628 g) (S : Matrix (Fin g) (Fin g) ℝ) (z : ℂ)
    (B : Matrix (Fin g) (Fin g) ℤ) :
    sumDef_219 (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ)) = sumDef_219 σ + z.im * S.trace := by
  simp [sumDef_219, Matrix.trace, Finset.sum_add_distrib, Finset.mul_sum]

private lemma exp_le_of_log_lem_9 {δ C₁ η t τS : ℝ} (m k : ℕ) (hδ : 0 < δ) (hC : δ ≤ C₁) (hη : 0 < η)
    (ht : Real.log (4 * (C₁ / δ) ^ (2 * (m + 1))) / (δ * η ^ 2) ≤ t) (hS : η * t ≤ τS) :
    C₁ ^ (2 * (m * (k + 1) + k)) * Real.exp (-(δ * (k + 1) * τS * η)) ≤
      δ ^ (2 * (m * (k + 1) + k)) / 4 := by
  set q := C₁ / δ with hq
  have aux_sym_1386 : 1 ≤ q := by rw [hq, le_div_iff₀ hδ]; linarith
  set a := q ^ (2 * (m + 1)) with ha
  have aux_sym_4153 : 1 ≤ a := one_le_pow₀ aux_sym_1386
  have hC₁ : C₁ = δ * q := by rw [hq]; field_simp
  have aux_sym_5417 : (k + 1 : ℝ) * Real.log (4 * a) ≤ δ * (k + 1) * τS * η := by
    have h1 : Real.log (4 * a) ≤ δ * η ^ 2 * t := by
      rw [div_le_iff₀ (by positivity)] at ht; linarith
    have h2 : δ * η ^ 2 * t ≤ δ * η * τS := by
      have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ δ * η)
      nlinarith
    have h3 : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith
  have aux_sym_4200 : Real.exp (-(δ * (k + 1) * τS * η)) ≤ ((4 * a) ^ (k + 1))⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * a), ← Real.exp_nat_mul, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have aux_sym_5406 : q ^ (2 * (m * (k + 1) + k)) ≤ a ^ (k + 1) := by
    rw [ha, ← pow_mul]
    exact pow_le_pow_right₀ aux_sym_1386 (by nlinarith)
  rw [hC₁, mul_pow]
  have h_step_12766 : 0 < δ ^ (2 * (m * (k + 1) + k)) := by positivity
  calc δ ^ (2 * (m * (k + 1) + k)) * q ^ (2 * (m * (k + 1) + k)) *
        Real.exp (-(δ * (k + 1) * τS * η))
      ≤ δ ^ (2 * (m * (k + 1) + k)) * a ^ (k + 1) * ((4 * a) ^ (k + 1))⁻¹ := by
        gcongr
    _ = δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) ^ (k + 1) := by
        have : a ^ (k + 1) ≠ 0 := by positivity
        rw [mul_pow, one_div, inv_pow]
        field_simp
    _ ≤ δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)) h_step_12766.le
    _ = δ ^ (2 * (m * (k + 1) + k)) / 4 := by ring

private lemma aux_le_lem_3585 {D X Y aux_sym_5124 aux_sym_4774 aux_sym_9538 : ℝ} (m k : ℕ) (hD : 0 < D) (h_step_14318 : 0 ≤ aux_sym_5124)
    (hN : aux_sym_4774 ^ 2 = D * Y ^ 2) (hU : aux_sym_5124 ≤ aux_sym_9538 * aux_sym_4774 ^ k) :
    (D ^ m * X ^ 2) ^ (k + 1) * aux_sym_5124 ^ 2 / D ^ (m * (k + 1) + k) ≤ (X ^ 2) ^ (k + 1) * aux_sym_9538 ^ 2 * (Y ^ 2) ^ k := by
  have aux_sym_3777 : aux_sym_5124 ^ 2 ≤ aux_sym_9538 ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by
    calc aux_sym_5124 ^ 2 ≤ (aux_sym_9538 * aux_sym_4774 ^ k) ^ 2 := pow_le_pow_left₀ h_step_14318 hU 2
      _ = aux_sym_9538 ^ 2 * (aux_sym_4774 ^ 2) ^ k := by ring
      _ = aux_sym_9538 ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by rw [hN, mul_pow]
  rw [div_le_iff₀ (by positivity)]
  calc (D ^ m * X ^ 2) ^ (k + 1) * aux_sym_5124 ^ 2 ≤ (D ^ m * X ^ 2) ^ (k + 1) * (aux_sym_9538 ^ 2 * (D ^ k * (Y ^ 2) ^ k)) :=
        mul_le_mul_of_nonneg_left aux_sym_3777 (by positivity)
    _ = (X ^ 2) ^ (k + 1) * aux_sym_9538 ^ 2 * (Y ^ 2) ^ k * D ^ (m * (k + 1) + k) := by ring

private lemma aux_le_lem_4743 {D Y aux_sym_5206 aux_sym_4774 s : ℝ} (n : ℕ) (hD : 0 < D) (hF : 0 ≤ aux_sym_5206)
    (hN : aux_sym_4774 ^ 2 = D * Y ^ 2) (h_step_9688 : aux_sym_5206 ≤ s * aux_sym_4774 ^ n) : aux_sym_5206 ^ 2 / D ^ n ≤ s ^ 2 * (Y ^ 2) ^ n := by
  rw [div_le_iff₀ (by positivity)]
  calc aux_sym_5206 ^ 2 ≤ (s * aux_sym_4774 ^ n) ^ 2 := pow_le_pow_left₀ hF h_step_9688 2
    _ = s ^ 2 * (aux_sym_4774 ^ 2) ^ n := by ring
    _ = s ^ 2 * (Y ^ 2) ^ n * D ^ n := by rw [hN, mul_pow]; ring

private lemma aux_le_lem_1622 {D Y aux_sym_5206 aux_sym_4774 s δ : ℝ} (n : ℕ) (hD : 0 < D) (hN : aux_sym_4774 ^ 2 = D * Y ^ 2)
    (hδ : 0 ≤ δ) (hY : δ ≤ Y) (hs : 0 ≤ s) (hF : 0 ≤ aux_sym_5206) (h_step_34140 : 0 ≤ aux_sym_4774)
    (h : aux_sym_5206 ^ 2 / D ^ n ≤ s ^ 2 * (δ ^ (2 * n) / 4)) : aux_sym_5206 ≤ s / 2 * aux_sym_4774 ^ n := by
  rw [div_le_iff₀ (by positivity)] at h
  have h1 : δ ^ (2 * n) ≤ (Y ^ 2) ^ n := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hδ hY 2) n
  have h2 : aux_sym_5206 ^ 2 ≤ (s / 2 * aux_sym_4774 ^ n) ^ 2 := by
    calc aux_sym_5206 ^ 2 ≤ s ^ 2 * (δ ^ (2 * n) / 4) * D ^ n := h
      _ ≤ s ^ 2 * ((Y ^ 2) ^ n / 4) * D ^ n := by gcongr
      _ = (s / 2) ^ 2 * (aux_sym_4774 ^ 2) ^ n := by rw [hN, mul_pow]; ring
      _ = (s / 2 * aux_sym_4774 ^ n) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ hF (by positivity) two_ne_zero).1 h2

private theorem matrix_trace_le_of_det_lem {M : ℕ} {c' η : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (hB : Base g M c' 𝒯) (h7 : ∀ γ : aux_sym_5458 g, ∀ τ ∈ aux_sym_5808 g,
      ‖aux_sym_9136 M (aux_sym_47 γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖aux_sym_9136 M τ‖ ^ 2)
    (hη : 0 < η) {T : Finset (aux_sym_6119 g M)} (hT : T ∈ 𝒯) :
    ∃ R₀ : ℝ, ∀ (γ : aux_sym_5458 g) (σ : aux_sym_3628 g) (S : Matrix (Fin g) (Fin g) ℝ), R₀ ≤ sumDef_219 σ →
      η * sumDef_219 σ ≤ S.trace →
      (∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧
        AuxNs143 c' (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))) →
      ∀ (k : ℕ) (u : aux_sym_3628 g → ℂ) (s : ℝ), ComplexNormStruct2 M k u → 0 ≤ s →
      (∀ z : ℂ, -η ≤ z.im →
        ‖aux_sym_4076 M T (aux_sym_47 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (aux_sym_47 γ.1 (σ + z • S.map ofReal))‖ ≤
          s * ‖aux_sym_9136 M (aux_sym_47 γ.1 (σ + z • S.map ofReal))‖ ^ (4 ^ g * (k + 1) + k)) →
      ‖aux_sym_4076 M T (aux_sym_47 γ.1 σ) ^ (k + 1) * u (aux_sym_47 γ.1 σ)‖ ≤
        s / 2 * ‖aux_sym_9136 M (aux_sym_47 γ.1 σ)‖ ^ (4 ^ g * (k + 1) + k) := by
  obtain ⟨C, δ, hδ, h_step_31253⟩ := hB.decay
  refine ⟨Real.log (4 * (max C δ / δ) ^ (2 * (4 ^ g + 1))) / (δ * η ^ 2), ?_⟩
  intro γ σ S hR hS h_step_45986 k u s hu hs aux_sym_7917
  set C₁ := max C δ with hC₁
  have h_step_12040 : 0 < C₁ := hδ.trans_le (le_max_right _ _)
  obtain ⟨h_step_16172, h_step_34838, -, h_step_37994⟩ := aux_lem_15994 g
  have hact : ∀ τ ∈ aux_sym_5808 g, aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
    intro τ hτ; rw [h_step_16172]; exact ((h_step_37994 _ (h_step_34838 γ).1).2 τ hτ).1
  obtain ⟨aux_sym_9538, h_step_44638⟩ := hu.bdd
  set n := 4 ^ g * (k + 1) + k with hn
  set lam : ℝ := δ * (k + 1) * S.trace with aux_sym_6910
  have h_step_16678 : ∀ z : ℂ, -η ≤ z.im → σ + z • S.map ofReal ∈ aux_sym_5808 g := fun z hz => by
    obtain ⟨B, hBs, h_step_46061⟩ := h_step_45986 z hz
    exact (MatrixDetNs19.complex_iff_of_matrix_lem_6 _ hBs).1 h_step_46061.1
  have aux_sym_6653 : ∀ z : ℂ, -η ≤ z.im → (den γ.1 (σ + z • S.map ofReal)).det ≠ 0 :=
    fun z hz => ((h_step_34838 γ).2 _ (h_step_16678 z hz)).1
  obtain ⟨T', hT', h_step_34581⟩ := MatrixDetNs19.det_norm_eq_of_finset_lem hB hT γ
  have h_step_48973 : ∀ z : ℂ, -η ≤ z.im → ‖aux_sym_9136 M (σ + z • S.map ofReal)‖ ≤ C₁ := by
    intro z hz
    obtain ⟨B, hBs, h_step_46061⟩ := h_step_45986 z hz
    obtain ⟨_, _, hn'⟩ := MatrixDetNs19.aux_decl_183 aux_lem_18559 hB h7 hBs hT'
    rw [(hn' _ (h_step_16678 z hz)).2]
    exact (pi_norm_le_iff_of_nonneg h_step_12040.le).2 fun i => ((h_step_31253 _ h_step_46061).2.1 i).trans (le_max_left _ _)
  have h_step_24519 : ∀ z : ℂ, -η ≤ z.im → ‖aux_sym_4076 M T' (σ + z • S.map ofReal)‖ ≤
      C₁ * Real.exp (-(δ * (sumDef_219 σ + z.im * S.trace))) := by
    intro z hz
    obtain ⟨B, hBs, h_step_46061⟩ := h_step_45986 z hz
    obtain ⟨T'', hT'', hn'⟩ := MatrixDetNs19.aux_decl_183 aux_lem_18559 hB h7 hBs hT'
    rw [(hn' _ (h_step_16678 z hz)).1, ← trace_complex_eq_of_matrix_lem σ S z B]
    exact ((h_step_31253 _ h_step_46061).2.2 T'' hT'').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h0 : σ + (0 : ℂ) • S.map ofReal = σ := by simp
  have h_step_25833 : -η ≤ (0 : ℂ).im := by simp; linarith
  have aux_sym_8976 : δ ≤ ‖aux_sym_9136 M σ‖ := by
    obtain ⟨B, hBs, h_step_46061⟩ := h_step_45986 0 h_step_25833
    obtain ⟨_, _, hn'⟩ := MatrixDetNs19.aux_decl_183 aux_lem_18559 hB h7 hBs hT'
    rw [h0] at h_step_46061
    have hs0 := h_step_16678 0 h_step_25833
    rw [h0] at hs0
    rw [(hn' σ hs0).2]
    obtain ⟨i, hi⟩ := (h_step_31253 _ h_step_46061).1
    exact hi.trans (norm_le_pi_norm _ i)
  have hf : matrixComplexDerivDef_4 (fun τ => aux_sym_4076 M T τ ^ (k + 1) * u τ) :=
    MatrixDetNs30.of_complex_lem_570 (MatrixDetNs30.of_complex_lem_426 (MatrixDetNs30.of_finset_lem_114 hB T) (k + 1))
      hu.aux_sym_5811
  set Φ : ℂ → ℂ := fun z => (aux_sym_4076 M T (aux_sym_47 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (aux_sym_47 γ.1 (σ + z • S.map ofReal))) ^ 2 / (den γ.1 (σ + z • S.map ofReal)).det ^ n *
      exp (-2 * I * lam * z) with hΦ
  have hdiff : ∀ z : ℂ, -(η / 2) ≤ z.im → DifferentiableAt ℂ Φ z := by
    intro z hz
    have aux_sym_398 : ∀ᶠ w in nhds z, σ + w • S.map ofReal ∈ aux_sym_5808 g :=
      Filter.eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show -η < z.im by linarith))
        fun w hw => h_step_16678 w (le_of_lt hw)
    have h1 := MatrixDetNs30.complex_deriv_of_eventually_lem_13 aux_lem_15994 γ σ (S.map ofReal) hf aux_sym_398
    have h2 := MatrixDetNs30.det_complex_lem γ.1 σ (S.map ofReal) z
    exact ((h1.pow 2).div (h2.pow n) (pow_ne_zero _ (aux_sym_6653 z (by linarith)))).mul (by fun_prop)
  have hnorm : ∀ z : ℂ, ‖Φ z‖ = ‖aux_sym_4076 M T (aux_sym_47 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (aux_sym_47 γ.1 (σ + z • S.map ofReal))‖ ^ 2 / ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n *
      Real.exp (2 * lam * z.im) := by
    intro z
    rw [hΦ, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  have hsplit : ∀ z : ℂ, -η ≤ z.im →
      ‖aux_sym_4076 M T (aux_sym_47 γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (aux_sym_47 γ.1 (σ + z • S.map ofReal))‖ ^ 2 /
        ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n ≤
      (‖aux_sym_4076 M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max aux_sym_9538 0 ^ 2 *
        (‖aux_sym_9136 M (σ + z • S.map ofReal)‖ ^ 2) ^ k := by
    intro z hz
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (aux_sym_6653 z hz)
    have hU : ‖u (aux_sym_47 γ.1 (σ + z • S.map ofReal))‖ ≤
        max aux_sym_9538 0 * ‖aux_sym_9136 M (aux_sym_47 γ.1 (σ + z • S.map ofReal))‖ ^ k :=
      (h_step_44638 _ (hact _ (h_step_16678 z hz))).trans
        (mul_le_mul_of_nonneg_right (le_max_left aux_sym_9538 0) (pow_nonneg (norm_nonneg _) _))
    have := aux_le_lem_3585 (X := ‖aux_sym_4076 M T' (σ + z • S.map ofReal)‖) (4 ^ g) k hD (norm_nonneg _)
      (h7 γ _ (h_step_16678 z hz)) hU
    rw [← h_step_34581 _ (h_step_16678 z hz)] at this
    rw [norm_mul, norm_pow, show ∀ a b : ℝ, (a ^ (k + 1) * b) ^ 2 = (a ^ 2) ^ (k + 1) * b ^ 2 from
      fun a b => by ring]
    exact this
  have hA : ∀ z : ℂ, -(η / 2) ≤ z.im → ‖Φ z‖ ≤
      (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * sumDef_219 σ)) * max aux_sym_9538 0 ^ 2 * (C₁ ^ 2) ^ k := by
    intro z hz
    have hz' : -η ≤ z.im := by linarith
    have hE : (Real.exp (-(δ * (sumDef_219 σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
        Real.exp (2 * lam * z.im) = Real.exp (-(2 * δ * (k + 1) * sumDef_219 σ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; rw [aux_sym_6910]; push_cast; ring
    rw [hnorm]
    calc _ ≤ (‖aux_sym_4076 M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max aux_sym_9538 0 ^ 2 *
          (‖aux_sym_9136 M (σ + z • S.map ofReal)‖ ^ 2) ^ k * Real.exp (2 * lam * z.im) :=
          mul_le_mul_of_nonneg_right (hsplit z hz') (Real.exp_pos _).le
      _ ≤ ((C₁ * Real.exp (-(δ * (sumDef_219 σ + z.im * S.trace)))) ^ 2) ^ (k + 1) * max aux_sym_9538 0 ^ 2 *
          (C₁ ^ 2) ^ k * Real.exp (2 * lam * z.im) := by
          have hX : (‖aux_sym_4076 M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) ≤
              ((C₁ * Real.exp (-(δ * (sumDef_219 σ + z.im * S.trace)))) ^ 2) ^ (k + 1) :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (h_step_24519 z hz') 2) _
          have hY : (‖aux_sym_9136 M (σ + z • S.map ofReal)‖ ^ 2) ^ k ≤ (C₁ ^ 2) ^ k :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (h_step_48973 z hz') 2) _
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hX (sq_nonneg _))
            hY (pow_nonneg (sq_nonneg _) _) (mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _)))
            (Real.exp_pos _).le
      _ = (C₁ ^ 2) ^ (k + 1) * ((Real.exp (-(δ * (sumDef_219 σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
          Real.exp (2 * lam * z.im)) * max aux_sym_9538 0 ^ 2 * (C₁ ^ 2) ^ k := by ring
      _ = (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * sumDef_219 σ)) * max aux_sym_9538 0 ^ 2 *
          (C₁ ^ 2) ^ k := by rw [hE]
  have h_step_5968 : ∀ x : ℝ, ‖Φ ((x : ℂ) - ((η / 2 : ℝ) : ℂ) * I)‖ ≤
      s ^ 2 * C₁ ^ (2 * n) * Real.exp (-(lam * η)) := by
    intro x
    set z : ℂ := (x : ℂ) - ((η / 2 : ℝ) : ℂ) * I
    have hzi : z.im = -(η / 2) := by simp [z]
    have hz' : -η ≤ z.im := by rw [hzi]; linarith
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (aux_sym_6653 z hz')
    have he := aux_le_lem_4743 n hD (norm_nonneg _) (h7 γ _ (h_step_16678 z hz')) (aux_sym_7917 z hz')
    rw [hnorm, hzi, show 2 * lam * -(η / 2) = -(lam * η) by ring]
    refine mul_le_mul_of_nonneg_right (he.trans ?_) (Real.exp_pos _).le
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (h_step_48973 z hz') 2) n) (sq_nonneg s)
  have hPL := ComplexDerivNs21.norm_le_of_complex_deriv_lem_2 (F := Φ) (by positivity) hdiff hA h_step_5968
  rw [hnorm 0, h0] at hPL
  simp only [Complex.zero_im, mul_zero, Real.exp_zero, mul_one] at hPL
  have h_step_9445 := exp_le_of_log_lem_9 (4 ^ g) k hδ (le_max_right C δ) hη hR hS
  have hD0 : 0 < ‖(den γ.1 σ).det‖ := by
    have := aux_sym_6653 0 h_step_25833; rw [h0] at this; exact norm_pos_iff.2 this
  have hs0 := h_step_16678 0 h_step_25833
  rw [h0] at hs0
  refine aux_le_lem_1622 n hD0 (h7 γ σ hs0) hδ.le aux_sym_8976 hs (norm_nonneg _) (norm_nonneg _) (hPL.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [aux_sym_6910]; exact h_step_9445) (sq_nonneg s)

theorem aux_lem_31797 : aux_sym_8648 := by
  intro g M 𝒯 hL 𝔩 τ₀ hN T hT
  obtain ⟨-, -, c, c', η, hc', hcc, hη, h_step_23599, h_step_21586, hB⟩ := id hL
  have hc : 0 < c := hc'.trans_le hcc
  obtain ⟨-, -, hfin, -, -, -, h7, -⟩ := aux_lem_5356 g M 𝒯 hL
  set W := aux_sym_179 𝔩 τ₀ with hW
  have hWs : W ⊆ aux_sym_5808 g := fun τ hτ => hτ.1
  have h_step_35899 : (aux_sym_6206 W {τ | AuxNs143 c τ}).Finite := aux_lem_23447 g c 𝔩 τ₀ hc hN
  have aux_sym_5944 : ∀ Z ∈ aux_sym_6206 W {τ | AuxNs143 c τ}, ∃ (h_step_24355 : Lie g) (τ' : aux_sym_3628 g), aux_sym_5787 h_step_24355 τ' ∧ Z = aux_sym_179 h_step_24355 τ' := by
    rintro Z ⟨⟨γ, rfl⟩, -⟩
    obtain ⟨h_step_16172, h_step_34838, -, -⟩ := aux_lem_15994 g
    obtain ⟨h_step_41542, -, h_step_48487⟩ := aux_lem_27086 g (aux_sym_345 γ.1) (h_step_34838 γ).1
    obtain ⟨h_step_24355, h_step_29375⟩ := h_step_41542 𝔩
    obtain ⟨h_step_28412, -, -, h_step_5657, -⟩ := (h_step_48487 𝔩 h_step_24355 h_step_29375).2.2 τ₀ hN.1
    refine ⟨h_step_24355, _, h_step_28412 hN, ?_⟩
    rw [show aux_sym_47 γ.1 = complexDef_601 (aux_sym_345 γ.1) from funext (h_step_16172 γ.1), h_step_5657]
  choose! h_step_17999 h_step_181 h_step_25364 h_step_1431 using aux_sym_5944
  choose aux_sym_4259 h_step_50592 using fun Z : Set (aux_sym_3628 g) => h_step_21586 (aux_sym_4713 (h_step_17999 Z)) (aux_sym_822 (h_step_181 Z))
  obtain ⟨R₁, hR₁⟩ := (h_step_35899.image aux_sym_4259).bddAbove
  obtain ⟨R₀, hR₀⟩ := matrix_trace_le_of_det_lem hB h7 hη hT
  set R := max R₀ R₁
  set aux_sym_2312 := {τ : aux_sym_3628 g | AuxNs143 c τ ∧ sumDef_219 τ ≤ R}
  have hKc : IsCompact aux_sym_2312 := (aux_lem_18559 g).2.2.1 c R hc
  have h_step_27326 : ∀ Z ∈ aux_sym_6206 W {τ | AuxNs143 c τ}, IsCompact (Z ∩ aux_sym_2312) := by
    intro Z aux_sym_5944
    refine hKc.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_) Set.inter_subset_right
    have hxK : x ∈ aux_sym_2312 := hKc.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    refine ⟨?_, hxK⟩
    have hx' := closure_mono Set.inter_subset_left hx
    rw [h_step_1431 Z aux_sym_5944] at hx' ⊢
    exact (aux_lem_17283 g _ _ (h_step_25364 Z aux_sym_5944)).2.2.1 x hxK.1.1 hx'
  have : Finite (aux_sym_5458 g ⧸ aux_sym_472 g M) := Subgroup.finite_quotient_of_finiteIndex
  have h_step_46044 : ∀ (Z : Set (aux_sym_3628 g)) (q : aux_sym_5458 g ⧸ aux_sym_472 g M), ∃ x : aux_sym_5458 g,
      (∃ y : aux_sym_5458 g, aux_sym_47 y.1 '' W = Z ∧ (y : aux_sym_5458 g ⧸ aux_sym_472 g M) = q) →
        aux_sym_47 x.1 '' W = Z ∧ (x : aux_sym_5458 g ⧸ aux_sym_472 g M) = q := by
    intro Z q
    by_cases h : ∃ y : aux_sym_5458 g, aux_sym_47 y.1 '' W = Z ∧ (y : aux_sym_5458 g ⧸ aux_sym_472 g M) = q
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose pick h_step_46044 using h_step_46044
  set Q := fun Z : Set (aux_sym_3628 g) => {q : aux_sym_5458 g ⧸ aux_sym_472 g M | ∃ y : aux_sym_5458 g, aux_sym_47 y.1 '' W = Z ∧ (y : aux_sym_5458 g ⧸ aux_sym_472 g M) = q}
  refine ⟨⋃ Z ∈ aux_sym_6206 W {τ | AuxNs143 c τ}, ⋃ q ∈ Q Z, aux_sym_47 (pick Z q)⁻¹.1 '' (Z ∩ aux_sym_2312), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨Z, aux_sym_5944, q, hq, y, ⟨h_step_38787, -⟩, rfl⟩ := hx
    rw [← (h_step_46044 Z q hq).1] at h_step_38787
    obtain ⟨w, hw, rfl⟩ := h_step_38787
    rw [aux_eq_lem_11418 _ (hWs hw)]
    exact hw
  · exact h_step_35899.isCompact_biUnion fun Z aux_sym_5944 => (Set.toFinite (Q Z)).isCompact_biUnion fun q _ =>
      (h_step_27326 Z aux_sym_5944).image_of_continuousOn ((continuous_lem_223 _).mono fun x hx => hx.2.1.1)
  intro k u s hu hs hbound τ hτ
  obtain ⟨γ, hγ⟩ := h_step_23599 τ hτ.1
  have h_step_12919 : aux_sym_47 γ.1 '' W ∈ aux_sym_6206 W {τ | AuxNs143 c τ} := ⟨⟨γ, rfl⟩, ⟨_, ⟨τ, hτ, rfl⟩, hγ⟩⟩
  by_cases hR : R ≤ sumDef_219 (aux_sym_47 γ.1 τ)
  · right
    set Z := aux_sym_47 γ.1 '' W
    have h_step_4888 : aux_sym_47 γ.1 τ ∈ aux_sym_179 (h_step_17999 Z) (h_step_181 Z) := h_step_1431 Z h_step_12919 ▸ ⟨τ, hτ, rfl⟩
    obtain ⟨S, hSU, h_step_7625, h_step_45986⟩ := h_step_50592 Z (aux_sym_47 γ.1 τ) hγ h_step_4888.2
      ((hR₁ ⟨Z, h_step_12919, rfl⟩).trans ((le_max_right _ _).trans hR))
    have aux_sym_9456 := (aux_lem_17283 g _ _ (h_step_25364 Z h_step_12919)).2.1 _ h_step_4888
    have key := hR₀ γ⁻¹ (aux_sym_47 γ.1 τ) S ((le_max_left _ _).trans hR) h_step_7625 h_step_45986 k u s hu hs ?_
    · rwa [aux_eq_lem_11418 _ hτ.1] at key
    intro z hz
    obtain ⟨B, hBs, h_step_46061⟩ := h_step_45986 z hz
    have hmem : aux_sym_47 γ.1 τ + z • S.map ofReal ∈ aux_sym_5808 g :=
      (MatrixDetNs19.complex_iff_of_matrix_lem_6 _ hBs).mp h_step_46061.1
    have hws := aux_lem_26948 g _ _ S aux_sym_9456.1 hSU z hmem
    rw [aux_sym_9456.2.1, ← h_step_1431 Z h_step_12919] at hws
    obtain ⟨w, hw, hw'⟩ := hws
    rw [← hw', aux_eq_lem_11418 _ (hWs hw)]
    exact hbound w hw
  · left
    obtain ⟨h_step_48475, hxq⟩ := h_step_46044 (aux_sym_47 γ.1 '' W) γ ⟨γ, rfl, rfl⟩
    have hst : (pick (aux_sym_47 γ.1 '' W) γ)⁻¹ * γ ∈ aux_sym_472 g M := QuotientGroup.eq.mp hxq
    refine ⟨γ⁻¹ * pick (aux_sym_47 γ.1 '' W) γ, ?_, aux_sym_47 (pick (aux_sym_47 γ.1 '' W) γ)⁻¹.1 (aux_sym_47 γ.1 τ), ?_, ?_⟩
    · simpa using inv_mem hst
    · simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨_, h_step_12919, γ, ⟨γ, rfl, rfl⟩, aux_sym_47 γ.1 τ, ⟨⟨τ, hτ, rfl⟩, hγ, le_of_not_ge hR⟩, rfl⟩
    · rw [aux_sym_10662 _ _ (aux_sym_9938 _ (aux_sym_9938 _ hτ.1)), aux_eq_lem_444 _ (aux_sym_9938 _ hτ.1),
        aux_eq_lem_11418 _ hτ.1]

end aux_sym_9078
