import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq33
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix58
import Proofs.MvPolynomial.MvpolyMatrixCoprime2

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.B
open aux_sym_5167.aux_sym_6953 Matrix Complex aux_sym_9078

theorem aux_sym_10750 {g M : ℕ} (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) (c : aux_sym_6119 g M) : ‖aux_sym_347 M τ y c‖ =
    ‖matrixComplexMultisetDef_5 0 τ (fun j => -(((c (.inr j) : ℕ) : ℝ) / M + y (.inr j)))
      fun j => ((((c (.inl j) : ℕ) : ℝ) / M + y (.inl j) : ℝ) : ℂ)‖ := by
  rw [aux_sym_347, norm_eq_lem_138, aux_eq_lem_7025, eq_of_complex_lem_1059, norm_mul, add_zero, aux_lem_1349]
  have : ∀ x : aux_sym_6975 g → ℝ, (aux_decl_363 x ⬝ᵥ aux_sym_173 x / 2).im = 0 := fun x => by simp [aux_sym_173, aux_decl_363, dotProduct, im_sum]
  rw [this, mul_zero, neg_zero, Real.exp_zero, one_mul]
  rfl

theorem aux_lem_25408 : auxDef_9967 := by
  intro g c hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  obtain ⟨D, hD, h_step_3241⟩ : ∃ D : ℕ, 0 < D ∧ 1 / (D : ℝ) ≤ c := ⟨n + 1, n.succ_pos, by push_cast; exact hn.le⟩
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨C₀, hC₀⟩ := matrix_complex_le_of_multiset_lem (g := g) 0 hc
  refine ⟨1 + 4 * g * D ^ 2 + 4 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 2, by positivity, fun M hM hd => ?_⟩
  have hR := aux_lem_16092 (g := g) hD (Nat.le_of_dvd hM hd)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 ≤ Real.pi * (g * D) := by positivity
  refine ⟨max C₀ (Real.pi * (g * D) + 1), lt_max_of_lt_right (by positivity), fun τ ⟨hτ, r1, r2, aux_sym_1252, _⟩ y => ⟨?_, ?_⟩⟩
  · have hY : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (r1 i)
    have h_step_5276 : ∀ i j, 1 / (D : ℝ) * |(τ i j).im| ≤ (τ i i).im := fun i j =>
      (mul_le_mul_of_nonneg_right h_step_3241 (abs_nonneg _)).trans (r2 i j)
    choose a p hk using fun j => aux_sym_956.aux_eq_lem_7901 hM ⌊-(M * y (.inr j))⌋
    let u : Fin g → ℝ := fun j => -y (.inr j) - (⌊-(M * y (.inr j))⌋ : ℝ) / M
    have hu : ∀ j, |(M : ℝ) * u j| ≤ 1 := fun j => by
      have e : (M : ℝ) * u j = Int.fract (-(M * y (.inr j))) := by simp only [u, Int.fract]; field_simp
      rw [e, abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
    have hu' : ∀ j, |u j| ≤ 1 := fun j => by
      have := hu j
      rw [abs_mul, abs_of_nonneg (by linarith)] at this
      nlinarith [abs_nonneg (u j)]
    have h1 := hR τ ⟨hτ, fun x => (mul_le_mul_of_nonneg_right h_step_3241
      (Finset.sum_nonneg fun i _ => mul_nonneg (hY i) (sq_nonneg _))).trans (aux_sym_1252 x), fun j => h_step_3241.trans (r1 j), h_step_5276⟩
      u (fun j => y (.inl j)) hu
    have h2 : ‖matrixComplexMultisetDef_4 0 M τ u fun j => (y (.inl j) : ℂ)‖ ≤ ‖aux_sym_347 M τ y‖ := by
      rw [complex_exp_eq_of_matrix_lem 0 hM hτ, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
        inv_mul_le_iff₀ (by positivity)]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖aux_sym_347 M τ y‖ fun b _ => ?_).trans (by simp))
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm (aux_sym_347 M τ y) (Sum.elim b a))
      have e1 : (fun j => -((((Sum.elim b a : aux_sym_6119 g M) (.inr j) : ℕ) : ℝ) / M + y (.inr j))) = fun j => u j + p j := by
        funext j
        have : (⌊-(M * y (.inr j))⌋ : ℝ) = (a j : ℕ) + M * p j := by exact_mod_cast hk j
        simp only [u, this, Sum.elim_inr]
        field_simp; ring
      have e2 : ‖exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / M))‖ = 1 := by
        have := norm_eq_lem_121 (-∑ j, u j * ((b j : ℕ) : ℝ) / M)
        rw [ex] at this
        push_cast at this
        rwa [mul_neg] at this
      rw [aux_sym_10750, e1, eq_of_matrix_complex_lem_168, norm_mul, e2, one_mul]
      congr 2
      funext j
      simp [add_comm]
    have h3 : ‖aux_sym_8395 τ 0 u‖ = Real.exp (-(Real.pi * ∑ i, ∑ j, u i * ((τ i j).im * u j))) := by
      have : ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)).im = ∑ i, ∑ j, u i * ((τ i j).im * u j) := by
        simp [dotProduct, mulVec, im_sum, Finset.mul_sum]
      rw [aux_sym_8395, norm_exp, ← this]
      simp
    have h4 : ∑ i, ∑ j, u i * ((τ i j).im * u j) ≤ g * D * sumDef_219 τ := by
      rw [sumDef_219, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => (Finset.sum_le_card_nsmul _ _ (D * (τ i i).im) fun j _ => ?_).trans
        (by simp [mul_assoc])
      have k := h_step_5276 i j
      rw [one_div, inv_mul_le_iff₀ hD'] at k
      refine (le_abs_self _).trans (le_trans ?_ k)
      rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_left (by positivity) (hu' i)).trans (mul_le_of_le_one_right (abs_nonneg _) (hu' j))
    have ht : 0 ≤ sumDef_219 τ := Finset.sum_nonneg fun i _ => hY i
    refine le_trans ?_ (h1.trans h2)
    have h5 := le_max_right C₀ (Real.pi * (g * D) + 1)
    generalize max C₀ (Real.pi * (g * D) + 1) = C at h5 ⊢
    have aux_sym_10106 : Real.exp (-(C * (1 + sumDef_219 τ))) ≤ ‖aux_sym_8395 τ 0 u‖ * Real.exp (-1) := by
      rw [h3, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left h4 Real.pi_pos.le, mul_le_mul_of_nonneg_right h5 ht]
    nlinarith [Real.exp_neg_one_lt_d9, norm_nonneg (aux_sym_8395 τ 0 u)]
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (by positivity))).2 fun k => ?_
    rw [aux_sym_10750]
    exact (hC₀ τ ⟨hτ, aux_sym_1252, r1, r2⟩ _ _).trans (le_max_left _ _)

theorem aux_sym_6136 (hB : auxDef_369) (hR : auxDef_12687) (hA : AuxNs76) (h7 : aux_sym_6087) (hG : auxDef_7294) (hL : auxDef_9967) : auxDef_1748 := by
  intro g
  obtain ⟨c, hc, h_step_23599⟩ := hR g
  obtain ⟨c', η, h1, h2, h3, h_step_45986⟩ := hA g c hc
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (hB g c' h1) (AuxNs1460.aux_decl_400 (hL g c' h1) (hG g))) fun M hM ⟨⟨h4, 𝒯, hb⟩, hl, hg⟩ => ?_
  exact ⟨c', 𝒯, ⟨hM, h4, c, c', η, h1, h2, h3, h_step_23599, h_step_45986, hb⟩,
    ⟨h1, fun τ hτ => (h_step_23599 τ hτ).imp fun γ h => (h7 g).2.1 c c' _ h1 h2 h⟩, hb, hl, hg⟩

end aux_sym_2832.B
