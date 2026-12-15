module
public import Proofs.MatrixLinear.CorollariesMatrixLinearMemPart3
public import Proofs.CombinatoricsGraph.CorollariesCoprimeCard
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem norm_le_of_coprime_card_lem {M : ℕ} (hM : 1 ≤ M) (f : ℍ → ℂ)
    (hf : ∀ γ ∈ Gamma0 M, f ∣[(2 : ℤ)] γ = f) (S : Set SL(2, ℤ))
    (hS : ∀ c d : ℤ, IsCoprime c d → ∃ γ ∈ S, γ 1 0 = c ∧ γ 1 1 = d)
    (σ : SL(2, ℤ) ⧸ Gamma0 M) (τ : ℍ)
    (hτ : ∀ c d : ℤ, ∃ s : Finset (ℤ × ℤ), 2 * M ≤ s.card ∧ ∀ v ∈ s, v ≠ 0 ∧
      v.1 ≡ c [ZMOD M] ∧ v.2 ≡ d [ZMOD M] ∧ ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im) :
    (M.totient * (2 * M) : ℝ≥0∞) * ‖(f ∣[(2 : ℤ)] (σ.out)⁻¹) τ‖ₑ ^ 2 ≤
      ∑' p : ℕ × S, {τ' : ℍ | (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
          ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ').im}.indicator
        (fun τ' => ‖(f ∣[(2 : ℤ)] (p.2 : SL(2, ℤ))) τ'‖ₑ ^ 2) τ := by
  classical
  set x := ‖(f ∣[(2 : ℤ)] (σ.out)⁻¹) τ‖ₑ ^ 2
  have hcd : IsCoprime (((σ.out)⁻¹ : SL(2, ℤ)) 1 0) (((σ.out)⁻¹ : SL(2, ℤ)) 1 1) :=
    Matrix.SpecialLinearGroup.isCoprime_row _ 1
  obtain ⟨T, hTcard, hT⟩ := coprime_prop_of_card_lem (n := 2 * M) hM hcd
    (fun v => v ≠ 0 ∧ ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im)
    (fun c d => by
      obtain ⟨s, hs, artin_galois_eq_lem_4258⟩ := hτ c d
      exact ⟨s, hs, fun v core_arithmetic_eq_lem_15176 => by
        obtain ⟨h0, h1, h2, h3⟩ := artin_galois_eq_lem_4258 v core_arithmetic_eq_lem_15176
        exact ⟨⟨h0, h3⟩, h1, h2⟩⟩)
  choose h_step_hyp_46616 h_step_hyp_36822 h_le_hyp_8336 h_coeff_hyp_50 using hS
  have h_lt_hyp_1018 : ∀ v ∈ T, 0 < Int.gcd v.1 v.2 := by
    intro v core_arithmetic_eq_lem_15176
    rw [Int.gcd_pos_iff]
    by_contra h
    push Not at h
    exact (hT v core_arithmetic_eq_lem_15176).1.1 (Prod.ext h.1 h.2)
  have hcop : ∀ v ∈ T, IsCoprime (v.1 / Int.gcd v.1 v.2) (v.2 / Int.gcd v.1 v.2) := fun v core_arithmetic_eq_lem_15176 =>
    Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd (h_lt_hyp_1018 v core_arithmetic_eq_lem_15176))
  let F : ℕ × S → ℝ≥0∞ := fun p => {τ' : ℍ | (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
      ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ').im}.indicator
        (fun τ' => ‖(f ∣[(2 : ℤ)] (p.2 : SL(2, ℤ))) τ'‖ₑ ^ 2) τ
  let ι : T → ℕ × S := fun v =>
    (Int.gcd v.1.1 v.1.2 - 1, ⟨h_step_hyp_46616 _ _ (hcop v.1 v.2), h_step_hyp_36822 _ _ _⟩)
  have hmul : ∀ v ∈ T, ((Int.gcd v.1 v.2 : ℤ) * (v.1 / Int.gcd v.1 v.2) = v.1) ∧
      ((Int.gcd v.1 v.2 : ℤ) * (v.2 / Int.gcd v.1 v.2) = v.2) := fun v _ =>
    ⟨Int.mul_ediv_cancel' (Int.gcd_dvd_left ..), Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)⟩
  have hι : Function.Injective ι := by
    rintro ⟨v, core_arithmetic_eq_lem_15176⟩ ⟨w, hw⟩ h
    simp only [ι, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hg, hγ⟩ := h
    have hg' : Int.gcd v.1 v.2 = Int.gcd w.1 w.2 := by
      have := h_lt_hyp_1018 v core_arithmetic_eq_lem_15176; have := h_lt_hyp_1018 w hw; omega
    have e0 := h_le_hyp_8336 _ _ (hcop v core_arithmetic_eq_lem_15176); have e1 := h_coeff_hyp_50 _ _ (hcop v core_arithmetic_eq_lem_15176)
    rw [hγ] at e0 e1
    rw [h_le_hyp_8336, hg'] at e0; rw [h_coeff_hyp_50, hg'] at e1
    ext
    · rw [← (hmul v core_arithmetic_eq_lem_15176).1, ← (hmul w hw).1, hg', e0]
    · rw [← (hmul v core_arithmetic_eq_lem_15176).2, ← (hmul w hw).2, hg', e1]
  have h_abs_hyp_36 : ∀ v : T, F (ι v) = x := by
    rintro ⟨v, core_arithmetic_eq_lem_15176⟩
    set γ := h_step_hyp_46616 _ _ (hcop v core_arithmetic_eq_lem_15176) with h_step_hyp_14522
    have h_eq_hyp_414 : ((ι ⟨v, core_arithmetic_eq_lem_15176⟩).2 : SL(2, ℤ)) = γ := rfl
    have h_eq_hyp_6550 : (ι ⟨v, core_arithmetic_eq_lem_15176⟩).1 = Int.gcd v.1 v.2 - 1 := rfl
    obtain ⟨⟨abs_sum_le_lem_246, h_val_ne_zero_hyp_4⟩, u, hu, hu0, hu1⟩ := hT v core_arithmetic_eq_lem_15176
    have hmem : γ * σ.out ∈ Gamma0 M := by
      refine matrix_linear_mem_of_coprime_lem_2 (g := Int.gcd v.1 v.2) hu ?_ ?_
      · rw [h_step_hyp_14522, h_le_hyp_8336, (hmul v core_arithmetic_eq_lem_15176).1]; exact hu0
      · rw [h_step_hyp_14522, h_coeff_hyp_50, (hmul v core_arithmetic_eq_lem_15176).2]; exact hu1
    have h_step_hyp_26852 : (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ :=
      (QuotientGroup.eq.2 (by rw [inv_inv]; exact hmem)).trans (QuotientGroup.out_eq' σ)
    have h_step_hyp_16958 : f ∣[(2 : ℤ)] γ = f ∣[(2 : ℤ)] (σ.out)⁻¹ := by
      conv_lhs => rw [show γ = γ * σ.out * (σ.out)⁻¹ by group]
      rw [SlashAction.slash_mul, hf _ hmem]
    have h_step_hyp_3412 : ((Int.gcd v.1 v.2 : ℕ) : ℝ) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ (γ • τ).im := by
      have hd : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
      have e1 : (v.1 : ℂ) = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * ((v.1 / (Int.gcd v.1 v.2 : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (hmul v core_arithmetic_eq_lem_15176).1.symm
      have e2 : (v.2 : ℂ) = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * ((v.2 / (Int.gcd v.1 v.2 : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (hmul v core_arithmetic_eq_lem_15176).2.symm
      have h_eq_hyp_6104 : (v.1 : ℂ) * τ + v.2 = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * UpperHalfPlane.denom γ τ := by
        rw [ModularGroup.denom_apply, h_step_hyp_14522, h_le_hyp_8336, h_coeff_hyp_50, e1, e2]
        ring
      rw [h_eq_hyp_6104, norm_mul, mul_pow, Complex.norm_natCast, ← Complex.normSq_eq_norm_sq] at h_val_ne_zero_hyp_4
      rw [ModularGroup.im_smul_eq_div_normSq,
        div_le_div_iff₀ (by have := h_lt_hyp_1018 v core_arithmetic_eq_lem_15176; positivity) (Complex.normSq_pos.2 hd)]
      linarith
    simp only [F]
    rw [h_eq_hyp_414, h_eq_hyp_6550, Set.indicator_of_mem, h_step_hyp_16958]
    refine ⟨h_step_hyp_26852, ?_⟩
    have h1 : ((Int.gcd v.1 v.2 - 1 : ℕ) : ℝ) + 1 = ((Int.gcd v.1 v.2 : ℕ) : ℝ) := by
      have := h_lt_hyp_1018 v core_arithmetic_eq_lem_15176
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [h1]; exact h_step_hyp_3412
  calc (M.totient * (2 * M) : ℝ≥0∞) * x ≤ (T.card : ℝ≥0∞) * x := by
        gcongr; exact_mod_cast hTcard
    _ = ∑' v : T, F (ι v) := by
        rw [tsum_fintype, Finset.sum_congr rfl fun v _ => h_abs_hyp_36 v]; simp
    _ ≤ ∑' p, F p := ENNReal.tsum_comp_le_tsum_of_injective hι F

end Corollaries
