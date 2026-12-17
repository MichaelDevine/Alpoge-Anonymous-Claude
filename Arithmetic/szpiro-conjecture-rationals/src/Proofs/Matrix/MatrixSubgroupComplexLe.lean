module
public import Proofs.Matrix.MatrixZmodMem
public import Proofs.ZMod.ZmodFinsetCardLe2
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace AuxNs3019

open Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem subgroup_norm_le_of_complex_lem {M : ℕ} (hM : 1 ≤ M) (f : ℍ → ℂ)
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
  obtain ⟨T, hTcard, hT⟩ := finset_card_le_lem_27 (n := 2 * M) hM hcd
    (fun v => v ≠ 0 ∧ ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im)
    (fun c d => by
      obtain ⟨s, hs, aux_sym_4750⟩ := hτ c d
      exact ⟨s, hs, fun v aux_sym_6589 => by
        obtain ⟨h0, h1, h2, h3⟩ := aux_sym_4750 v aux_sym_6589
        exact ⟨⟨h0, h3⟩, h1, h2⟩⟩)
  choose h_step_41188 h_step_32501 h_step_29846 h_step_33313 using hS
  have h_step_25605 : ∀ v ∈ T, 0 < Int.gcd v.1 v.2 := by
    intro v aux_sym_6589
    rw [Int.gcd_pos_iff]
    by_contra h
    push Not at h
    exact (hT v aux_sym_6589).1.1 (Prod.ext h.1 h.2)
  have hcop : ∀ v ∈ T, IsCoprime (v.1 / Int.gcd v.1 v.2) (v.2 / Int.gcd v.1 v.2) := fun v aux_sym_6589 =>
    Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd (h_step_25605 v aux_sym_6589))
  let F : ℕ × S → ℝ≥0∞ := fun p => {τ' : ℍ | (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
      ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ').im}.indicator
        (fun τ' => ‖(f ∣[(2 : ℤ)] (p.2 : SL(2, ℤ))) τ'‖ₑ ^ 2) τ
  let ι : T → ℕ × S := fun v =>
    (Int.gcd v.1.1 v.1.2 - 1, ⟨h_step_41188 _ _ (hcop v.1 v.2), h_step_32501 _ _ _⟩)
  have hmul : ∀ v ∈ T, ((Int.gcd v.1 v.2 : ℤ) * (v.1 / Int.gcd v.1 v.2) = v.1) ∧
      ((Int.gcd v.1 v.2 : ℤ) * (v.2 / Int.gcd v.1 v.2) = v.2) := fun v _ =>
    ⟨Int.mul_ediv_cancel' (Int.gcd_dvd_left ..), Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)⟩
  have hι : Function.Injective ι := by
    rintro ⟨v, aux_sym_6589⟩ ⟨w, hw⟩ h
    simp only [ι, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hg, hγ⟩ := h
    have hg' : Int.gcd v.1 v.2 = Int.gcd w.1 w.2 := by
      have := h_step_25605 v aux_sym_6589; have := h_step_25605 w hw; omega
    have e0 := h_step_29846 _ _ (hcop v aux_sym_6589); have e1 := h_step_33313 _ _ (hcop v aux_sym_6589)
    rw [hγ] at e0 e1
    rw [h_step_29846, hg'] at e0; rw [h_step_33313, hg'] at e1
    ext
    · rw [← (hmul v aux_sym_6589).1, ← (hmul w hw).1, hg', e0]
    · rw [← (hmul v aux_sym_6589).2, ← (hmul w hw).2, hg', e1]
  have h_step_12338 : ∀ v : T, F (ι v) = x := by
    rintro ⟨v, aux_sym_6589⟩
    set γ := h_step_41188 _ _ (hcop v aux_sym_6589) with h_step_12806
    have h_step_2655 : ((ι ⟨v, aux_sym_6589⟩).2 : SL(2, ℤ)) = γ := rfl
    have h_step_37648 : (ι ⟨v, aux_sym_6589⟩).1 = Int.gcd v.1 v.2 - 1 := rfl
    obtain ⟨⟨aux_sym_10642, h_step_4463⟩, u, hu, hu0, hu1⟩ := hT v aux_sym_6589
    have hmem : γ * σ.out ∈ Gamma0 M := by
      refine aux_mem_lem_528 (g := Int.gcd v.1 v.2) hu ?_ ?_
      · rw [h_step_12806, h_step_29846, (hmul v aux_sym_6589).1]; exact hu0
      · rw [h_step_12806, h_step_33313, (hmul v aux_sym_6589).2]; exact hu1
    have h_step_23741 : (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ :=
      (QuotientGroup.eq.2 (by rw [inv_inv]; exact hmem)).trans (QuotientGroup.out_eq' σ)
    have h_step_14951 : f ∣[(2 : ℤ)] γ = f ∣[(2 : ℤ)] (σ.out)⁻¹ := by
      conv_lhs => rw [show γ = γ * σ.out * (σ.out)⁻¹ by group]
      rw [SlashAction.slash_mul, hf _ hmem]
    have h_step_2978 : ((Int.gcd v.1 v.2 : ℕ) : ℝ) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ (γ • τ).im := by
      have hd : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
      have e1 : (v.1 : ℂ) = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * ((v.1 / (Int.gcd v.1 v.2 : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (hmul v aux_sym_6589).1.symm
      have e2 : (v.2 : ℂ) = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * ((v.2 / (Int.gcd v.1 v.2 : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (hmul v aux_sym_6589).2.symm
      have h_step_35170 : (v.1 : ℂ) * τ + v.2 = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * UpperHalfPlane.denom γ τ := by
        rw [ModularGroup.denom_apply, h_step_12806, h_step_29846, h_step_33313, e1, e2]
        ring
      rw [h_step_35170, norm_mul, mul_pow, Complex.norm_natCast, ← Complex.normSq_eq_norm_sq] at h_step_4463
      rw [ModularGroup.im_smul_eq_div_normSq,
        div_le_div_iff₀ (by have := h_step_25605 v aux_sym_6589; positivity) (Complex.normSq_pos.2 hd)]
      linarith
    simp only [F]
    rw [h_step_2655, h_step_37648, Set.indicator_of_mem, h_step_14951]
    refine ⟨h_step_23741, ?_⟩
    have h1 : ((Int.gcd v.1 v.2 - 1 : ℕ) : ℝ) + 1 = ((Int.gcd v.1 v.2 : ℕ) : ℝ) := by
      have := h_step_25605 v aux_sym_6589
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [h1]; exact h_step_2978
  calc (M.totient * (2 * M) : ℝ≥0∞) * x ≤ (T.card : ℝ≥0∞) * x := by
        gcongr; exact_mod_cast hTcard
    _ = ∑' v : T, F (ι v) := by
        rw [tsum_fintype, Finset.sum_congr rfl fun v _ => h_step_12338 v]; simp
    _ ≤ ∑' p, F p := ENNReal.tsum_comp_le_tsum_of_injective hι F

end AuxNs3019
