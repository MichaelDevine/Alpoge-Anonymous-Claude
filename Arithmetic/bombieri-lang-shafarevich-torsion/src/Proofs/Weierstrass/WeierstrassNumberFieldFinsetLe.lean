module

public import Proofs.NumberField.NumberFieldComputableCard

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

private lemma aux_le_lem_5983 (x k : ℤ) : 1 ≤ prodDef_40 x k := by
  unfold prodDef_40
  apply Nat.succ_le_of_lt
  refine Finset.prod_pos fun p hp => ?_
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

private lemma le_of_weierstrass_lem_27 (W : WeierstrassCurve ℤ) {a b : ℝ} (hab : a ≤ b) :
    (aux_sym_5228 W : ℝ) ^ a ≤ (aux_sym_5228 W : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast aux_le_lem_5983 W.c₄ W.Δ) hab

private lemma le_of_weierstrass_number_field_lem_4 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) :
    0 ≤ logTameCond_2 W :=
  div_nonneg (finsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (Nat.cast_nonneg _)

private lemma aux_le_lem_1981 {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, 1 / ((m : ℝ) + 1) ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  exact ⟨m, hm.le⟩

theorem aux_lem_16830 : auxDef_11154 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := aux_le_lem_1981 hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (le_of_weierstrass_lem_27 W (by linarith))
      (Nat.cast_nonneg _)
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := aux_le_lem_1981 hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (le_of_weierstrass_lem_27 W (by linarith))
      (Nat.cast_nonneg _)
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := aux_le_lem_1981 hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg _)) le_rfl
  · intro A h δ hδ d
    obtain ⟨m, hm⟩ := aux_le_lem_1981 hδ
    refine ⟨A d m, fun F _ _ hd W hΔ => (h d m F hd W hΔ).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (le_of_weierstrass_number_field_lem_4 W)) le_rfl
  · intro A h δ hδ d
    obtain ⟨m, hm⟩ := aux_le_lem_1981 hδ
    refine ⟨A d m, fun F _ _ hd W hΔ => (h d m F hd W hΔ).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (le_of_weierstrass_number_field_lem_4 W)) le_rfl

end AuxNs3019
