module

public import Mathlib

@[expose] public section

open UniqueFactorizationMonoid

namespace aux_sym_4249

def auxDef_10754 (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

structure AuxNs5240 (N : ℕ) where
  p : ℕ
  hp : p ≤ N
  h : ℕ
  table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType

noncomputable def AuxNs5240.aux_sym_42 {N : ℕ} (t : AuxNs5240 N) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ h_step_53578, ∑ i₂₃, ∑ h_step_4570, ∑ h_step_28136, (t.table 0 (x 0) h_step_53578 h_step_4570 : ℝ) * (t.table 1 (x 1) h_step_53578 h_step_28136 : ℝ) *
    (t.table 2 (x 2) i₂₃ h_step_28136 : ℝ) * (t.table 3 (x 3) i₂₃ h_step_4570 : ℝ)) / 2 ^ t.h

def AuxNs5306 (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → AuxNs5240 N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,
    |θ * auxDef_10754 N x - ∑ j, (t j).aux_sym_42 x - Z x| ≤ acc

def AuxNs665 : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ AuxNs5306 N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))

def AuxNs5991 : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ AuxNs5306 N J (1 / 2) (1 / 2 ^ (C * N))

theorem AuxNs5306.aux_lem_25824 {N J : ℕ} {θ acc : ℝ} (k : ℕ) (H : AuxNs5306 N J θ acc) :
    AuxNs5306 N J (2 ^ k * θ) (2 ^ k * acc) := by
  classical
  obtain ⟨t, Z, aux_sym_5944⟩ := H
  let S : Fin J → (Fin 4 → Fin (2 ^ N)) → ℤ := fun j x => ∑ a, ∑ b, ∑ c, ∑ d,
    ((t j).table 0 (x 0) a c : ℤ) * (t j).table 1 (x 1) a d * (t j).table 2 (x 2) b d *
      (t j).table 3 (x 3) b c
  let t' : Fin J → AuxNs5240 N := fun j =>
    if k ≤ (t j).h then { t j with h := (t j).h - k } else { t j with table := fun _ _ _ _ => 0 }
  let W : Fin J → (Fin 4 → Fin (2 ^ N)) → ℤ := fun j x =>
    if k ≤ (t j).h then 0 else S j x * 2 ^ (k - (t j).h)
  have key : ∀ j x, (t' j).aux_sym_42 x + W j x = 2 ^ k * (t j).aux_sym_42 x := by
    intro j x
    by_cases hk : k ≤ (t j).h
    · rw [show t' j = { t j with h := (t j).h - k } from if_pos hk]
      simp only [W, if_pos hk, AuxNs5240.aux_sym_42, Int.cast_zero, add_zero]
      rw [pow_sub₀ _ two_ne_zero hk]
      field_simp
    · rw [show t' j = { t j with table := fun _ _ _ _ => 0 } from if_neg hk]
      simp only [W, if_neg hk, AuxNs5240.aux_sym_42, S]
      push_cast [SignType.intCast_cast]
      rw [pow_sub₀ _ two_ne_zero (by omega)]
      field_simp
      simp
  refine ⟨t', fun x => 2 ^ k * Z x + ∑ j, W j x, fun x => ?_⟩
  have hs : ∑ j, (t' j).aux_sym_42 x + ∑ j, (W j x : ℝ) = 2 ^ k * ∑ j, (t j).aux_sym_42 x := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => key j x
  have e : 2 ^ k * θ * auxDef_10754 N x - ∑ j, (t' j).aux_sym_42 x - ((2 ^ k * Z x + ∑ j, W j x : ℤ) : ℝ)
      = 2 ^ k * (θ * auxDef_10754 N x - ∑ j, (t j).aux_sym_42 x - Z x) := by
    push_cast; linear_combination (-1 : ℝ) * hs
  rw [e, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (aux_sym_5944 x) (by positivity)

theorem AuxNs5306.mono {N J : ℕ} {θ acc acc' : ℝ} (h : acc ≤ acc')
    (H : AuxNs5306 N J θ acc) : AuxNs5306 N J θ acc' :=
  let ⟨t, Z, aux_sym_5944⟩ := H; ⟨t, Z, fun x => (aux_sym_5944 x).trans h⟩

theorem AuxNs5991.aux_lem_560 (H : AuxNs5991) : AuxNs665 := by
  obtain ⟨δ, C, hδ, hN⟩ := H
  refine ⟨δ, C + 1, hδ, (hN.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_⟩
  rintro N ⟨hN, h1⟩ J aux_sym_5952 hR
  set m := (C + 1) * N - 1
  have hM : (C + 1) * N = m + 1 := (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos C) h1)).symm
  have e : (2 : ℝ) ^ m * (1 / 2 ^ ((C + 1) * N)) = 1 / 2 := by rw [hM, pow_succ]; field_simp
  refine hN J aux_sym_5952 (e ▸ (hR.aux_lem_25824 m).mono ?_)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

end aux_sym_4249
