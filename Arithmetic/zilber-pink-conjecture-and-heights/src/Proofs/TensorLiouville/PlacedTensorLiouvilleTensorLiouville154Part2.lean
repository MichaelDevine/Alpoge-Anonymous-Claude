module

public import Mathlib

@[expose] public section

open UniqueFactorizationMonoid

namespace PlacedTensorLiouville

def tensorLiouvilleDef_154 (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

structure TensorLiouvilleNs158 (N : ℕ) where
  p : ℕ
  hp : p ≤ N
  h : ℕ
  table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType

noncomputable def TensorLiouvilleNs158.value_2 {N : ℕ} (t : TensorLiouvilleNs158 N) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ h_ne_hyp_432, ∑ i₂₃, ∑ h_step_hyp_5196, ∑ h_step_hyp_31908, (t.table 0 (x 0) h_ne_hyp_432 h_step_hyp_5196 : ℝ) * (t.table 1 (x 1) h_ne_hyp_432 h_step_hyp_31908 : ℝ) *
    (t.table 2 (x 2) i₂₃ h_step_hyp_31908 : ℝ) * (t.table 3 (x 3) i₂₃ h_step_hyp_5196 : ℝ)) / 2 ^ t.h

def TensorLiouvilleNs160 (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → TensorLiouvilleNs158 N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,
    |θ * tensorLiouvilleDef_154 N x - ∑ j, (t j).value_2 x - Z x| ≤ acc

def FourPlaquetteInapproximable : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ TensorLiouvilleNs160 N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))

def TensorLiouvilleNs182 : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ TensorLiouvilleNs160 N J (1 / 2) (1 / 2 ^ (C * N))

theorem TensorLiouvilleNs160.tensor_liouville_prop_lem_190 {N J : ℕ} {θ acc : ℝ} (k : ℕ) (H : TensorLiouvilleNs160 N J θ acc) :
    TensorLiouvilleNs160 N J (2 ^ k * θ) (2 ^ k * acc) := by
  classical
  obtain ⟨t, Z, IsConvexMeasureExistsPred82⟩ := H
  let S : Fin J → (Fin 4 → Fin (2 ^ N)) → ℤ := fun j x => ∑ a, ∑ b, ∑ c, ∑ d,
    ((t j).table 0 (x 0) a c : ℤ) * (t j).table 1 (x 1) a d * (t j).table 2 (x 2) b d *
      (t j).table 3 (x 3) b c
  let t' : Fin J → TensorLiouvilleNs158 N := fun j =>
    if k ≤ (t j).h then { t j with h := (t j).h - k } else { t j with table := fun _ _ _ _ => 0 }
  let W : Fin J → (Fin 4 → Fin (2 ^ N)) → ℤ := fun j x =>
    if k ≤ (t j).h then 0 else S j x * 2 ^ (k - (t j).h)
  have key : ∀ j x, (t' j).value_2 x + W j x = 2 ^ k * (t j).value_2 x := by
    intro j x
    by_cases hk : k ≤ (t j).h
    · rw [show t' j = { t j with h := (t j).h - k } from if_pos hk]
      simp only [W, if_pos hk, TensorLiouvilleNs158.value_2, Int.cast_zero, add_zero]
      rw [pow_sub₀ _ two_ne_zero hk]
      field_simp
    · rw [show t' j = { t j with table := fun _ _ _ _ => 0 } from if_neg hk]
      simp only [W, if_neg hk, TensorLiouvilleNs158.value_2, S]
      push_cast [SignType.intCast_cast]
      rw [pow_sub₀ _ two_ne_zero (by omega)]
      field_simp
      simp
  refine ⟨t', fun x => 2 ^ k * Z x + ∑ j, W j x, fun x => ?_⟩
  have hs : ∑ j, (t' j).value_2 x + ∑ j, (W j x : ℝ) = 2 ^ k * ∑ j, (t j).value_2 x := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => key j x
  have e : 2 ^ k * θ * tensorLiouvilleDef_154 N x - ∑ j, (t' j).value_2 x - ((2 ^ k * Z x + ∑ j, W j x : ℤ) : ℝ)
      = 2 ^ k * (θ * tensorLiouvilleDef_154 N x - ∑ j, (t j).value_2 x - Z x) := by
    push_cast; linear_combination (-1 : ℝ) * hs
  rw [e, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (IsConvexMeasureExistsPred82 x) (by positivity)

theorem TensorLiouvilleNs160.mono {N J : ℕ} {θ acc acc' : ℝ} (h : acc ≤ acc')
    (H : TensorLiouvilleNs160 N J θ acc) : TensorLiouvilleNs160 N J θ acc' :=
  let ⟨t, Z, IsConvexMeasureExistsPred82⟩ := H; ⟨t, Z, fun x => (IsConvexMeasureExistsPred82 x).trans h⟩

theorem TensorLiouvilleNs182.tensor_liouville_eq_lem_20 (H : TensorLiouvilleNs182) : FourPlaquetteInapproximable := by
  obtain ⟨δ, C, hδ, hN⟩ := H
  refine ⟨δ, C + 1, hδ, (hN.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_⟩
  rintro N ⟨hN, h1⟩ J matrix_eq_zero_lem_168 hR
  set m := (C + 1) * N - 1
  have hM : (C + 1) * N = m + 1 := (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos C) h1)).symm
  have e : (2 : ℝ) ^ m * (1 / 2 ^ ((C + 1) * N)) = 1 / 2 := by rw [hM, pow_succ]; field_simp
  refine hN J matrix_eq_zero_lem_168 (e ▸ (hR.tensor_liouville_prop_lem_190 m).mono ?_)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

end PlacedTensorLiouville
