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
  obtain ⟨t, Z, aux_sym_5944⟩ := H
  have hint : ∀ (s : AuxNs5240 N) x, ∃ n : ℤ, s.aux_sym_42 x = n / 2 ^ s.h := fun s x =>
    ⟨∑ h_step_53578, ∑ i₂₃, ∑ h_step_4570, ∑ h_step_28136, (s.table 0 (x 0) h_step_53578 h_step_4570 : ℤ) * (s.table 1 (x 1) h_step_53578 h_step_28136 : ℤ) *
      (s.table 2 (x 2) i₂₃ h_step_28136 : ℤ) * (s.table 3 (x 3) i₂₃ h_step_4570 : ℤ), by simp [AuxNs5240.aux_sym_42]⟩
  let t' : Fin J → AuxNs5240 N := fun j => { t j with h := (t j).h - k }
  have hdiff : ∀ j x, ∃ n : ℤ, 2 ^ k * (t j).aux_sym_42 x = (t' j).aux_sym_42 x + n := by
    intro j x
    obtain ⟨n, hn⟩ := hint (t j) x
    have hn' : (t' j).aux_sym_42 x = n / 2 ^ ((t j).h - k) := by
      have : (t j).aux_sym_42 x * 2 ^ (t j).h = n := by rw [hn]; field_simp
      rw [← this]; simp [AuxNs5240.aux_sym_42, t']
    rcases le_total k (t j).h with hk | hk
    · refine ⟨0, ?_⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hn', hn, hd, Nat.add_sub_cancel_left, pow_add]; field_simp; simp
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      refine ⟨(2 ^ d - 1) * n, ?_⟩
      rw [hn', hn, Nat.sub_eq_zero_of_le hk, hd, pow_add]; push_cast; field_simp; ring
  choose n hn using hdiff
  refine ⟨t', fun x => 2 ^ k * Z x + ∑ j, n j x, fun x => ?_⟩
  have : 2 ^ k * θ * auxDef_10754 N x - ∑ j, (t' j).aux_sym_42 x - ((2 ^ k * Z x + ∑ j, n j x : ℤ) : ℝ)
      = 2 ^ k * (θ * auxDef_10754 N x - ∑ j, (t j).aux_sym_42 x - Z x) := by
    rw [mul_sub, mul_sub, Finset.mul_sum]; simp only [hn, Finset.sum_add_distrib]; push_cast; ring
  rw [this, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (aux_sym_5944 x) (by positivity)

theorem AuxNs5306.mono {N J : ℕ} {θ acc acc' : ℝ} (h : acc ≤ acc') (H : AuxNs5306 N J θ acc) :
    AuxNs5306 N J θ acc' :=
  let ⟨t, Z, aux_sym_5944⟩ := H; ⟨t, Z, fun x => (aux_sym_5944 x).trans h⟩

theorem AuxNs5991.aux_lem_560 (H : AuxNs5991) : AuxNs665 := by
  obtain ⟨δ, C, hδ, H⟩ := H
  refine ⟨δ, C + 1, hδ, (H.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_⟩
  rintro N ⟨hN, h1⟩ J aux_sym_5952 hI
  obtain ⟨k, hk⟩ : ∃ k, (C + 1) * N = k + 1 := ⟨(C + 1) * N - 1, by have : 1 ≤ (C + 1) * N := Nat.mul_pos (by omega) h1; omega⟩
  have h2 := hI.aux_lem_25824 k
  have e1 : (2 : ℝ) ^ k * (1 / 2 ^ ((C + 1) * N)) = 1 / 2 := by rw [hk, pow_succ]; field_simp
  rw [e1] at h2
  refine hN J aux_sym_5952 (h2.mono ?_)
  have e2 : 2 * (C + 1) * N = k + (C * N + (N + 1)) := by nlinarith
  rw [e2, pow_add, pow_add]
  have : (1 : ℝ) ≤ 2 ^ (N + 1) := one_le_pow₀ (by norm_num)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < 2 ^ k * 2 ^ (C * N) by positivity]

end aux_sym_4249
