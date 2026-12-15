module

public import Proofs.ConvexMeasure.ConductorCountNcardAbsLe

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 Finset

private theorem sum_mem_lem_1610 {f : ℕ → ℝ} {d K : ℕ} (hd : 0 < d)
    (hf : ∀ x, ¬ d ∣ x → f x = 0) : ∑ x ∈ range (d * K), f x = ∑ y ∈ range K, f (d * y) := by
  rw [← sum_image fun y _ y' _ h => Nat.eq_of_mul_eq_mul_left hd h]
  symm
  apply sum_subset
  · intro x hx
    simp only [mem_image, mem_range] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact Nat.mul_lt_mul_of_pos_left hy hd
  · intro x hx hx'
    refine hf x fun ⟨y, hy⟩ => hx' ?_
    subst hy
    simp only [mem_range] at hx
    exact mem_image.2 ⟨y, mem_range.2 (Nat.lt_of_mul_lt_mul_left hx), rfl⟩

private theorem core_arithmetic_iff_lem_212 {p : ℕ} (hp : p ≠ 0) (n : ℕ) (a b : ℤ) :
    IsAbsDvdPred p n ((p : ℤ) ^ 2 * a) ((p : ℤ) ^ 3 * b) ↔ IsWittSubspaceDvdPred4 p n a b := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  have hdisc : wittSubspaceDef_222 ((p : ℤ) ^ 2 * a) ((p : ℤ) ^ 3 * b) = (p : ℤ) ^ 6 * wittSubspaceDef_222 a b := by
    simp only [wittSubspaceDef_222]; ring
  rw [IsAbsDvdPred, IsWittSubspaceDvdPred4, hdisc, pow_add, mul_comm ((p : ℤ) ^ n),
    mul_dvd_mul_iff_left (pow_ne_zero 6 hp'), show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * p by ring,
    mul_dvd_mul_iff_left (pow_ne_zero 2 hp')]
  simp

private theorem core_arithmetic_eq_lem_8758 (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IsWittSubspaceEqPred346 (p ^ n) fun A B => wittSubspaceDef_934 (IsWittSubspaceDvdPred4 p n A B) := by
  intro A B A' B' hA hB
  have hdvd : (p : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by
    push_cast; exact dvd_pow_self _ (by omega)
  have hD : wittSubspaceDef_222 A B ≡ wittSubspaceDef_222 A' B' [ZMOD (p ^ n : ℕ)] := by
    unfold wittSubspaceDef_222; gcongr
  have hA' : A ≡ A' [ZMOD p] := hA.of_dvd hdvd
  push_cast at hD
  rw [Int.ModEq] at hA' hD
  simp only [IsWittSubspaceDvdPred4, Int.dvd_iff_emod_eq_zero, hA', hD]

theorem core_arithmetic_exists_lem_788 : IsConvexMeasureEqPred180 := by
  intro hsum h_step_hyp_9356 p hp prop_fld_1748 n M hn hM
  obtain ⟨k, rfl⟩ : ∃ k, M = n + 6 + k := ⟨M - (n + 6), by omega⟩
  have hp0 : 0 < p := hp.pos
  set φ : ℤ → ℤ → ℝ := fun A B => wittSubspaceDef_934 (IsWittSubspaceDvdPred4 p n A B) with hφ
  have h_eq_hyp_2502 : ∑ a ∈ range (p ^ (n + 6 + k)), ∑ b ∈ range (p ^ (n + 6 + k)),
      wittSubspaceDef_934 (IsAbsDvdPred p n a b) =
      ∑ a ∈ range (p ^ n * p ^ (k + 4)), ∑ b ∈ range (p ^ n * p ^ (k + 3)), φ a b := by
    rw [show p ^ (n + 6 + k) = p ^ 2 * (p ^ n * p ^ (k + 4)) by ring,
      sum_mem_lem_1610 (pow_pos hp0 2)]
    · refine sum_congr rfl fun a _ => ?_
      rw [show p ^ 2 * (p ^ n * p ^ (k + 4)) = p ^ 3 * (p ^ n * p ^ (k + 3)) by ring,
        sum_mem_lem_1610 (pow_pos hp0 3)]
      · refine sum_congr rfl fun b _ => ?_
        push_cast
        rw [hφ, core_arithmetic_iff_lem_212 hp.ne_zero]
      · intro b hb
        simp only [wittSubspaceDef_934, ite_eq_right_iff, one_ne_zero, imp_false]
        rintro ⟨-, -, h, -⟩
        exact hb (by exact_mod_cast h)
    · intro a ha
      refine sum_eq_zero fun b _ => ?_
      simp only [wittSubspaceDef_934, ite_eq_right_iff, one_ne_zero, imp_false]
      rintro ⟨h, -⟩
      exact ha (by exact_mod_cast h)
  have hper := hsum (p ^ n) (p ^ (k + 4)) (p ^ (k + 3)) φ (core_arithmetic_eq_lem_8758 p hn)
  have hbase := h_step_hyp_9356 p hp prop_fld_1748 n n hn le_rfl
  rw [sumDef_338] at hbase ⊢
  rw [h_eq_hyp_2502, hper]
  simp only [hφ]
  have h_eq_hyp_7056 : (0 : ℝ) < p := by exact_mod_cast hp0
  rw [div_eq_div_iff (by positivity) (by positivity)] at hbase
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast at hbase ⊢
  linear_combination (p : ℝ) ^ (k + 4) * p ^ (k + 3) * p ^ 5 * hbase

end Corollaries.ConductorCount
