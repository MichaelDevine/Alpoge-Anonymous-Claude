module

public import Mathlib

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs1028.AuxNs6862

theorem log_le_lem_324 {P : ℕ} (hP : P.Prime) : (1 / 2 : ℝ) ≤ Real.log P := by
  have h2 : Real.log 2 ≤ Real.log P := Real.log_le_log two_pos (by exact_mod_cast hP.two_le)
  linarith [Real.log_two_gt_d9]

theorem card_le_of_prime_log_lem (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime) (f : ℕ → ℝ) (h0 : ∀ P ∈ S, 0 ≤ f P) {T ε : ℝ}
    (hε : 0 < ε) (h : ∑ P ∈ S, f P * Real.log P ≤ T) : ((S.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  have aux_sym_8976 : ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤
      ∑ P ∈ S.filter fun P => ε < f P, f P * Real.log P := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun P hP => ?_
    obtain ⟨h_step_32314, hf⟩ := mem_filter.1 hP
    exact mul_le_mul hf.le (log_le_lem_324 (hS P h_step_32314)) (by norm_num) (h0 P h_step_32314)
  have hsub : ∑ P ∈ S.filter fun P => ε < f P, f P * Real.log P ≤ ∑ P ∈ S, f P * Real.log P :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun P hP _ =>
      mul_nonneg (h0 P hP) (Real.log_natCast_nonneg P)
  rw [le_div_iff₀ hε]
  linarith

theorem card_le_lem_128 {u : ℤ} (h0 : u ≠ 0) {T : ℝ} (hu : (|u| : ℝ) ≤ Real.exp T) :
    (u.natAbs.primeFactors.card : ℝ) ≤ 2 * T := by
  have hpos : 0 < u.natAbs := Int.natAbs_pos.2 h0
  have aux_sym_8200 : ((∏ P ∈ u.natAbs.primeFactors, P : ℕ) : ℝ) ≤ Real.exp T := by
    refine le_trans (Nat.cast_le.2 (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd _))) ?_
    rwa [Nat.cast_natAbs, Int.cast_abs]
  have aux_sym_8036 : ∀ P ∈ u.natAbs.primeFactors, (P : ℝ) ≠ 0 := fun P hP => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hP).ne_zero
  have aux_sym_5417 : ∑ P ∈ u.natAbs.primeFactors, Real.log P ≤ T := by
    rw [← Real.log_prod aux_sym_8036, Real.log_le_iff_le_exp (lt_of_le_of_ne (by positivity) (prod_ne_zero_iff.2 aux_sym_8036).symm)]
    rwa [Nat.cast_prod] at aux_sym_8200
  have hcard := card_nsmul_le_sum u.natAbs.primeFactors (fun P => Real.log P) (1 / 2)
    fun P hP => log_le_lem_324 (Nat.prime_of_mem_primeFactors hP)
  rw [nsmul_eq_mul] at hcard
  linarith

theorem aux_lem_31066 {α : Type*} [DecidableEq α] (f : α → ℝ) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (S : Finset α)
    (hf : ∀ a ∈ S, f a ≤ L) (hS : T ≤ ∑ a ∈ S, f a) : ∃ B ⊆ S, T - L ≤ ∑ a ∈ B, f a ∧ ∑ a ∈ B, f a ≤ T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp at hS ⊢; exact ⟨by linarith, hT⟩⟩
  | insert a S ha ih =>
    by_cases h : T ≤ ∑ b ∈ S, f b
    · obtain ⟨B, hB, h_step_42243⟩ := ih (fun b hb => hf b (mem_insert_of_mem hb)) h
      exact ⟨B, hB.trans (subset_insert _ _), h_step_42243⟩
    · rw [sum_insert ha] at hS
      exact ⟨S, subset_insert _ _, by linarith [hf a (mem_insert_self _ _)], (not_le.1 h).le⟩

theorem finset_card_eq_lem_34 {α : Type*} [DecidableEq α] (S : Finset α) {m k : ℕ} (h : m * k ≤ S.card) :
    ∃ Q : Fin m → Finset α, (∀ b, Q b ⊆ S) ∧ (Pairwise fun b b' => Disjoint (Q b) (Q b')) ∧ ∀ b, (Q b).card = k := by
  obtain ⟨e⟩ : Nonempty (Fin m × Fin k ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  have hinj : Function.Injective fun p => (e p : α) := Subtype.val_injective.comp e.injective
  refine ⟨fun b => univ.image fun j => (e (b, j) : α), fun b a ha => ?_, fun b b' aux_sym_8036 => ?_, fun b => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    exact (e (b, j)).2
  · refine disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j', -, hj⟩ := mem_image.1 ha'
    exact aux_sym_8036 (congrArg Prod.fst (hinj hj)).symm
  · rw [card_image_of_injective _ fun j j' hj => (Prod.ext_iff.1 (hinj hj)).2]
    simp

theorem log_finset_le_of_prime_lem_5 (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (aux_sym_5417 : ∀ P ∈ S, Real.log P ≤ L) (m : ℕ) (hcard : m * (2 * T + 1) ≤ S.card) :
    ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      ∀ b, T - L ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ T := by
  have hk : m * ⌈2 * T⌉₊ ≤ S.card := by
    have : ((m * ⌈2 * T⌉₊ : ℕ) : ℝ) ≤ m * (2 * T + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by linarith)).le (Nat.cast_nonneg _)
    exact_mod_cast this.trans hcard
  obtain ⟨Q, h_step_22712, hdisj, hQ⟩ := finset_card_eq_lem_34 S hk
  have h_step_42243 : ∀ b, T ≤ ∑ P ∈ Q b, Real.log P := fun b => by
    have h1 := card_nsmul_le_sum (Q b) (fun P => Real.log P) (1 / 2) fun P hP => log_le_lem_324 (hS P (h_step_22712 b hP))
    rw [hQ b, nsmul_eq_mul] at h1
    linarith [Nat.le_ceil (2 * T)]
  choose B h_step_50631 hB using fun b =>
    aux_lem_31066 (fun P : ℕ => Real.log P) hT hL (Q b) (fun P hP => aux_sym_5417 P (h_step_22712 b hP)) (h_step_42243 b)
  refine ⟨B, fun b => (h_step_50631 b).trans (h_step_22712 b), fun b b' aux_sym_8036 => (hdisj aux_sym_8036).mono (h_step_50631 b) (h_step_50631 b'), fun b => ?_⟩
  rw [Nat.cast_prod, Real.log_prod fun P hP => by exact_mod_cast (hS P (h_step_22712 b (h_step_50631 b hP))).ne_zero]
  exact hB b

end aux_sym_4249.AuxNs1028.AuxNs6862
