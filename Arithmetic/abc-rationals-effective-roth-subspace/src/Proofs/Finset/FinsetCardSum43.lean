module

public import Proofs.Finset.FinsetCardCoeffEq

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs1523
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section

section
variable {k k' : ℤ} {a b : ℚ} {ι : Type}

lemma aux_lem_25278 (h : auxDef_2583 k a) (hk : k' ≤ k) : auxDef_2583 k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2 ^ n * z, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩

lemma aux_lem_25686 : auxDef_2583 k 0 := ⟨0, by simp⟩

lemma aux_lem_10916 (h : auxDef_2583 k a) (h' : auxDef_2583 k b) : auxDef_2583 k (a + b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z + z', by push_cast; ring⟩

lemma aux_lem_24029 (h : auxDef_2583 k a) (h' : auxDef_2583 k b) : auxDef_2583 k (a - b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z - z', by push_cast; ring⟩

lemma aux_lem_18357 (h : auxDef_2583 k a) (h' : auxDef_2583 k' b) : auxDef_2583 (k + k') (a * b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z * z', by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

lemma aux_lem_5929 (p : Prop) : auxDef_2583 0 (aux_sym_294 p) := by
  by_cases hp : p
  exacts [⟨1, by simp [hp]⟩, ⟨0, by simp [hp]⟩]

lemma sum_mem_of_finset_lem_16 {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, auxDef_2583 k (f j)) : auxDef_2583 k (∑ j ∈ s, f j) :=
  sum_induction _ _ (fun _ _ => aux_lem_10916) aux_lem_25686 h

lemma sum_prod_mem_of_finset_lem_14 (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, auxDef_2583 (k j) (f j)) :
    auxDef_2583 (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj]; exact aux_lem_18357 (h j) ih
end

lemma aux_eq_lem_2944 (p : Prop) : ev (aux_sym_294 p) = aux_sym_294 p := by
  by_cases hp : p
  · simpa [hp] using aux_eq_lem_15197 1
  · simpa [hp] using aux_eq_lem_15197 0

lemma prod_eq_lem_50 {ι : Type} (s : Finset ι) (f : ι → aux_sym_7418) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using aux_eq_lem_15197 1
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, aux_sym_3137, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sum_eq_lem_23 {K : Type} [AddCommMonoid K] (f : optionDef_97 → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma sum_prod_eq_lem_14 (w : (U → Bool) → ℚ) (g : U → optionDef_97 → ℚ) :
    ∑ st : U → optionDef_97, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have hfac : ∀ (u : U) (v : Bool), cond v (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ t, aux_sym_294 (v = decide (t = some false)) * g u t := fun u v => by
    rw [sum_eq_lem_23, sum_eq_lem_23]
    cases v
    · simp [← add_assoc]
    · simp
  simp only [hfac, ← sum_prod_eq_lem_34, prod_mul_distrib, prod_eq_lem_128, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (w _), sum_eq_lem_921]

lemma card_sum_le_lem_70 {e : ℕ} (g : U → optionDef_97 → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → optionDef_97, aux_sym_294 (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have he : (1 : ℚ) / 2 ^ e ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have hS := sum_prod_eq_lem_14 (fun S => aux_sym_294 (σ < #{u | S u = true})) g
  simp only [decide_eq_true_eq] at hS
  have h_step_12338 : ∀ S : U → Bool, |aux_sym_294 (σ < #{u | S u = true}) *
      ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 ^ card U * (1 / 2 ^ e) ^ σ := by
    intro S
    by_cases hσ : σ < #{u | S u = true}
    swap
    · rw [aux_sym_7818 hσ, zero_mul, abs_zero]; positivity
    rw [aux_eq_lem_2840 hσ, one_mul, abs_prod]
    calc _ ≤ ∏ u, 2 * (if S u = true then (1 : ℚ) / 2 ^ e else 1) := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
          have h1 := hI u
          have h2 := hE u
          have h3 := abs_nonneg (g u (some false))
          cases S u
          · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
            linarith [abs_sub (∑ t, g u t) (g u (some false))]
          · simp only [Bool.cond_true, ite_true]
            linarith
      _ = 2 ^ card U * (1 / 2 ^ e) ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ, ← prod_filter, prod_const]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) he hσ.le) (by positivity)
  rw [hS]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S _ => h_step_12338 S).trans_eq ?_)
  have hcard : card (U → Bool) = 2 ^ card U := by simp
  rw [card_univ, hcard, nsmul_eq_mul, two_mul, pow_add, pow_mul, one_div_pow]
  push_cast
  ring

lemma card_prod_of_sum_lem {b ζ : ℕ} (g : U → optionDef_97 → ℚ) (hI : ∀ u, auxDef_2583 0 (∑ t, g u t))
    (hE : ∀ u, auxDef_2583 (-b) (g u (some false))) (aux_sym_5944 : ∀ u, auxDef_2583 ζ (g u (some true))) (st : U → optionDef_97)
    (hσ : σ < #{u | st u = some true}) : auxDef_2583 (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hX : ∀ u, auxDef_2583 (-b) (g u none) := fun u => by
    have := aux_lem_24029 (aux_lem_25278 (hI u) (by omega)) (aux_lem_10916 (aux_lem_25278 (aux_sym_5944 u) (by omega)) (hE u))
    rwa [sum_eq_lem_23, add_sub_cancel_right] at this
  have hfac : ∀ u, auxDef_2583 ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := fun u => by
    rcases st u with _ | _ | _
    · simpa using hX u
    · simpa using hE u
    · exact aux_lem_25278 (aux_sym_5944 u) (by simp)
  refine aux_lem_25278 (sum_prod_mem_of_finset_lem_14 univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (b : ℤ),
    mul_comm _ (ζ : ℤ)]
  gcongr

lemma aux_le_lem_8663 (n : Bool → ℕ) :
    (1 : ℚ) = aux_sym_294 (∀ b, n b ≤ σ) + aux_sym_294 (σ < n false) + aux_sym_294 (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  simp only [← not_le]
  by_cases h : n false ≤ σ <;> by_cases h' : n true ≤ σ <;> simp [h, h', -not_le]

end
end aux_sym_4249.AuxNs385.AuxNs1523
