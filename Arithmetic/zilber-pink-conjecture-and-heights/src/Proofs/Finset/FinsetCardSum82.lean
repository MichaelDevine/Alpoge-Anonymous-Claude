module
public import Proofs.Finset.FinsetCardCoeffEq2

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
  · exact ⟨1, by simp [aux_eq_lem_2840 hp]⟩
  · exact ⟨0, by simp [aux_sym_7818 hp]⟩

lemma sum_mem_of_finset_lem_16 {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, auxDef_2583 k (f j)) : auxDef_2583 k (∑ j ∈ s, f j) :=
  sum_induction f (auxDef_2583 k) (fun _ _ => aux_lem_10916) aux_lem_25686 h

lemma sum_prod_mem_of_finset_lem_14 (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, auxDef_2583 (k j) (f j)) :
    auxDef_2583 (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [prod_insert hj, sum_insert hj]; exact aux_lem_18357 (h j) ih
end

private lemma aux_sym_3901 : ev 1 = 1 := by exact_mod_cast aux_eq_lem_15197 1

private lemma aux_lem_19101 : ev 0 = 0 := by exact_mod_cast aux_eq_lem_15197 0

lemma aux_eq_lem_2944 (p : Prop) : ev (aux_sym_294 p) = aux_sym_294 p := by
  by_cases hp : p
  · rw [aux_eq_lem_2840 hp, aux_eq_lem_2840 hp, aux_sym_3901]
  · rw [aux_sym_7818 hp, aux_sym_7818 hp, aux_lem_19101]

lemma prod_eq_lem_50 {ι : Type} (s : Finset ι) (f : ι → aux_sym_7418) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_3901]
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, aux_sym_3137, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sum_eq_lem_23 {K : Type} [AddCommMonoid K] (f : optionDef_97 → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma sum_prod_eq_lem_14 (w : (U → Bool) → ℚ) (g : U → optionDef_97 → ℚ) :
    ∑ st : U → optionDef_97, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have key : ∀ S : U → Bool, ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ st : U → optionDef_97, aux_sym_294 (S = fun u => decide (st u = some false)) * ∏ u, g u (st u) := by
    intro S
    have hf : ∀ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
        ∑ t, aux_sym_294 (S u = decide (t = some false)) * g u t := by
      intro u
      rw [sum_eq_lem_23, sum_eq_lem_23 (fun t => aux_sym_294 (S u = decide (t = some false)) * g u t)]
      cases S u <;> simp; ring
    simp_rw [hf]
    rw [← sum_prod_eq_lem_34]
    refine sum_congr rfl fun st _ => ?_
    rw [prod_mul_distrib, prod_eq_lem_128]
    congr 1
    exact aux_eq_lem_4920 funext_iff.symm
  symm
  simp_rw [key, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp_rw [mul_left_comm (w _)]
  exact sum_eq_lem_921 _ (fun S => w S * ∏ u, g u (st u))

lemma card_sum_le_lem_70 {e : ℕ} (g : U → optionDef_97 → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → optionDef_97, aux_sym_294 (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have hw := sum_prod_eq_lem_14 (fun S : U → Bool => (aux_sym_294 (σ < #{u | S u = true}) : ℚ)) g
  simp only [decide_eq_true_eq] at hw
  rw [hw]
  set ε : ℚ := 1 / 2 ^ e with hε
  have hε0 : 0 ≤ ε := by positivity
  have aux_sym_3785 : ε ≤ 1 := by rw [hε]; exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have hfac : ∀ (S : U → Bool) u,
      |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 * cond (S u) ε 1 := by
    intro S u
    cases S u
    · simp only [cond_false, mul_one]
      linarith [abs_sub (∑ t, g u t) (g u (some false)), hI u, hE u]
    · simp only [cond_true]
      linarith [hE u]
  have h_step_12338 : ∀ S : U → Bool,
      |(aux_sym_294 (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
        ≤ 2 ^ card U * ε ^ σ := by
    intro S
    by_cases h : σ < #{u | S u = true}
    · rw [aux_eq_lem_2840 h, one_mul, abs_prod]
      calc ∏ u, |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
          ≤ ∏ u, 2 * cond (S u) ε 1 := by gcongr with u; exact hfac S u
        _ = 2 ^ card U * ε ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ]
          congr 1
          simp [cond_eq_ite, prod_ite, prod_const]
        _ ≤ 2 ^ card U * ε ^ σ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 aux_sym_3785 h.le) (by positivity)
    · rw [aux_sym_7818 h, zero_mul, abs_zero]
      positivity
  calc _ ≤ ∑ S : U → Bool,
        |(aux_sym_294 (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : U → Bool, 2 ^ card U * ε ^ σ := sum_le_sum fun S _ => h_step_12338 S
    _ = 2 ^ (2 * card U) / 2 ^ (e * σ) := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, hε,
        show 2 * card U = card U + card U by ring, pow_add, pow_mul]
      push_cast
      ring

lemma card_prod_of_sum_lem {b ζ : ℕ} (g : U → optionDef_97 → ℚ) (hI : ∀ u, auxDef_2583 0 (∑ t, g u t))
    (hE : ∀ u, auxDef_2583 (-b) (g u (some false))) (aux_sym_5944 : ∀ u, auxDef_2583 ζ (g u (some true))) (st : U → optionDef_97)
    (hσ : σ < #{u | st u = some true}) : auxDef_2583 (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hk : ∀ u, auxDef_2583 ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := by
    intro u
    have hZ' : auxDef_2583 (-b) (g u (some true)) := aux_lem_25278 (aux_sym_5944 u) (by omega)
    have hI' : auxDef_2583 (-b) (∑ t, g u t) := aux_lem_25278 (hI u) (by omega)
    match h : st u with
    | none =>
      rw [if_neg (by simp), zero_sub]
      have hn : g u none = ∑ t, g u t - (g u (some true) + g u (some false)) := by
        rw [sum_eq_lem_23]; ring
      rw [hn]
      exact aux_lem_24029 hI' (aux_lem_10916 hZ' (hE u))
    | some false =>
      rw [if_neg (by simp), zero_sub]
      exact hE u
    | some true =>
      rw [if_pos rfl]
      exact aux_lem_25278 (aux_sym_5944 u) (by omega)
  refine aux_lem_25278 (sum_prod_mem_of_finset_lem_14 univ hk) ?_
  rw [sum_sub_distrib, sum_const, card_univ, ← sum_filter, sum_const]
  have : (σ : ℤ) ≤ #{u | st u = some true} := by exact_mod_cast hσ.le
  simp only [nsmul_eq_mul]
  nlinarith

lemma aux_le_lem_8663 (n : Bool → ℕ) :
    (1 : ℚ) = aux_sym_294 (∀ b, n b ≤ σ) + aux_sym_294 (σ < n false) + aux_sym_294 (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  unfold aux_sym_294
  split_ifs <;> first | (exfalso; omega) | norm_num

end
end aux_sym_4249.AuxNs385.AuxNs1523
