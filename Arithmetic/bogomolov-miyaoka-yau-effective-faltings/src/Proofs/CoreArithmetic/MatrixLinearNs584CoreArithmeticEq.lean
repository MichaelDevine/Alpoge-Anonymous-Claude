module

public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleEq

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs584
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
noncomputable section

section
variable {k k' : ℤ} {a b : ℚ} {ι : Type}

lemma core_arithmetic_eq_lem_19468 (h : IsTensorLiouvilleExistsPred12 k a) (hk : k' ≤ k) : IsTensorLiouvilleExistsPred12 k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2 ^ n * z, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩

lemma core_arithmetic_eq_lem_19810 : IsTensorLiouvilleExistsPred12 k 0 := ⟨0, by simp⟩

lemma core_arithmetic_eq_lem_8430 (h : IsTensorLiouvilleExistsPred12 k a) (h' : IsTensorLiouvilleExistsPred12 k b) : IsTensorLiouvilleExistsPred12 k (a + b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z + z', by push_cast; ring⟩

lemma core_arithmetic_eq_lem_18522 (h : IsTensorLiouvilleExistsPred12 k a) (h' : IsTensorLiouvilleExistsPred12 k b) : IsTensorLiouvilleExistsPred12 k (a - b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z - z', by push_cast; ring⟩

lemma core_arithmetic_eq_lem_14166 (h : IsTensorLiouvilleExistsPred12 k a) (h' : IsTensorLiouvilleExistsPred12 k' b) : IsTensorLiouvilleExistsPred12 (k + k') (a * b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z * z', by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

lemma sum_mem_lem_384 (p : Prop) : IsTensorLiouvilleExistsPred12 0 (propIndicator p) := by
  by_cases hp : p
  exacts [⟨1, by simp [hp]⟩, ⟨0, by simp [hp]⟩]

lemma sum_prod_mem_lem_40 {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, IsTensorLiouvilleExistsPred12 k (f j)) : IsTensorLiouvilleExistsPred12 k (∑ j ∈ s, f j) :=
  sum_induction _ _ (fun _ _ => core_arithmetic_eq_lem_8430) core_arithmetic_eq_lem_19810 h

lemma sum_prod_mem_lem_64 (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, IsTensorLiouvilleExistsPred12 (k j) (f j)) :
    IsTensorLiouvilleExistsPred12 (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj]; exact core_arithmetic_eq_lem_14166 (h j) ih
end

lemma prod_mem_lem_46 (p : Prop) : ev (propIndicator p) = propIndicator p := by
  by_cases hp : p
  · simpa [hp] using tensor_liouville_iff_lem_74 1
  · simpa [hp] using tensor_liouville_iff_lem_74 0

lemma prod_eq_lem_182 {ι : Type} (s : Finset ι) (f : ι → ConvexMeasureNs1494) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using tensor_liouville_iff_lem_74 1
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, matrix_linear_prop_lem_644, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sum_eq_lem_84 {K : Type} [AddCommMonoid K] (f : tensorLiouvilleDef_140 → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma sum_prod_prop_lem (w : (U → Bool) → ℚ) (g : U → tensorLiouvilleDef_140 → ℚ) :
    ∑ st : U → tensorLiouvilleDef_140, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have hfac : ∀ (u : U) (v : Bool), cond v (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ t, propIndicator (v = decide (t = some false)) * g u t := fun u v => by
    rw [sum_eq_lem_84, sum_eq_lem_84]
    cases v
    · simp [← add_assoc]
    · simp
  simp only [hfac, ← sum_prod_eq_lem_138, prod_mul_distrib, prod_eq_lem_438, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (w _), sum_exists_lem_338]

lemma abs_prod_le_of_sum_lem_4 {e : ℕ} (g : U → tensorLiouvilleDef_140 → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → tensorLiouvilleDef_140, propIndicator (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have he : (1 : ℚ) / 2 ^ e ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have hS := sum_prod_prop_lem (fun S => propIndicator (σ < #{u | S u = true})) g
  simp only [decide_eq_true_eq] at hS
  have h_abs_hyp_36 : ∀ S : U → Bool, |propIndicator (σ < #{u | S u = true}) *
      ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 ^ card U * (1 / 2 ^ e) ^ σ := by
    intro S
    by_cases hσ : σ < #{u | S u = true}
    swap
    · rw [core_arithmetic_eq_zero_lem_742 hσ, zero_mul, abs_zero]; positivity
    rw [core_arithmetic_eq_zero_lem_194 hσ, one_mul, abs_prod]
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
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S _ => h_abs_hyp_36 S).trans_eq ?_)
  have hcard : card (U → Bool) = 2 ^ card U := by simp
  rw [card_univ, hcard, nsmul_eq_mul, two_mul, pow_add, pow_mul, one_div_pow]
  push_cast
  ring

lemma prod_prop_of_abs_sum_lem {b ζ : ℕ} (g : U → tensorLiouvilleDef_140 → ℚ) (hI : ∀ u, IsTensorLiouvilleExistsPred12 0 (∑ t, g u t))
    (hE : ∀ u, IsTensorLiouvilleExistsPred12 (-b) (g u (some false))) (IsConvexMeasureExistsPred82 : ∀ u, IsTensorLiouvilleExistsPred12 ζ (g u (some true))) (st : U → tensorLiouvilleDef_140)
    (hσ : σ < #{u | st u = some true}) : IsTensorLiouvilleExistsPred12 (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hX : ∀ u, IsTensorLiouvilleExistsPred12 (-b) (g u none) := fun u => by
    have := core_arithmetic_eq_lem_18522 (core_arithmetic_eq_lem_19468 (hI u) (by omega)) (core_arithmetic_eq_lem_8430 (core_arithmetic_eq_lem_19468 (IsConvexMeasureExistsPred82 u) (by omega)) (hE u))
    rwa [sum_eq_lem_84, add_sub_cancel_right] at this
  have hfac : ∀ u, IsTensorLiouvilleExistsPred12 ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := fun u => by
    rcases st u with _ | _ | _
    · simpa using hX u
    · simpa using hE u
    · exact core_arithmetic_eq_lem_19468 (IsConvexMeasureExistsPred82 u) (by simp)
  refine core_arithmetic_eq_lem_19468 (sum_prod_mem_lem_64 univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (b : ℤ),
    mul_comm _ (ζ : ℤ)]
  gcongr

lemma core_arithmetic_le_lem_5526 (n : Bool → ℕ) :
    (1 : ℚ) = propIndicator (∀ b, n b ≤ σ) + propIndicator (σ < n false) + propIndicator (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  simp only [← not_le]
  by_cases h : n false ≤ σ <;> by_cases h' : n true ≤ σ <;> simp [h, h', -not_le]

end
end PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs584
