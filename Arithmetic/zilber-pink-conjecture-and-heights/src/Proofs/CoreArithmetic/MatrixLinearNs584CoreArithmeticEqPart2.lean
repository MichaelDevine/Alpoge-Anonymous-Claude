module
public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleEqPart2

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
  · exact ⟨1, by simp [core_arithmetic_eq_zero_lem_194 hp]⟩
  · exact ⟨0, by simp [core_arithmetic_eq_zero_lem_742 hp]⟩

lemma sum_prod_mem_lem_40 {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, IsTensorLiouvilleExistsPred12 k (f j)) : IsTensorLiouvilleExistsPred12 k (∑ j ∈ s, f j) :=
  sum_induction f (IsTensorLiouvilleExistsPred12 k) (fun _ _ => core_arithmetic_eq_lem_8430) core_arithmetic_eq_lem_19810 h

lemma sum_prod_mem_lem_64 (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, IsTensorLiouvilleExistsPred12 (k j) (f j)) :
    IsTensorLiouvilleExistsPred12 (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [prod_insert hj, sum_insert hj]; exact core_arithmetic_eq_lem_14166 (h j) ih
end

private lemma witt_subspace_eq_lem_1190 : ev 1 = 1 := by exact_mod_cast tensor_liouville_iff_lem_74 1

private lemma polynomial_rings_iff_lem_318 : ev 0 = 0 := by exact_mod_cast tensor_liouville_iff_lem_74 0

lemma prod_mem_lem_46 (p : Prop) : ev (propIndicator p) = propIndicator p := by
  by_cases hp : p
  · rw [core_arithmetic_eq_zero_lem_194 hp, core_arithmetic_eq_zero_lem_194 hp, witt_subspace_eq_lem_1190]
  · rw [core_arithmetic_eq_zero_lem_742 hp, core_arithmetic_eq_zero_lem_742 hp, polynomial_rings_iff_lem_318]

lemma prod_eq_lem_182 {ι : Type} (s : Finset ι) (f : ι → ConvexMeasureNs1494) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [witt_subspace_eq_lem_1190]
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, matrix_linear_prop_lem_644, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sum_eq_lem_84 {K : Type} [AddCommMonoid K] (f : tensorLiouvilleDef_140 → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma sum_prod_prop_lem (w : (U → Bool) → ℚ) (g : U → tensorLiouvilleDef_140 → ℚ) :
    ∑ st : U → tensorLiouvilleDef_140, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have key : ∀ S : U → Bool, ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ st : U → tensorLiouvilleDef_140, propIndicator (S = fun u => decide (st u = some false)) * ∏ u, g u (st u) := by
    intro S
    have hf : ∀ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
        ∑ t, propIndicator (S u = decide (t = some false)) * g u t := by
      intro u
      rw [sum_eq_lem_84, sum_eq_lem_84 (fun t => propIndicator (S u = decide (t = some false)) * g u t)]
      cases S u <;> simp; ring
    simp_rw [hf]
    rw [← sum_prod_eq_lem_138]
    refine sum_congr rfl fun st _ => ?_
    rw [prod_mul_distrib, prod_eq_lem_438]
    congr 1
    exact core_arithmetic_eq_lem_7614 funext_iff.symm
  symm
  simp_rw [key, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp_rw [mul_left_comm (w _)]
  exact sum_exists_lem_338 _ (fun S => w S * ∏ u, g u (st u))

lemma abs_prod_le_of_sum_lem_4 {e : ℕ} (g : U → tensorLiouvilleDef_140 → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → tensorLiouvilleDef_140, propIndicator (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have hw := sum_prod_prop_lem (fun S : U → Bool => (propIndicator (σ < #{u | S u = true}) : ℚ)) g
  simp only [decide_eq_true_eq] at hw
  rw [hw]
  set ε : ℚ := 1 / 2 ^ e with hε
  have hε0 : 0 ≤ ε := by positivity
  have prop_fld_734 : ε ≤ 1 := by rw [hε]; exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have hfac : ∀ (S : U → Bool) u,
      |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 * cond (S u) ε 1 := by
    intro S u
    cases S u
    · simp only [cond_false, mul_one]
      linarith [abs_sub (∑ t, g u t) (g u (some false)), hI u, hE u]
    · simp only [cond_true]
      linarith [hE u]
  have h_abs_hyp_36 : ∀ S : U → Bool,
      |(propIndicator (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
        ≤ 2 ^ card U * ε ^ σ := by
    intro S
    by_cases h : σ < #{u | S u = true}
    · rw [core_arithmetic_eq_zero_lem_194 h, one_mul, abs_prod]
      calc ∏ u, |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
          ≤ ∏ u, 2 * cond (S u) ε 1 := by gcongr with u; exact hfac S u
        _ = 2 ^ card U * ε ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ]
          congr 1
          simp [cond_eq_ite, prod_ite, prod_const]
        _ ≤ 2 ^ card U * ε ^ σ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 prop_fld_734 h.le) (by positivity)
    · rw [core_arithmetic_eq_zero_lem_742 h, zero_mul, abs_zero]
      positivity
  calc _ ≤ ∑ S : U → Bool,
        |(propIndicator (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : U → Bool, 2 ^ card U * ε ^ σ := sum_le_sum fun S _ => h_abs_hyp_36 S
    _ = 2 ^ (2 * card U) / 2 ^ (e * σ) := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, hε,
        show 2 * card U = card U + card U by ring, pow_add, pow_mul]
      push_cast
      ring

lemma prod_prop_of_abs_sum_lem {b ζ : ℕ} (g : U → tensorLiouvilleDef_140 → ℚ) (hI : ∀ u, IsTensorLiouvilleExistsPred12 0 (∑ t, g u t))
    (hE : ∀ u, IsTensorLiouvilleExistsPred12 (-b) (g u (some false))) (IsConvexMeasureExistsPred82 : ∀ u, IsTensorLiouvilleExistsPred12 ζ (g u (some true))) (st : U → tensorLiouvilleDef_140)
    (hσ : σ < #{u | st u = some true}) : IsTensorLiouvilleExistsPred12 (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hk : ∀ u, IsTensorLiouvilleExistsPred12 ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := by
    intro u
    have hZ' : IsTensorLiouvilleExistsPred12 (-b) (g u (some true)) := core_arithmetic_eq_lem_19468 (IsConvexMeasureExistsPred82 u) (by omega)
    have hI' : IsTensorLiouvilleExistsPred12 (-b) (∑ t, g u t) := core_arithmetic_eq_lem_19468 (hI u) (by omega)
    match h : st u with
    | none =>
      rw [if_neg (by simp), zero_sub]
      have hn : g u none = ∑ t, g u t - (g u (some true) + g u (some false)) := by
        rw [sum_eq_lem_84]; ring
      rw [hn]
      exact core_arithmetic_eq_lem_18522 hI' (core_arithmetic_eq_lem_8430 hZ' (hE u))
    | some false =>
      rw [if_neg (by simp), zero_sub]
      exact hE u
    | some true =>
      rw [if_pos rfl]
      exact core_arithmetic_eq_lem_19468 (IsConvexMeasureExistsPred82 u) (by omega)
  refine core_arithmetic_eq_lem_19468 (sum_prod_mem_lem_64 univ hk) ?_
  rw [sum_sub_distrib, sum_const, card_univ, ← sum_filter, sum_const]
  have : (σ : ℤ) ≤ #{u | st u = some true} := by exact_mod_cast hσ.le
  simp only [nsmul_eq_mul]
  nlinarith

lemma core_arithmetic_le_lem_5526 (n : Bool → ℕ) :
    (1 : ℚ) = propIndicator (∀ b, n b ≤ σ) + propIndicator (σ < n false) + propIndicator (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  unfold propIndicator
  split_ifs <;> first | (exfalso; omega) | norm_num

end
end PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs584
