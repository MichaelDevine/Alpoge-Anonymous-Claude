import Proofs.Polynomial.PolyComplexEventually7
import Proofs.NumberField.NumberFieldFinrankSubmodule9

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 NumberField

private theorem eq_of_complex_lem_935 {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) :
    complexProdDef_11 x (-b) = (complexProdDef_11 x b)⁻¹ := by
  simp [complexProdDef_11, zpow_neg, Finset.prod_inv_distrib]

private theorem eq_of_complex_lem_36 {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) (q : ℕ) :
    complexProdDef_11 (fun j => x j ^ q) b = complexProdDef_11 x b ^ q := by
  simp only [complexProdDef_11, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast (x j ^ b j), ← zpow_mul, ← zpow_mul, mul_comm]

private theorem norm_eq_of_complex_lem_4 {n : ℕ} {x : Fin n → ℂ} (hx : complexNormDef_5 x)
    (b : Fin n → ℤ) : ‖complexProdDef_11 x b‖ = 1 := by
  rw [complexProdDef_11, norm_prod]
  exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, hx j, one_zpow]

private theorem complex_eq_lem_217 {n : ℕ} {x : Fin n → ℂ} (hx : complexNormDef_5 x)
    (b : Fin n → ℤ) : starRingEnd ℂ (complexProdDef_11 x b) = complexProdDef_11 x (-b) := by
  rw [eq_of_complex_lem_935, Complex.inv_eq_conj (norm_eq_of_complex_lem_4 hx b)]

private theorem of_complex_lem_261 {n : ℕ} {x : Fin n → ℂ} (hx : complexNormDef_5 x) (q : ℕ) :
    complexNormDef_5 (fun j => x j ^ q) := fun j => by
  simp only [norm_pow, hx j, one_pow]

private theorem lt_of_complex_lem {n s : ℕ} (hsn : s ≤ n) (x : Fin n → ℂ) (b : Fin s → ℤ) :
    complexProdDef_11 x (fun i : Fin n => if hi : (i : ℕ) < s then b ⟨i, hi⟩ else 0) =
      complexProdDef_11 (fun i : Fin s => x (Fin.castLE hsn i)) b := by
  unfold complexProdDef_11
  have hsub : (Finset.univ : Finset (Fin s)).map ⟨Fin.castLE hsn, Fin.castLE_injective hsn⟩ ⊆
      (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub, Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  · intro i _ hi
    have hnot : ¬ (i : ℕ) < s := fun h =>
      hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

private theorem sum_eq_lem_415 {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ i, f i = ∑ s : Fin n, (f ⟨s, by have := s.isLt; omega⟩ +
      f ⟨n + s, by have := s.isLt; omega⟩) := by
  rw [← Fin.sum_congr' f (two_mul n).symm, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

private theorem complex_sum_lem_40 {n : ℕ} (a : Fin n → ℂ) (E : Fin n → Fin n → ℤ)
    {x : Fin n → ℂ} (hx : complexNormDef_5 x) :
    ∑ s, (a s * complexProdDef_11 x (E s) + starRingEnd ℂ (a s) * complexProdDef_11 x (-E s)) =
      ((2 * ∑ s, (a s * complexProdDef_11 x (E s)).re : ℝ) : ℂ) := by
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← complex_eq_lem_217 hx, ← map_mul, Complex.add_conj]
  push_cast
  ring

private theorem le_of_number_field_lem_16 {K : Type} [Field K] [NumberField K] (a b : K) :
    numberFieldDef_78 (a * b) ≤ numberFieldDef_78 a + numberFieldDef_78 b :=
  (aux_lem_31187 aux_lem_2895 K a b).1

private theorem log_le_of_number_field_lem_34 {K : Type} [Field K] [NumberField K] (a b : K) :
    numberFieldDef_78 (a + b) ≤ numberFieldDef_78 a + numberFieldDef_78 b + Real.log 2 :=
  (aux_lem_31187 aux_lem_2895 K a b).2

private theorem eq_of_number_field_lem_36 {K : Type} [Field K] [NumberField K] (a : K) (i : ℤ) :
    numberFieldDef_78 (a ^ i) = |(i : ℝ)| * numberFieldDef_78 a :=
  aux_lem_11454 aux_lem_2895 K a i

private theorem eq_of_number_field_lem_56 {K : Type} [Field K] [NumberField K] (a : K) (k : ℕ) :
    numberFieldDef_78 (a ^ k) = k * numberFieldDef_78 a := by
  simpa using eq_of_number_field_lem_36 a k

private theorem eq_of_number_field_lem_13 {K : Type} [Field K] [NumberField K] (a : K) :
    numberFieldDef_78 a⁻¹ = numberFieldDef_78 a := by
  simpa using eq_of_number_field_lem_36 a (-1)

private theorem aux_eq_zero_lem_2119 {K : Type} [Field K] [NumberField K] : numberFieldDef_78 (0 : K) = 0 := by
  rw [aux_lem_2895.1 K, Height.logHeight₁_zero, zero_div]

private theorem eq_zero_of_number_field_lem_4 {K : Type} [Field K] [NumberField K] :
    numberFieldDef_78 (-1 : K) = 0 := by
  rw [aux_lem_2895.1 K, Height.logHeight₁_neg, Height.logHeight₁_one, zero_div]

private theorem exp_le_lem_324 (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

private theorem finrank_norm_le_of_number_field_lem_4 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (w : K)
    (hw : w ≠ 1) (A : ℕ) (hA : numberFieldDef_78 w ≤ A) :
    1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1))) ≤ ‖σ w - 1‖ := by
  have aux_sym_8036 : w - 1 ≠ 0 := sub_ne_zero.2 hw
  have hL := aux_lem_26263 K σ (w - 1) aux_sym_8036
  have hh : numberFieldDef_78 (w - 1) ≤ A + Real.log 2 := by
    have h1 := log_le_of_number_field_lem_34 w (-1)
    rw [← sub_eq_add_neg, eq_zero_of_number_field_lem_4] at h1
    linarith
  rw [map_sub, map_one] at hL
  have aux_sym_5417 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have aux_sym_4336 : aux_sym_9179 ![w - 1] = numberFieldDef_78 (w - 1) := rfl
  calc 1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1)))
      ≤ 1 / Real.exp ((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (Real.exp_pos _) (exp_le_lem_324 _)
    _ = Real.exp (-((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ)) := by rw [Real.exp_neg, one_div]
    _ ≤ Real.exp (-((Module.finrank ℚ K : ℝ) * aux_sym_9179 ![w - 1])) := by
        apply Real.exp_le_exp.2
        rw [aux_sym_4336]
        push_cast
        nlinarith
    _ ≤ ‖σ w - 1‖ := hL

private theorem aux_eq_lem_2132 {K : Type} [Field K] (a : K) (L : ℕ) (c : ℤ) :
    (a ^ L) ^ c = (a ^ c) ^ L := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (a ^ c), ← zpow_mul, mul_comm]

private theorem prod_eq_lem_146 {K : Type} [Field K] {n : ℕ} (v : Fin n → K) (z : ℤ)
    (a : Fin n → ℤ) : ∏ j, v j ^ (z • a) j = (∏ j, v j ^ a j) ^ z := by
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem prod_lt_of_submodule_lem {K : Type} [Field K] {n r : ℕ} (v : Fin n → K)
    (aux_sym_6589 : ∀ j, v j ≠ 0) (b : Fin r → Fin n → ℤ)
    (hb : ∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ b i j) ^ m = 1) (c : Fin n → ℤ)
    (hc : c ∈ Submodule.span ℤ (Set.range b)) : ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1 := by
  let S : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {c | ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1}
      add_mem' := by
        rintro a a' ⟨m, hm, ha⟩ ⟨m', hm', ha'⟩
        refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
        have hsplit : ∏ j, v j ^ (a + a') j = (∏ j, v j ^ a j) * ∏ j, v j ^ a' j := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add₀ (aux_sym_6589 j)]
        rw [hsplit, mul_pow, pow_mul, ha, one_pow, one_mul, mul_comm m m', pow_mul, ha', one_pow]
      zero_mem' := ⟨1, one_pos, by simp⟩
      smul_mem' := by
        rintro z a ⟨m, hm, ha⟩
        refine ⟨m, hm, ?_⟩
        change (∏ j, v j ^ (z • a) j) ^ m = 1
        rw [prod_eq_lem_146, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha,
          one_zpow] }
  exact (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb i) :
    Submodule.span ℤ (Set.range b) ≤ S) hc

private theorem aux_lt_lem_1053 {K : Type} [Field K] (u : K) (q : ℤ) (hq : q ≠ 0)
    (hu : ∃ m : ℕ, 0 < m ∧ (u ^ q) ^ m = 1) : ∃ m : ℕ, 0 < m ∧ u ^ m = 1 := by
  obtain ⟨m, hm, h1⟩ := hu
  refine ⟨q.natAbs * m, Nat.mul_pos (Int.natAbs_pos.2 hq) hm, ?_⟩
  rw [pow_mul]
  rcases Int.natAbs_eq q with hq' | hq'
  · rw [hq', zpow_natCast] at h1
    exact h1
  · rw [hq', zpow_neg, zpow_natCast, inv_pow, inv_eq_one] at h1
    exact h1


private theorem finrank_complex_le_of_number_field_lem {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K)
    (h_step_45916 : ∀ s, β s ≠ 0) (h_step_51269 : ∀ s, numberFieldDef_78 (β s) ≤ h) :
    ∃ (L : ℕ) (E : Fin n → Fin n → ℤ) (y : Fin n → ℂ), 0 < L ∧
      L ≤ auxDef_661 (Module.finrank ℚ K) ∧ complexNormDef_5 y ∧
      (∀ s j, |E s j| ≤ (auxDef_9929 n (auxDef_11550 n (Module.finrank ℚ K)
        (2 * h * auxDef_661 (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ s, σ ((β s * (τ (β s))⁻¹) ^ L) = complexProdDef_11 y (E s)) ∧
      ∀ z : Fin n → ℂ, complexNormDef_5 z → ∀ k : ℕ, 0 < k → ∃ q : ℕ,
        ∀ s, ‖σ ((β s * (τ (β s))⁻¹) ^ L) ^ q - complexProdDef_11 z (E s)‖ < 1 / (k : ℝ) := by
  have h_step_48679 : numberFieldFinrankDef_34 := aux_lem_27684
  have aux_sym_9300 : numberFieldFinrankSubmoduleDef :=
    aux_lem_14148 aux_lem_6088 aux_lem_22085 aux_lem_11096
  have h_step_50116 : submoduleComplexDef_24 := aux_lem_21689
  have h_step_30335 : complexNormDef_4 := aux_lem_17730
  have h_step_52281 : numberFieldFinrankRingHomDef_34 := aux_lem_11096
  classical
  obtain ⟨L, h_step_14704, h_step_36174, h_step_44684⟩ := h_step_48679 K
  set Lt := auxDef_661 (Module.finrank ℚ K) with h_step_32656
  set h_step_50049 := 2 * h * Lt with h_step_18733
  have h_step_34208 : ∀ s, τ (β s) ≠ 0 := fun s => (map_ne_zero τ).2 (h_step_45916 s)
  have h_step_17872 : ∀ s, σ (β s) ≠ 0 := fun s => (map_ne_zero σ).2 (h_step_45916 s)
  have h_step_37908 : ∀ x : K, numberFieldDef_78 (τ x) = numberFieldDef_78 x := (h_step_52281 K).2.2.2.2.1 τ
  have h_step_14446 : (L : ℝ) ≤ Lt := by exact_mod_cast h_step_36174
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (h_step_45916 s) (inv_ne_zero (h_step_34208 s))
  have h_step_12390 : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have h_step_53862 : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have h_step_2170 : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [h_step_53862, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (h_step_17872 s))]
  have h_step_27654 : ∀ s, numberFieldDef_78 (μ s) ≤ 2 * h := fun s => by
    have h1 := le_of_number_field_lem_16 (β s) (τ (β s))⁻¹
    rw [eq_of_number_field_lem_13, h_step_37908] at h1
    have := h_step_51269 s
    rw [hμs]; linarith
  have h_step_14042 : ∀ s, numberFieldDef_78 (ν s) ≤ (h_step_50049 : ℝ) := fun s => by
    rw [hνs, eq_of_number_field_lem_56, h_step_18733]
    have h1 := h_step_27654 s
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L : (0 : ℝ) ≤ L),
      mul_le_mul_of_nonneg_right h_step_14446 (by positivity : (0 : ℝ) ≤ 2 * h)]
  obtain ⟨r, b, h_step_12549, h_step_32751, h_step_47815⟩ := aux_sym_9300 K n ν h_step_50049 h_step_12390 h_step_14042
  have h_step_10062 : complexNormDef_5 (fun j => σ (ν j)) := fun j => by
    change ‖σ (ν j)‖ = 1
    rw [hνs, map_pow, norm_pow, h_step_2170, one_pow]
  have hmono : ∀ c : Fin n → ℤ, complexProdDef_11 (fun j => σ (ν j)) c = σ (∏ j, ν j ^ c j) :=
    fun c => by simp [complexProdDef_11, map_prod, map_zpow₀]
  have h_step_7883 : ∀ c : Fin n → ℤ, ∏ j, ν j ^ c j = (∏ j, μ j ^ c j) ^ L := fun c => by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by rw [hνs, aux_eq_lem_2132]
  have hiff : ∀ c : Fin n → ℤ, complexProdDef_11 (fun j => σ (ν j)) c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b) := by
    intro c
    constructor
    · intro h1
      rw [hmono, ← map_one σ] at h1
      exact h_step_47815 c ⟨1, one_pos, by rw [σ.injective h1, one_pow]⟩
    · rintro ⟨q, hq, hmem⟩
      obtain ⟨M, hM, aux_sym_5102⟩ := aux_lt_lem_1053 (∏ j, ν j ^ c j) q hq
        (by rw [← prod_eq_lem_146]; exact prod_lt_of_submodule_lem ν h_step_12390 b h_step_32751 _ hmem)
      have h_step_12634 := h_step_44684 (∏ j, μ j ^ c j)
        ⟨L * M, Nat.mul_pos h_step_14704 hM, by rw [pow_mul, ← h_step_7883, aux_sym_5102]⟩
      rw [hmono, h_step_7883, h_step_12634, map_one]
  obtain ⟨aux_sym_4960, B, y, hsn, hy, h_step_43088, h_step_20141, h_step_32783⟩ :=
    h_step_50116 n (fun j => σ (ν j)) h_step_10062 r (auxDef_11550 n (Module.finrank ℚ K) h_step_50049) b h_step_12549 hiff
  obtain ⟨E, hE⟩ : ∃ E : Fin n → Fin n → ℤ,
      E = fun j (i : Fin n) => if hi : (i : ℕ) < aux_sym_4960 then B j ⟨i, hi⟩ else 0 := ⟨_, rfl⟩
  have h_step_32075 : ∀ (x : Fin n → ℂ) j, complexProdDef_11 x (E j) =
      complexProdDef_11 (fun i : Fin aux_sym_4960 => x (Fin.castLE hsn i)) (B j) := fun x j => by
    rw [hE]; exact lt_of_complex_lem hsn x (B j)
  obtain ⟨y', hy'⟩ : ∃ y' : Fin n → ℂ,
      y' = fun (i : Fin n) => if hi : (i : ℕ) < aux_sym_4960 then y ⟨i, hi⟩ else 1 := ⟨_, rfl⟩
  have h_step_16684 : (fun i : Fin aux_sym_4960 => y' (Fin.castLE hsn i)) = y := funext fun i => by
    simp [hy', i.2]
  have h_step_45354 : complexNormDef_5 y' := fun i => by
    rw [hy']
    by_cases hi : (i : ℕ) < aux_sym_4960
    · simp only [hi, dite_true]; exact hy _
    · simp [hi]
  have h_step_31467 : ∀ j, σ (ν j) = complexProdDef_11 y' (E j) := fun j => by
    rw [h_step_32075, h_step_16684]; exact h_step_20141 j
  have h_step_49124 : ∀ j i, |E j i| ≤
      (auxDef_9929 n (auxDef_11550 n (Module.finrank ℚ K) h_step_50049) : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact h_step_43088 _ _
    · simp
  refine ⟨L, E, y', h_step_14704, h_step_36174, h_step_45354, h_step_49124, fun s => by rw [← hμs, ← hνs]; exact h_step_31467 s, ?_⟩
  intro z hz k aux_sym_6142
  have h_step_37423 : ∀ c' : Fin n → ℤ, complexProdDef_11 (fun j => σ (ν j)) c' = 1 →
      complexProdDef_11 (fun j => complexProdDef_11 z (E j)) c' = 1 := by
    intro c' hc'
    have hres : complexNormDef_5 (fun i : Fin aux_sym_4960 => z (Fin.castLE hsn i)) := fun i => hz _
    have h1 := h_step_32783 _ hres c' hc'
    simpa only [h_step_32075] using h1
  have h_step_12325 := h_step_52281 K
  set κ := 3 ^ (Module.finrank ℚ K * (n * auxDef_7292 n k * h_step_50049 + 1)) with h_step_27772
  have h_step_42523 : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ auxDef_7292 n k) →
      complexProdDef_11 (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖complexProdDef_11 (fun j => σ (ν j)) c' - 1‖ := by
    intro c' h_step_14911 aux_sym_8036
    rw [hmono] at aux_sym_8036 ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => aux_sym_8036 (by rw [h1, map_one])
    have aux_sym_8602 : ∀ x : K, 0 ≤ numberFieldDef_78 x := h_step_12325.2.2.1
    have h_step_16362 : numberFieldDef_78 (∏ j, ν j ^ c' j) ≤ ((n * auxDef_7292 n k * h_step_50049 : ℕ) : ℝ) := by
      refine (h_step_12325.2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
      calc ∑ j, numberFieldDef_78 (ν j ^ c' j)
          ≤ ∑ _j : Fin n, ((auxDef_7292 n k : ℝ) * (h_step_50049 : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [eq_of_number_field_lem_36]
            have h1 : |((c' j : ℤ) : ℝ)| ≤ auxDef_7292 n k := by exact_mod_cast h_step_14911 j
            exact mul_le_mul h1 (h_step_14042 j) (aux_sym_8602 _) (Nat.cast_nonneg _)
        _ = ((n * auxDef_7292 n k * h_step_50049 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have h2 := finrank_norm_le_of_number_field_lem_4 σ _ hw1 _ h_step_16362
    rw [h_step_27772]
    push_cast
    exact h2
  have h_step_18868 : 0 < κ := by rw [h_step_27772]; positivity
  have hzt : complexNormDef_5 (fun j => complexProdDef_11 z (E j)) := fun j => norm_eq_of_complex_lem_4 hz _
  obtain ⟨q, -, -, hqz⟩ := h_step_30335 n (fun j => σ (ν j)) (fun j => complexProdDef_11 z (E j))
    h_step_10062 hzt h_step_37423 k κ aux_sym_6142 h_step_18868 h_step_42523 0
  exact ⟨q, fun s => by rw [← hμs, ← hνs]; exact hqz s⟩

private theorem eq_of_complex_lem_841 (p b μ R : ℂ) (hb : b ^ 2 = R ^ 2 * μ) (L q r ε : ℕ) :
    p * b ^ (2 * (L * q + r) + ε) = (R ^ 2) ^ (L * q + r) * (p * (b ^ ε * μ ^ r) * (μ ^ L) ^ q) := by
  rw [pow_add b, pow_mul b, hb, mul_pow, pow_add μ (L * q) r, pow_mul μ]
  ring

open Polynomial in
theorem poly_finrank_eq_zero_of_number_field_lem {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K)
    (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K) (P : Fin n → K[X])
    (h_step_45916 : ∀ i, β i ≠ 0) (h_step_51269 : ∀ i, numberFieldDef_78 (β i) ≤ h)
    (h_step_35345 : ∀ i j, numberFieldDef_78 ((P i).coeff j) ≤ h) :
    ∃ (L : ℕ) (c : ℕ → ℕ → Fin (2 * n) → K[X]) (E : Fin (2 * n) → Fin n → ℤ) (y : Fin n → ℂ),
      0 < L ∧ L ≤ auxDef_661 (Module.finrank ℚ K) ∧ complexNormDef_5 y ∧
      (∀ i j, |E i j| ≤ (auxDef_9929 n (auxDef_11550 n (Module.finrank ℚ K)
          (2 * h * auxDef_661 (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ r ε, r < L → ε < 2 → ∀ i j, numberFieldDef_78 ((c r ε i).coeff j) ≤
          ((2 * h + 2 * h * auxDef_661 (Module.finrank ℚ K) + 2 : ℕ) : ℝ)) ∧
      (∀ r ε i, (c r ε i).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree) ∧
      (∀ r ε (x : ℝ) z, complexNormDef_5 z →
          (complexSumDef_74 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).im = 0) ∧
      (∀ r ε q (x : ℝ), dominantPartInternal (fun i => σ (β i)) (fun i => (P i).map σ) x
          (2 * (L * q + r) + ε) = (aux_sym_10675 (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
            (complexSumDef_74 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E (fun j => y j ^ q)).re) ∧
      (∀ r ε q (x : ℝ), (∀ z, complexNormDef_5 z →
          0 ≤ (complexSumDef_74 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) →
          0 ≤ dominantPartInternal (fun i => σ (β i)) (fun i => (P i).map σ) x (2 * (L * q + r) + ε)) ∧
      (IsStableClass2 (fun i => σ (β i)) (fun i => (P i).map σ) → ∀ r ε,
        ∀ᶠ x : ℝ in Filter.atTop, ∀ z, complexNormDef_5 z →
          0 ≤ (complexSumDef_74 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) := by
  classical
  have h_step_52281 : numberFieldFinrankRingHomDef_34 := aux_lem_11096
  obtain ⟨L, E, y, h_step_14704, h_step_36174, hy, h_step_49124, h_step_31467, h_step_39047⟩ :=
    finrank_complex_le_of_number_field_lem σ τ hτ n h β h_step_45916 h_step_51269
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  simp only [← hμs] at h_step_31467 h_step_39047
  have h_step_17872 : ∀ s, σ (β s) ≠ 0 := fun s => (_root_.map_ne_zero σ).2 (h_step_45916 s)
  have h_step_37908 : ∀ x : K, numberFieldDef_78 (τ x) = numberFieldDef_78 x := (h_step_52281 K).2.2.2.2.1 τ
  have aux_sym_8602 : ∀ x : K, 0 ≤ numberFieldDef_78 x := (h_step_52281 K).2.2.1
  have h_step_53862 : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, _root_.map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have hsq : ∀ s, ‖σ (β s)‖ = aux_sym_10675 (fun i => σ (β i)) →
      σ (β s) ^ 2 = (aux_sym_10675 (fun i => σ (β i)) : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (β s)) ≠ 0 := (_root_.map_ne_zero _).2 (h_step_17872 s)
    have hm : σ (β s) * starRingEnd ℂ (σ (β s)) =
        (aux_sym_10675 (fun i => σ (β i)) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [h_step_53862, ← hm]
    field_simp
  have h_step_27654 : ∀ s, numberFieldDef_78 (μ s) ≤ 2 * h := fun s => by
    have h1 := le_of_number_field_lem_16 (β s) (τ (β s))⁻¹
    rw [eq_of_number_field_lem_13, h_step_37908] at h1
    have := h_step_51269 s
    rw [hμs]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → Fin n → K[X], c = fun r ε s =>
      if ‖σ (β s)‖ = aux_sym_10675 (fun i => σ (β i)) then P s * C (β s ^ ε * μ s ^ r)
      else 0 := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℕ → ℕ → Fin (2 * n) → K[X], cc = fun r ε (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c r ε ⟨i, hi⟩
      else (c r ε ⟨i - n, by have := i.isLt; omega⟩).map τ := ⟨_, rfl⟩
  obtain ⟨aux_sym_2758, hee⟩ : ∃ aux_sym_2758 : Fin (2 * n) → Fin n → ℤ, aux_sym_2758 = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have hcomp : σ.comp τ = (starRingEnd ℂ).comp σ := RingHom.ext fun a => by simp [hτ]
  have hconj : ∀ (p : K[X]) (x : ℝ),
      (p.map τ).eval₂ σ (x : ℂ) = starRingEnd ℂ (p.eval₂ σ (x : ℂ)) := by
    intro p x
    rw [eval₂_map, hcomp, Polynomial.hom_eval₂, Complex.conj_ofReal]
  have h_step_16059 : ∀ r ε (x : ℝ) (z : Fin n → ℂ), complexNormDef_5 z →
      complexSumDef_74 (fun i => (cc r ε i).eval₂ σ (x : ℂ)) aux_sym_2758 z =
        ((2 * ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * complexProdDef_11 z (E s)).re : ℝ) : ℂ) := by
    intro r ε x z hz
    rw [← complex_sum_lem_40 _ E hz, complexSumDef_74, sum_eq_lem_415]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : ¬ (n + (s : ℕ) < n) := by omega
    simp [hcc, hee, h1, s.2, hconj]
  have h_step_37990 : ∀ r ε q (x : ℝ), ∑ i ∈ dominantIndices_2 (fun i => σ (β i)),
      ((P i).map σ).eval (x : ℂ) * σ (β i) ^ (2 * (L * q + r) + ε) =
      ((aux_sym_10675 (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) *
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q := by
    intro r ε q x
    rw [dominantIndices_2, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    beta_reduce
    by_cases hs : ‖σ (β s)‖ = aux_sym_10675 (fun i => σ (β i))
    · rw [if_pos hs, if_pos hs, eval_map, eval₂_mul, eval₂_C]
      simp only [_root_.map_mul, _root_.map_pow]
      rw [eq_of_complex_lem_841 _ _ _ _ (hsq s hs)]
    · simp [hs]
  have h_step_21606 : ∀ r ε q (x : ℝ), dominantPartInternal (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (aux_sym_10675 (fun i => σ (β i)) ^ 2) ^ (L * q + r) *
        (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re := by
    intro r ε q x
    simp only [dominantPartInternal]
    rw [h_step_37990 r ε q x]
    have h1 : ((aux_sym_10675 (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) =
        (((aux_sym_10675 (fun i => σ (β i)) ^ 2) ^ (L * q + r) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have aux_sym_4336 : ∀ r ε q (x : ℝ), dominantPartInternal (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (aux_sym_10675 (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
        (complexSumDef_74 (fun i => (cc r ε i).eval₂ σ (x : ℂ)) aux_sym_2758 (fun j => y j ^ q)).re := by
    intro r ε q x
    rw [h_step_21606, h_step_16059 r ε x _ (of_complex_lem_261 hy q), Complex.ofReal_re, Complex.re_sum]
    have h2 : ∀ s, complexProdDef_11 (fun j => y j ^ q) (E s) = σ (μ s ^ L) ^ q := fun s => by
      rw [eq_of_complex_lem_36, h_step_31467]
    simp only [h2]
    ring
  have h_step_39626 : ∀ r ε, r < L → ε < 2 → ∀ s j, numberFieldDef_78 ((c r ε s).coeff j) ≤
      ((2 * h + 2 * h * auxDef_661 (Module.finrank ℚ K) + 2 : ℕ) : ℝ) := by
    intro r ε hr hε s j
    have h_step_54832 : (r : ℝ) ≤ auxDef_661 (Module.finrank ℚ K) := by exact_mod_cast hr.le.trans h_step_36174
    have aux_sym_3785 : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    have h_step_24058 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    rw [hc]; dsimp only
    split_ifs
    · rw [coeff_mul_C]
      have h1 := le_of_number_field_lem_16 ((P s).coeff j) (β s ^ ε * μ s ^ r)
      have h2 := le_of_number_field_lem_16 (β s ^ ε) (μ s ^ r)
      rw [eq_of_number_field_lem_56, eq_of_number_field_lem_56] at h2
      have h3 := h_step_27654 s
      have h4 := h_step_35345 s j
      have h5 := h_step_51269 s
      have aux_sym_10106 := aux_sym_8602 (β s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
        mul_le_mul_of_nonneg_right aux_sym_3785 aux_sym_10106,
        mul_le_mul_of_nonneg_right h_step_54832 (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [coeff_zero, aux_eq_zero_lem_2119]; positivity
  have h_step_41959 : ∀ r ε s, (c r ε s).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree := by
    intro r ε s
    rw [hc]; dsimp only
    split_ifs
    · exact (natDegree_mul_C_le _ _).trans (Finset.le_sup (f := fun i => (P i).natDegree)
        (Finset.mem_univ s))
    · rw [natDegree_zero]; exact Nat.zero_le _
  refine ⟨L, cc, aux_sym_2758, y, h_step_14704, h_step_36174, hy, ?_, ?_, ?_, ?_, aux_sym_4336, ?_, ?_⟩
  · intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact h_step_49124 _ _
    · rw [Pi.neg_apply, abs_neg]; exact h_step_49124 _ _
  · intro r ε hr hε i j
    rw [hcc]; dsimp only
    split_ifs
    · exact h_step_39626 r ε hr hε _ j
    · rw [coeff_map, h_step_37908]; exact h_step_39626 r ε hr hε _ j
  · intro r ε i
    rw [hcc]; dsimp only
    split_ifs
    · exact h_step_41959 r ε _
    · exact natDegree_map_le.trans (h_step_41959 r ε _)
  · intro r ε x z hz
    rw [h_step_16059 r ε x z hz, Complex.ofReal_im]
  · intro r ε q x hg
    rw [aux_sym_4336]
    exact mul_nonneg (div_nonneg (pow_nonneg (sq_nonneg _) _) two_pos.le)
      (hg _ (of_complex_lem_261 hy q))
  · rintro ⟨X, hX⟩ r ε
    filter_upwards [Filter.eventually_ge_atTop X] with x hx z hz
    rw [h_step_16059 r ε x z hz, Complex.ofReal_re]
    by_contra hneg
    obtain ⟨G, h_step_15761⟩ : ∃ G : ℝ,
        G = ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * complexProdDef_11 z (E s)).re := ⟨_, rfl⟩
    have hG : G < 0 := by rw [h_step_15761]; have := not_le.1 hneg; linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ s, ‖(c r ε s).eval₂ σ (x : ℂ)‖ := ⟨_, rfl⟩
    have aux_sym_7333 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun s _ => norm_nonneg _
    obtain ⟨k, hk⟩ := exists_nat_gt (M / -G)
    have h_step_17142 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg aux_sym_7333 (by linarith)) hk
    obtain ⟨q, hq⟩ := h_step_39047 z hz k (by exact_mod_cast h_step_17142)
    have h_step_18966 : ‖∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q -
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * complexProdDef_11 z (E s)‖ ≤ M * (1 / k) := by
      rw [← Finset.sum_sub_distrib, hM, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hq s).le (norm_nonneg _)
    have h_step_642 : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * complexProdDef_11 z (E s)).re = G := by
      rw [h_step_15761, Complex.re_sum]
    have aux_sym_8919 := (Complex.re_le_norm _).trans h_step_18966
    rw [Complex.sub_re, h_step_642] at aux_sym_8919
    have hMk : M * (1 / (k : ℝ)) < -G := by
      rw [mul_one_div, div_lt_iff₀ h_step_17142]
      rw [div_lt_iff₀ (neg_pos.2 hG)] at hk
      linarith
    have hS : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re < 0 := by linarith
    have hV := hX x hx (2 * (L * q + r) + ε)
    rw [h_step_21606] at hV
    rcases eq_or_ne (aux_sym_10675 (fun i => σ (β i))) 0 with h_step_12408 | h_step_12408
    · have h_step_41509 : G = 0 := by
        rw [h_step_15761]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hs : ¬ ‖σ (β s)‖ = aux_sym_10675 (fun i => σ (β i)) := by
          rw [h_step_12408]; exact norm_ne_zero_iff.2 (h_step_17872 s)
        simp [hc, hs]
      linarith
    · have h_step_2433 : 0 < aux_sym_10675 (fun i => σ (β i)) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h_step_12408))
      exact absurd hV (not_le.2 (mul_neg_of_pos_of_neg (pow_pos h_step_2433 _) hS))

end aux_sym_5167.AuxNs191.AuxNs80
