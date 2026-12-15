import Proofs.CoreArithmetic.PositivityRecurrence
import Proofs.AbelianHeights.PositivityAbelianHeights464

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 NumberField

private theorem abelian_heights_eq_lem_2670 {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) :
    prodDef_58 x (-b) = (prodDef_58 x b)⁻¹ := by
  simp [prodDef_58, zpow_neg, Finset.prod_inv_distrib]

private theorem abelian_heights_eq_lem_100 {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) (q : ℕ) :
    prodDef_58 (fun j => x j ^ q) b = prodDef_58 x b ^ q := by
  simp only [prodDef_58, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast (x j ^ b j), ← zpow_mul, ← zpow_mul, mul_comm]

private theorem norm_eq_lem_32 {n : ℕ} {x : Fin n → ℂ} (hx : IsNormEqPred x)
    (b : Fin n → ℤ) : ‖prodDef_58 x b‖ = 1 := by
  rw [prodDef_58, norm_prod]
  exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, hx j, one_zpow]

private theorem abelian_heights_eq_lem_856 {n : ℕ} {x : Fin n → ℂ} (hx : IsNormEqPred x)
    (b : Fin n → ℤ) : starRingEnd ℂ (prodDef_58 x b) = prodDef_58 x (-b) := by
  rw [abelian_heights_eq_lem_2670, Complex.inv_eq_conj (norm_eq_lem_32 hx b)]

private theorem abelian_heights_eq_lem_1004 {n : ℕ} {x : Fin n → ℂ} (hx : IsNormEqPred x) (q : ℕ) :
    IsNormEqPred (fun j => x j ^ q) := fun j => by
  simp only [norm_pow, hx j, one_pow]

private theorem abelian_heights_lt_lem_2 {n s : ℕ} (hsn : s ≤ n) (x : Fin n → ℂ) (b : Fin s → ℤ) :
    prodDef_58 x (fun i : Fin n => if hi : (i : ℕ) < s then b ⟨i, hi⟩ else 0) =
      prodDef_58 (fun i : Fin s => x (Fin.castLE hsn i)) b := by
  unfold prodDef_58
  have hsub : (Finset.univ : Finset (Fin s)).map ⟨Fin.castLE hsn, Fin.castLE_injective hsn⟩ ⊆
      (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub, Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  · intro i _ hi
    have hnot : ¬ (i : ℕ) < s := fun h =>
      hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

private theorem abelian_heights_prop_of_sum_lem_4 {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ i, f i = ∑ s : Fin n, (f ⟨s, by have := s.isLt; omega⟩ +
      f ⟨n + s, by have := s.isLt; omega⟩) := by
  rw [← Fin.sum_congr' f (two_mul n).symm, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

private theorem sum_eq_lem_2444 {n : ℕ} (a : Fin n → ℂ) (E : Fin n → Fin n → ℤ)
    {x : Fin n → ℂ} (hx : IsNormEqPred x) :
    ∑ s, (a s * prodDef_58 x (E s) + starRingEnd ℂ (a s) * prodDef_58 x (-E s)) =
      ((2 * ∑ s, (a s * prodDef_58 x (E s)).re : ℝ) : ℂ) := by
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← abelian_heights_eq_lem_856 hx, ← map_mul, Complex.add_conj]
  push_cast
  ring

private theorem abelian_heights_le_lem_124 {K : Type} [Field K] [NumberField K] (a b : K) :
    wittSubspaceDef_416 (a * b) ≤ wittSubspaceDef_416 a + wittSubspaceDef_416 b :=
  (abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248 K a b).1

private theorem log_le_lem_1284 {K : Type} [Field K] [NumberField K] (a b : K) :
    wittSubspaceDef_416 (a + b) ≤ wittSubspaceDef_416 a + wittSubspaceDef_416 b + Real.log 2 :=
  (abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248 K a b).2

private theorem abs_eq_lem_868 {K : Type} [Field K] [NumberField K] (a : K) (i : ℤ) :
    wittSubspaceDef_416 (a ^ i) = |(i : ℝ)| * wittSubspaceDef_416 a :=
  log_height_eq_lem_18 abelian_heights_eq_lem_248 K a i

private theorem abelian_heights_eq_lem_2638 {K : Type} [Field K] [NumberField K] (a : K) (k : ℕ) :
    wittSubspaceDef_416 (a ^ k) = k * wittSubspaceDef_416 a := by
  simpa using abs_eq_lem_868 a k

private theorem abelian_heights_eq_lem_678 {K : Type} [Field K] [NumberField K] (a : K) :
    wittSubspaceDef_416 a⁻¹ = wittSubspaceDef_416 a := by
  simpa using abs_eq_lem_868 a (-1)

private theorem log_height_eq_zero_lem_44 {K : Type} [Field K] [NumberField K] : wittSubspaceDef_416 (0 : K) = 0 := by
  rw [abelian_heights_eq_lem_248.1 K, Height.logHeight₁_zero, zero_div]

private theorem abelian_heights_eq_zero_lem_36 {K : Type} [Field K] [NumberField K] :
    wittSubspaceDef_416 (-1 : K) = 0 := by
  rw [abelian_heights_eq_lem_248.1 K, Height.logHeight₁_neg, Height.logHeight₁_one, zero_div]

private theorem exp_le_lem_622 (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

private theorem finrank_norm_le_lem_4 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (w : K)
    (hw : w ≠ 1) (A : ℕ) (hA : wittSubspaceDef_416 w ≤ A) :
    1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1))) ≤ ‖σ w - 1‖ := by
  have coeff_ne_zero_of_val_lem : w - 1 ≠ 0 := sub_ne_zero.2 hw
  have hL := witt_subspace_eq_lem_2784 K σ (w - 1) coeff_ne_zero_of_val_lem
  have hh : wittSubspaceDef_416 (w - 1) ≤ A + Real.log 2 := by
    have h1 := log_le_lem_1284 w (-1)
    rw [← sub_eq_add_neg, abelian_heights_eq_zero_lem_36] at h1
    linarith
  rw [map_sub, map_one] at hL
  have diff_on_diff_exists_lem_8 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have sumDef_264 : formHeight ![w - 1] = wittSubspaceDef_416 (w - 1) := rfl
  calc 1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1)))
      ≤ 1 / Real.exp ((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (Real.exp_pos _) (exp_le_lem_622 _)
    _ = Real.exp (-((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ)) := by rw [Real.exp_neg, one_div]
    _ ≤ Real.exp (-((Module.finrank ℚ K : ℝ) * formHeight ![w - 1])) := by
        apply Real.exp_le_exp.2
        rw [sumDef_264]
        push_cast
        nlinarith
    _ ≤ ‖σ w - 1‖ := hL

private theorem abelian_heights_eq_lem_382 {K : Type} [Field K] (a : K) (L : ℕ) (c : ℤ) :
    (a ^ L) ^ c = (a ^ c) ^ L := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (a ^ c), ← zpow_mul, mul_comm]

private theorem prod_eq_lem_500 {K : Type} [Field K] {n : ℕ} (v : Fin n → K) (z : ℤ)
    (a : Fin n → ℤ) : ∏ j, v j ^ (z • a) j = (∏ j, v j ^ a j) ^ z := by
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem prod_lt_of_submodule_lem {K : Type} [Field K] {n r : ℕ} (v : Fin n → K)
    (core_arithmetic_eq_lem_15176 : ∀ j, v j ≠ 0) (b : Fin r → Fin n → ℤ)
    (hb : ∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ b i j) ^ m = 1) (c : Fin n → ℤ)
    (hc : c ∈ Submodule.span ℤ (Set.range b)) : ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1 := by
  let S : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {c | ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1}
      add_mem' := by
        rintro a a' ⟨m, hm, ha⟩ ⟨m', hm', ha'⟩
        refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
        have hsplit : ∏ j, v j ^ (a + a') j = (∏ j, v j ^ a j) * ∏ j, v j ^ a' j := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add₀ (core_arithmetic_eq_lem_15176 j)]
        rw [hsplit, mul_pow, pow_mul, ha, one_pow, one_mul, mul_comm m m', pow_mul, ha', one_pow]
      zero_mem' := ⟨1, one_pos, by simp⟩
      smul_mem' := by
        rintro z a ⟨m, hm, ha⟩
        refine ⟨m, hm, ?_⟩
        change (∏ j, v j ^ (z • a) j) ^ m = 1
        rw [prod_eq_lem_500, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha,
          one_zpow] }
  exact (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb i) :
    Submodule.span ℤ (Set.range b) ≤ S) hc

private theorem abelian_heights_lt_lem_128 {K : Type} [Field K] (u : K) (q : ℤ) (hq : q ≠ 0)
    (hu : ∃ m : ℕ, 0 < m ∧ (u ^ q) ^ m = 1) : ∃ m : ℕ, 0 < m ∧ u ^ m = 1 := by
  obtain ⟨m, hm, h1⟩ := hu
  refine ⟨q.natAbs * m, Nat.mul_pos (Int.natAbs_pos.2 hq) hm, ?_⟩
  rw [pow_mul]
  rcases Int.natAbs_eq q with hq' | hq'
  · rw [hq', zpow_natCast] at h1
    exact h1
  · rw [hq', zpow_neg, zpow_natCast, inv_pow, inv_eq_one] at h1
    exact h1


private theorem finrank_abs_exists_lem_4 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K)
    (h_ne_zero_hyp_1696 : ∀ s, β s ≠ 0) (h_step_hyp_57952 : ∀ s, wittSubspaceDef_416 (β s) ≤ h) :
    ∃ (L : ℕ) (E : Fin n → Fin n → ℤ) (y : Fin n → ℂ), 0 < L ∧
      L ≤ torsionBound (Module.finrank ℚ K) ∧ IsNormEqPred y ∧
      (∀ s j, |E s j| ≤ (linearRecurrenceDef_158 n (linearRecurrenceDef_194 n (Module.finrank ℚ K)
        (2 * h * torsionBound (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ s, σ ((β s * (τ (β s))⁻¹) ^ L) = prodDef_58 y (E s)) ∧
      ∀ z : Fin n → ℂ, IsNormEqPred z → ∀ k : ℕ, 0 < k → ∃ q : ℕ,
        ∀ s, ‖σ ((β s * (τ (β s))⁻¹) ^ L) ^ q - prodDef_58 z (E s)‖ < 1 / (k : ℝ) := by
  have h_step_hyp_54988 : FinrankStruct34 := combinatorics_graph_eq_lem_5240
  have core_arithmetic_eq_lem_21646 : FinrankSubmoduleAbsStruct :=
    witt_subspace_eq_lem_1494 combinatorics_graph_eq_lem_1032 finrank_ne_zero_lem_18 witt_subspace_eq_lem_1154
  have h_step_hyp_56614 : IsSubmoduleAbsIffPred12 := matrix_linear_eq_lem_9188
  have h_step_hyp_34406 : IsNormAbsExistsPred2 := core_arithmetic_eq_lem_13722
  have h_step_hyp_59074 : LogCardAbsStruct := witt_subspace_eq_lem_1154
  classical
  obtain ⟨L, h_le_hyp_4022, h_le_hyp_10150, h_step_hyp_50490⟩ := h_step_hyp_54988 K
  set Lt := torsionBound (Module.finrank ℚ K) with h_step_hyp_36974
  set h_step_hyp_56552 := 2 * h * Lt with h_step_hyp_21182
  have h_step_hyp_38728 : ∀ s, τ (β s) ≠ 0 := fun s => (map_ne_zero τ).2 (h_ne_zero_hyp_1696 s)
  have h_step_hyp_20204 : ∀ s, σ (β s) ≠ 0 := fun s => (map_ne_zero σ).2 (h_ne_zero_hyp_1696 s)
  have h_cont_hyp_180 : ∀ x : K, wittSubspaceDef_416 (τ x) = wittSubspaceDef_416 x := (h_step_hyp_59074 K).2.2.2.2.1 τ
  have h_finrank_le_hyp_46 : (L : ℝ) ≤ Lt := by exact_mod_cast h_le_hyp_10150
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (h_ne_zero_hyp_1696 s) (inv_ne_zero (h_step_hyp_38728 s))
  have h_lt_hyp_468 : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have h_step_hyp_60878 : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have h_norm_hyp_8 : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [h_step_hyp_60878, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (h_step_hyp_20204 s))]
  have h_step_hyp_31348 : ∀ s, wittSubspaceDef_416 (μ s) ≤ 2 * h := fun s => by
    have h1 := abelian_heights_le_lem_124 (β s) (τ (β s))⁻¹
    rw [abelian_heights_eq_lem_678, h_cont_hyp_180] at h1
    have := h_step_hyp_57952 s
    rw [hμs]; linarith
  have h_step_hyp_15926 : ∀ s, wittSubspaceDef_416 (ν s) ≤ (h_step_hyp_56552 : ℝ) := fun s => by
    rw [hνs, abelian_heights_eq_lem_2638, h_step_hyp_21182]
    have h1 := h_step_hyp_31348 s
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L : (0 : ℝ) ≤ L),
      mul_le_mul_of_nonneg_right h_finrank_le_hyp_46 (by positivity : (0 : ℝ) ≤ 2 * h)]
  obtain ⟨r, b, h_le_hyp_3448, h_mvpoly_poly_hyp_88, h_eq_hyp_8328⟩ := core_arithmetic_eq_lem_21646 K n ν h_step_hyp_56552 h_lt_hyp_468 h_step_hyp_15926
  have h_step_hyp_11462 : IsNormEqPred (fun j => σ (ν j)) := fun j => by
    change ‖σ (ν j)‖ = 1
    rw [hνs, map_pow, norm_pow, h_norm_hyp_8, one_pow]
  have hmono : ∀ c : Fin n → ℤ, prodDef_58 (fun j => σ (ν j)) c = σ (∏ j, ν j ^ c j) :=
    fun c => by simp [prodDef_58, map_prod, map_zpow₀]
  have h_step_hyp_8952 : ∀ c : Fin n → ℤ, ∏ j, ν j ^ c j = (∏ j, μ j ^ c j) ^ L := fun c => by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by rw [hνs, abelian_heights_eq_lem_382]
  have hiff : ∀ c : Fin n → ℤ, prodDef_58 (fun j => σ (ν j)) c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b) := by
    intro c
    constructor
    · intro h1
      rw [hmono, ← map_one σ] at h1
      exact h_eq_hyp_8328 c ⟨1, one_pos, by rw [σ.injective h1, one_pow]⟩
    · rintro ⟨q, hq, hmem⟩
      obtain ⟨M, hM, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := abelian_heights_lt_lem_128 (∏ j, ν j ^ c j) q hq
        (by rw [← prod_eq_lem_500]; exact prod_lt_of_submodule_lem ν h_lt_hyp_468 b h_mvpoly_poly_hyp_88 _ hmem)
      have h_step_hyp_14332 := h_step_hyp_50490 (∏ j, μ j ^ c j)
        ⟨L * M, Nat.mul_pos h_le_hyp_4022 hM, by rw [pow_mul, ← h_step_hyp_8952, witt_subspace_prop_of_mvpoly_poly_lem_138]⟩
      rw [hmono, h_step_hyp_8952, h_step_hyp_14332, map_one]
  obtain ⟨IsMatrixSumEqPred2, B, y, hsn, hy, h_step_hyp_48686, h_step_hyp_22768, h_sum_hyp_196⟩ :=
    h_step_hyp_56614 n (fun j => σ (ν j)) h_step_hyp_11462 r (linearRecurrenceDef_194 n (Module.finrank ℚ K) h_step_hyp_56552) b h_le_hyp_3448 hiff
  obtain ⟨E, hE⟩ : ∃ E : Fin n → Fin n → ℤ,
      E = fun j (i : Fin n) => if hi : (i : ℕ) < IsMatrixSumEqPred2 then B j ⟨i, hi⟩ else 0 := ⟨_, rfl⟩
  have h_mono_hyp_18 : ∀ (x : Fin n → ℂ) j, prodDef_58 x (E j) =
      prodDef_58 (fun i : Fin IsMatrixSumEqPred2 => x (Fin.castLE hsn i)) (B j) := fun x j => by
    rw [hE]; exact abelian_heights_lt_lem_2 hsn x (B j)
  obtain ⟨y', hy'⟩ : ∃ y' : Fin n → ℂ,
      y' = fun (i : Fin n) => if hi : (i : ℕ) < IsMatrixSumEqPred2 then y ⟨i, hi⟩ else 1 := ⟨_, rfl⟩
  have h_eq_hyp_2894 : (fun i : Fin IsMatrixSumEqPred2 => y' (Fin.castLE hsn i)) = y := funext fun i => by
    simp [hy', i.2]
  have h_step_hyp_51216 : IsNormEqPred y' := fun i => by
    rw [hy']
    by_cases hi : (i : ℕ) < IsMatrixSumEqPred2
    · simp only [hi, dite_true]; exact hy _
    · simp [hi]
  have h_step_hyp_35664 : ∀ j, σ (ν j) = prodDef_58 y' (E j) := fun j => by
    rw [h_mono_hyp_18, h_eq_hyp_2894]; exact h_step_hyp_22768 j
  have h_abs_le_hyp_220 : ∀ j i, |E j i| ≤
      (linearRecurrenceDef_158 n (linearRecurrenceDef_194 n (Module.finrank ℚ K) h_step_hyp_56552) : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact h_step_hyp_48686 _ _
    · simp
  refine ⟨L, E, y', h_le_hyp_4022, h_le_hyp_10150, h_step_hyp_51216, h_abs_le_hyp_220, fun s => by rw [← hμs, ← hνs]; exact h_step_hyp_35664 s, ?_⟩
  intro z hz k core_arithmetic_exists_lem_758
  have h_step_hyp_42404 : ∀ c' : Fin n → ℤ, prodDef_58 (fun j => σ (ν j)) c' = 1 →
      prodDef_58 (fun j => prodDef_58 z (E j)) c' = 1 := by
    intro c' hc'
    have hres : IsNormEqPred (fun i : Fin IsMatrixSumEqPred2 => z (Fin.castLE hsn i)) := fun i => hz _
    have h1 := h_sum_hyp_196 _ hres c' hc'
    simpa only [h_mono_hyp_18] using h1
  have h_eq_hyp_2158 := h_step_hyp_59074 K
  set κ := 3 ^ (Module.finrank ℚ K * (n * linearRecurrenceDef_128 n k * h_step_hyp_56552 + 1)) with h_step_hyp_31482
  have h_eq_hyp_7418 : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ linearRecurrenceDef_128 n k) →
      prodDef_58 (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖prodDef_58 (fun j => σ (ν j)) c' - 1‖ := by
    intro c' h_norm_hyp_38 coeff_ne_zero_of_val_lem
    rw [hmono] at coeff_ne_zero_of_val_lem ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => coeff_ne_zero_of_val_lem (by rw [h1, map_one])
    have infPlaceFinPlaceDiscrDef : ∀ x : K, 0 ≤ wittSubspaceDef_416 x := h_eq_hyp_2158.2.2.1
    have h_step_hyp_18508 : wittSubspaceDef_416 (∏ j, ν j ^ c' j) ≤ ((n * linearRecurrenceDef_128 n k * h_step_hyp_56552 : ℕ) : ℝ) := by
      refine (h_eq_hyp_2158.2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
      calc ∑ j, wittSubspaceDef_416 (ν j ^ c' j)
          ≤ ∑ _j : Fin n, ((linearRecurrenceDef_128 n k : ℝ) * (h_step_hyp_56552 : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_eq_lem_868]
            have h1 : |((c' j : ℤ) : ℝ)| ≤ linearRecurrenceDef_128 n k := by exact_mod_cast h_norm_hyp_38 j
            exact mul_le_mul h1 (h_step_hyp_15926 j) (infPlaceFinPlaceDiscrDef _) (Nat.cast_nonneg _)
        _ = ((n * linearRecurrenceDef_128 n k * h_step_hyp_56552 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have h2 := finrank_norm_le_lem_4 σ _ hw1 _ h_step_hyp_18508
    rw [h_step_hyp_31482]
    push_cast
    exact h2
  have h_le_hyp_5262 : 0 < κ := by rw [h_step_hyp_31482]; positivity
  have hzt : IsNormEqPred (fun j => prodDef_58 z (E j)) := fun j => norm_eq_lem_32 hz _
  obtain ⟨q, -, -, hqz⟩ := h_step_hyp_34406 n (fun j => σ (ν j)) (fun j => prodDef_58 z (E j))
    h_step_hyp_11462 hzt h_step_hyp_42404 k κ core_arithmetic_exists_lem_758 h_le_hyp_5262 h_eq_hyp_7418 0
  exact ⟨q, fun s => by rw [← hμs, ← hνs]; exact hqz s⟩

private theorem abelian_heights_eq_lem_2458 (p b μ R : ℂ) (hb : b ^ 2 = R ^ 2 * μ) (L q r ε : ℕ) :
    p * b ^ (2 * (L * q + r) + ε) = (R ^ 2) ^ (L * q + r) * (p * (b ^ ε * μ ^ r) * (μ ^ L) ^ q) := by
  rw [pow_add b, pow_mul b, hb, mul_pow, pow_add μ (L * q) r, pow_mul μ]
  ring

open Polynomial in
theorem finrank_abs_exists_of_coeff_lem {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K)
    (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K) (P : Fin n → K[X])
    (h_ne_zero_hyp_1696 : ∀ i, β i ≠ 0) (h_step_hyp_57952 : ∀ i, wittSubspaceDef_416 (β i) ≤ h)
    (h_step_hyp_40060 : ∀ i j, wittSubspaceDef_416 ((P i).coeff j) ≤ h) :
    ∃ (L : ℕ) (c : ℕ → ℕ → Fin (2 * n) → K[X]) (E : Fin (2 * n) → Fin n → ℤ) (y : Fin n → ℂ),
      0 < L ∧ L ≤ torsionBound (Module.finrank ℚ K) ∧ IsNormEqPred y ∧
      (∀ i j, |E i j| ≤ (linearRecurrenceDef_158 n (linearRecurrenceDef_194 n (Module.finrank ℚ K)
          (2 * h * torsionBound (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ r ε, r < L → ε < 2 → ∀ i j, wittSubspaceDef_416 ((c r ε i).coeff j) ≤
          ((2 * h + 2 * h * torsionBound (Module.finrank ℚ K) + 2 : ℕ) : ℝ)) ∧
      (∀ r ε i, (c r ε i).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree) ∧
      (∀ r ε (x : ℝ) z, IsNormEqPred z →
          (sumDef_626 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).im = 0) ∧
      (∀ r ε q (x : ℝ), dominantPart (fun i => σ (β i)) (fun i => (P i).map σ) x
          (2 * (L * q + r) + ε) = (dominantModulus (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
            (sumDef_626 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E (fun j => y j ^ q)).re) ∧
      (∀ r ε q (x : ℝ), (∀ z, IsNormEqPred z →
          0 ≤ (sumDef_626 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) →
          0 ≤ dominantPart (fun i => σ (β i)) (fun i => (P i).map σ) x (2 * (L * q + r) + ε)) ∧
      (IsStableClass (fun i => σ (β i)) (fun i => (P i).map σ) → ∀ r ε,
        ∀ᶠ x : ℝ in Filter.atTop, ∀ z, IsNormEqPred z →
          0 ≤ (sumDef_626 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) := by
  classical
  have h_step_hyp_59074 : LogCardAbsStruct := witt_subspace_eq_lem_1154
  obtain ⟨L, E, y, h_le_hyp_4022, h_le_hyp_10150, hy, h_abs_le_hyp_220, h_step_hyp_35664, h_cont_eq_hyp⟩ :=
    finrank_abs_exists_lem_4 σ τ hτ n h β h_ne_zero_hyp_1696 h_step_hyp_57952
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  simp only [← hμs] at h_step_hyp_35664 h_cont_eq_hyp
  have h_step_hyp_20204 : ∀ s, σ (β s) ≠ 0 := fun s => (_root_.map_ne_zero σ).2 (h_ne_zero_hyp_1696 s)
  have h_cont_hyp_180 : ∀ x : K, wittSubspaceDef_416 (τ x) = wittSubspaceDef_416 x := (h_step_hyp_59074 K).2.2.2.2.1 τ
  have infPlaceFinPlaceDiscrDef : ∀ x : K, 0 ≤ wittSubspaceDef_416 x := (h_step_hyp_59074 K).2.2.1
  have h_step_hyp_60878 : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, _root_.map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have hsq : ∀ s, ‖σ (β s)‖ = dominantModulus (fun i => σ (β i)) →
      σ (β s) ^ 2 = (dominantModulus (fun i => σ (β i)) : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (β s)) ≠ 0 := (_root_.map_ne_zero _).2 (h_step_hyp_20204 s)
    have hm : σ (β s) * starRingEnd ℂ (σ (β s)) =
        (dominantModulus (fun i => σ (β i)) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [h_step_hyp_60878, ← hm]
    field_simp
  have h_step_hyp_31348 : ∀ s, wittSubspaceDef_416 (μ s) ≤ 2 * h := fun s => by
    have h1 := abelian_heights_le_lem_124 (β s) (τ (β s))⁻¹
    rw [abelian_heights_eq_lem_678, h_cont_hyp_180] at h1
    have := h_step_hyp_57952 s
    rw [hμs]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → Fin n → K[X], c = fun r ε s =>
      if ‖σ (β s)‖ = dominantModulus (fun i => σ (β i)) then P s * C (β s ^ ε * μ s ^ r)
      else 0 := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℕ → ℕ → Fin (2 * n) → K[X], cc = fun r ε (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c r ε ⟨i, hi⟩
      else (c r ε ⟨i - n, by have := i.isLt; omega⟩).map τ := ⟨_, rfl⟩
  obtain ⟨complexAnalyticDef_42, hee⟩ : ∃ complexAnalyticDef_42 : Fin (2 * n) → Fin n → ℤ, complexAnalyticDef_42 = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have hcomp : σ.comp τ = (starRingEnd ℂ).comp σ := RingHom.ext fun a => by simp [hτ]
  have hconj : ∀ (p : K[X]) (x : ℝ),
      (p.map τ).eval₂ σ (x : ℂ) = starRingEnd ℂ (p.eval₂ σ (x : ℂ)) := by
    intro p x
    rw [eval₂_map, hcomp, Polynomial.hom_eval₂, Complex.conj_ofReal]
  have h_step_hyp_18170 : ∀ r ε (x : ℝ) (z : Fin n → ℂ), IsNormEqPred z →
      sumDef_626 (fun i => (cc r ε i).eval₂ σ (x : ℂ)) complexAnalyticDef_42 z =
        ((2 * ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * prodDef_58 z (E s)).re : ℝ) : ℂ) := by
    intro r ε x z hz
    rw [← sum_eq_lem_2444 _ E hz, sumDef_626, abelian_heights_prop_of_sum_lem_4]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : ¬ (n + (s : ℕ) < n) := by omega
    simp [hcc, hee, h1, s.2, hconj]
  have h_le_hyp_10642 : ∀ r ε q (x : ℝ), ∑ i ∈ dominantIndices (fun i => σ (β i)),
      ((P i).map σ).eval (x : ℂ) * σ (β i) ^ (2 * (L * q + r) + ε) =
      ((dominantModulus (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) *
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q := by
    intro r ε q x
    rw [dominantIndices, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    beta_reduce
    by_cases hs : ‖σ (β s)‖ = dominantModulus (fun i => σ (β i))
    · rw [if_pos hs, if_pos hs, eval_map, eval₂_mul, eval₂_C]
      simp only [_root_.map_mul, _root_.map_pow]
      rw [abelian_heights_eq_lem_2458 _ _ _ _ (hsq s hs)]
    · simp [hs]
  have h_step_hyp_24388 : ∀ r ε q (x : ℝ), dominantPart (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (dominantModulus (fun i => σ (β i)) ^ 2) ^ (L * q + r) *
        (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re := by
    intro r ε q x
    simp only [dominantPart]
    rw [h_le_hyp_10642 r ε q x]
    have h1 : ((dominantModulus (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) =
        (((dominantModulus (fun i => σ (β i)) ^ 2) ^ (L * q + r) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have sumDef_264 : ∀ r ε q (x : ℝ), dominantPart (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (dominantModulus (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
        (sumDef_626 (fun i => (cc r ε i).eval₂ σ (x : ℂ)) complexAnalyticDef_42 (fun j => y j ^ q)).re := by
    intro r ε q x
    rw [h_step_hyp_24388, h_step_hyp_18170 r ε x _ (abelian_heights_eq_lem_1004 hy q), Complex.ofReal_re, Complex.re_sum]
    have h2 : ∀ s, prodDef_58 (fun j => y j ^ q) (E s) = σ (μ s ^ L) ^ q := fun s => by
      rw [abelian_heights_eq_lem_100, h_step_hyp_35664]
    simp only [h2]
    ring
  have h_le_hyp_11060 : ∀ r ε, r < L → ε < 2 → ∀ s j, wittSubspaceDef_416 ((c r ε s).coeff j) ≤
      ((2 * h + 2 * h * torsionBound (Module.finrank ℚ K) + 2 : ℕ) : ℝ) := by
    intro r ε hr hε s j
    have h_finrank_lt_hyp_32 : (r : ℝ) ≤ torsionBound (Module.finrank ℚ K) := by exact_mod_cast hr.le.trans h_le_hyp_10150
    have prop_fld_734 : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    have h_le_hyp_6706 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    rw [hc]; dsimp only
    split_ifs
    · rw [coeff_mul_C]
      have h1 := abelian_heights_le_lem_124 ((P s).coeff j) (β s ^ ε * μ s ^ r)
      have h2 := abelian_heights_le_lem_124 (β s ^ ε) (μ s ^ r)
      rw [abelian_heights_eq_lem_2638, abelian_heights_eq_lem_2638] at h2
      have h3 := h_step_hyp_31348 s
      have h4 := h_step_hyp_40060 s j
      have h5 := h_step_hyp_57952 s
      have core_arithmetic_eq_lem_23628 := infPlaceFinPlaceDiscrDef (β s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
        mul_le_mul_of_nonneg_right prop_fld_734 core_arithmetic_eq_lem_23628,
        mul_le_mul_of_nonneg_right h_finrank_lt_hyp_32 (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [coeff_zero, log_height_eq_zero_lem_44]; positivity
  have h_step_hyp_47460 : ∀ r ε s, (c r ε s).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree := by
    intro r ε s
    rw [hc]; dsimp only
    split_ifs
    · exact (natDegree_mul_C_le _ _).trans (Finset.le_sup (f := fun i => (P i).natDegree)
        (Finset.mem_univ s))
    · rw [natDegree_zero]; exact Nat.zero_le _
  refine ⟨L, cc, complexAnalyticDef_42, y, h_le_hyp_4022, h_le_hyp_10150, hy, ?_, ?_, ?_, ?_, sumDef_264, ?_, ?_⟩
  · intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact h_abs_le_hyp_220 _ _
    · rw [Pi.neg_apply, abs_neg]; exact h_abs_le_hyp_220 _ _
  · intro r ε hr hε i j
    rw [hcc]; dsimp only
    split_ifs
    · exact h_le_hyp_11060 r ε hr hε _ j
    · rw [coeff_map, h_cont_hyp_180]; exact h_le_hyp_11060 r ε hr hε _ j
  · intro r ε i
    rw [hcc]; dsimp only
    split_ifs
    · exact h_step_hyp_47460 r ε _
    · exact natDegree_map_le.trans (h_step_hyp_47460 r ε _)
  · intro r ε x z hz
    rw [h_step_hyp_18170 r ε x z hz, Complex.ofReal_im]
  · intro r ε q x hg
    rw [sumDef_264]
    exact mul_nonneg (div_nonneg (pow_nonneg (sq_nonneg _) _) two_pos.le)
      (hg _ (abelian_heights_eq_lem_1004 hy q))
  · rintro ⟨X, hX⟩ r ε
    filter_upwards [Filter.eventually_ge_atTop X] with x hx z hz
    rw [h_step_hyp_18170 r ε x z hz, Complex.ofReal_re]
    by_contra hneg
    obtain ⟨G, h_step_hyp_17858⟩ : ∃ G : ℝ,
        G = ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * prodDef_58 z (E s)).re := ⟨_, rfl⟩
    have hG : G < 0 := by rw [h_step_hyp_17858]; have := not_le.1 hneg; linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ s, ‖(c r ε s).eval₂ σ (x : ℂ)‖ := ⟨_, rfl⟩
    have prop_fld_1538 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun s _ => norm_nonneg _
    obtain ⟨k, hk⟩ := exists_nat_gt (M / -G)
    have h_lt_hyp_660 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg prop_fld_1538 (by linarith)) hk
    obtain ⟨q, hq⟩ := h_cont_eq_hyp z hz k (by exact_mod_cast h_lt_hyp_660)
    have h_eq_hyp_3334 : ‖∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q -
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * prodDef_58 z (E s)‖ ≤ M * (1 / k) := by
      rw [← Finset.sum_sub_distrib, hM, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hq s).le (norm_nonneg _)
    have h_sum_eq_hyp : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * prodDef_58 z (E s)).re = G := by
      rw [h_step_hyp_17858, Complex.re_sum]
    have core_arithmetic_eq_of_has_deriv_lem_2 := (Complex.re_le_norm _).trans h_eq_hyp_3334
    rw [Complex.sub_re, h_sum_eq_hyp] at core_arithmetic_eq_of_has_deriv_lem_2
    have hMk : M * (1 / (k : ℝ)) < -G := by
      rw [mul_one_div, div_lt_iff₀ h_lt_hyp_660]
      rw [div_lt_iff₀ (neg_pos.2 hG)] at hk
      linarith
    have hS : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re < 0 := by linarith
    have hV := hX x hx (2 * (L * q + r) + ε)
    rw [h_step_hyp_24388] at hV
    rcases eq_or_ne (dominantModulus (fun i => σ (β i))) 0 with h_step_hyp_14068 | h_step_hyp_14068
    · have h_ne_zero_hyp_1506 : G = 0 := by
        rw [h_step_hyp_17858]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hs : ¬ ‖σ (β s)‖ = dominantModulus (fun i => σ (β i)) := by
          rw [h_step_hyp_14068]; exact norm_ne_zero_iff.2 (h_step_hyp_20204 s)
        simp [hc, hs]
      linarith
    · have h_le_hyp_668 : 0 < dominantModulus (fun i => σ (β i)) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h_step_hyp_14068))
      exact absurd hV (not_le.2 (mul_neg_of_pos_of_neg (pow_pos h_le_hyp_668 _) hS))

end Arithmetic2.Roth.Positivity
