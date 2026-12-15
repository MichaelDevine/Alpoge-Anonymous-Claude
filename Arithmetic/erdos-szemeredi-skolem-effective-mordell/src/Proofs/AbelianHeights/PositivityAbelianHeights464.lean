import Proofs.CoreArithmetic.Subspace2CoreArithmeticEq
import Proofs.AbelianHeights.Subspace2LogHeightFinrank
import Proofs.AbelianHeights.Subspace2FinrankLt16
import Proofs.AbelianHeights.Subspace2LogHeightEq
import Proofs.WittSubspace.Subspace2WittSubspaceEqPart6

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 NumberField

def abelianHeightsDef_464 (n d h : ℕ) : ℕ :=
  let Lt := torsionBound d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := linearRecurrenceDef_18 d n (2 * n) (linearRecurrenceDef_158 n (linearRecurrenceDef_194 n d hν)) hc
  let k := 4 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (linearRecurrenceDef_210 n k (3 ^ (d * (n * linearRecurrenceDef_128 n k * hν + 1))) + 2)

def abelianHeightsDef_372 (n d h : ℕ) : ℕ :=
  let Lt := torsionBound d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  4 * linearRecurrenceDef_18 d n (2 * n) (linearRecurrenceDef_158 n (linearRecurrenceDef_194 n d hν)) hc * 3 ^ (d * h)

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

private theorem abelian_heights_lt_lem_126 {K : Type} [Field K] (σ : K →+* ℂ) (τ : K →+* K) {n : ℕ}
    (c : Fin n → K) (E : Fin n → Fin n → ℤ) (x : Fin n → ℂ) :
    sumDef_626
        (fun i : Fin (2 * n) => σ (if hi : (i : ℕ) < n then c ⟨i, hi⟩
          else τ (c ⟨i - n, by have := i.isLt; omega⟩)))
        (fun i : Fin (2 * n) => if hi : (i : ℕ) < n then E ⟨i, hi⟩
          else -E ⟨i - n, by have := i.isLt; omega⟩) x =
      ∑ s, (σ (c s) * prodDef_58 x (E s) + σ (τ (c s)) * prodDef_58 x (-E s)) := by
  rw [sumDef_626, abelian_heights_prop_of_sum_lem_4]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ¬ (n + (s : ℕ) < n) := by omega
  simp [h1, s.2]

private theorem abelian_heights_lt_lem_44 {N₀ L Lt q ρ ε W a r : ℕ} (hdm : 2 * L * a + r = N₀)
    (matrix_linear_eq_zero_lem_508 : 2 * L * (q + 1) ≤ 2 * L * (a + 1 + W)) (prop_fld_212 : L * (W + 1) ≤ Lt * (W + 1))
    (h_le_hyp_5044 : 1 ≤ Lt) (hρ : ρ + 1 ≤ L) (hε : ε ≤ 1) :
    2 * (L * q + ρ) + ε < N₀ + 2 * Lt * (W + 2) := by
  nlinarith

private theorem abelian_heights_le_lem_840 {N₀ L q ρ ε a r : ℕ} (hdm : 2 * L * a + r = N₀) (hr : r < 2 * L)
    (hm1 : 2 * L * (a + 1) ≤ 2 * L * q) : N₀ ≤ 2 * (L * q + ρ) + ε := by
  nlinarith

theorem finrank_exists_lem_12 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (α e : Fin n → K) (R : ℝ)
    (hα0 : ∀ s, α s ≠ 0) (h_log_height_hyp_10 : ∀ s, wittSubspaceDef_416 (α s) ≤ h) (h_step_hyp_53952 : ∀ s, wittSubspaceDef_416 (e s) ≤ h)
    (hneg : ∃ m₁, (normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) (N₀ : ℕ) :
    ∃ m, N₀ ≤ m ∧ m < N₀ + abelianHeightsDef_464 n (Module.finrank ℚ K) h ∧
      (normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R m).re ≤
        -(R ^ m) / abelianHeightsDef_372 n (Module.finrank ℚ K) h := by
  have h_step_hyp_54988 : FinrankStruct34 := combinatorics_graph_eq_lem_5240
  have core_arithmetic_eq_lem_21646 : FinrankSubmoduleAbsStruct :=
    witt_subspace_eq_lem_1494 combinatorics_graph_eq_lem_1032 finrank_ne_zero_lem_18 witt_subspace_eq_lem_1154
  have h_step_hyp_56614 : IsSubmoduleAbsIffPred12 := matrix_linear_eq_lem_9188
  have h_step_hyp_34406 : IsNormAbsExistsPred2 := core_arithmetic_eq_lem_13722
  have hMin : FinrankAbsStruct2 := abs_eq_lem_964 abs_eq_lem_910 combinatorics_graph_eq_lem_3506
    core_arithmetic_eq_lem_3382 card_eq_lem_588 witt_subspace_eq_lem_1238 witt_subspace_eq_lem_1154
  have h_step_hyp_59074 : LogCardAbsStruct := witt_subspace_eq_lem_1154
  classical
  obtain ⟨L, h_le_hyp_4022, h_le_hyp_10150, h_step_hyp_50490⟩ := h_step_hyp_54988 K
  set Lt := torsionBound (Module.finrank ℚ K) with h_step_hyp_36974
  set h_step_hyp_56552 := 2 * h * Lt with h_step_hyp_21182
  set Hc := 2 * h + 2 * h * Lt + 2 with h_step_hyp_56136
  set D₀ := linearRecurrenceDef_158 n (linearRecurrenceDef_194 n (Module.finrank ℚ K) h_step_hyp_56552) with h_step_hyp_27828
  set δ := linearRecurrenceDef_18 (Module.finrank ℚ K) n (2 * n) D₀ Hc with h_step_hyp_59250
  set k := 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 with h_step_hyp_5224
  set κ := 3 ^ (Module.finrank ℚ K * (n * linearRecurrenceDef_128 n k * h_step_hyp_56552 + 1)) with h_step_hyp_31482
  have h_step_hyp_62212 : ∀ s, σ (α s) ≠ 0 := fun s => (map_ne_zero σ).2 (hα0 s)
  have h_exists_hyp_336 : ∀ s, τ (α s) ≠ 0 := fun s => (map_ne_zero τ).2 (hα0 s)
  have h_cont_hyp_180 : ∀ x : K, wittSubspaceDef_416 (τ x) = wittSubspaceDef_416 x := (h_step_hyp_59074 K).2.2.2.2.1 τ
  have infPlaceFinPlaceDiscrDef : ∀ x : K, 0 ≤ wittSubspaceDef_416 x := (h_step_hyp_59074 K).2.2.1
  have h_finrank_le_hyp_46 : (L : ℝ) ≤ Lt := by exact_mod_cast h_le_hyp_10150
  have h_le_hyp_6706 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => α s * (τ (α s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = α s * (τ (α s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (hα0 s) (inv_ne_zero (h_exists_hyp_336 s))
  have h_lt_hyp_468 : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have h_step_hyp_60878 : ∀ s, σ (μ s) = σ (α s) / starRingEnd ℂ (σ (α s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have h_norm_hyp_8 : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [h_step_hyp_60878, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (h_step_hyp_62212 s))]
  have hsq : ∀ s, ‖σ (α s)‖ = R → σ (α s) ^ 2 = (R : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (α s)) ≠ 0 := (map_ne_zero _).2 (h_step_hyp_62212 s)
    have hm : σ (α s) * starRingEnd ℂ (σ (α s)) = (R : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [h_step_hyp_60878, ← hm]
    field_simp
  have h_step_hyp_31348 : ∀ s, wittSubspaceDef_416 (μ s) ≤ 2 * h := fun s => by
    have h1 := abelian_heights_le_lem_124 (α s) (τ (α s))⁻¹
    rw [abelian_heights_eq_lem_678, h_cont_hyp_180] at h1
    have := h_log_height_hyp_10 s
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
  have h_abs_le_hyp_220 : ∀ j i, |E j i| ≤ (D₀ : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact h_step_hyp_48686 _ _
    · simp
  obtain ⟨m₁, hm₁⟩ := hneg
  obtain ⟨ε, t₁, hε, rfl⟩ : ∃ ε t, ε < 2 ∧ m₁ = 2 * t + ε :=
    ⟨m₁ % 2, m₁ / 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod m₁ 2).symm⟩
  obtain ⟨ρ, q₁, hρ, rfl⟩ : ∃ ρ q, ρ < L ∧ t₁ = L * q + ρ :=
    ⟨t₁ % L, t₁ / L, Nat.mod_lt _ h_le_hyp_4022, (Nat.div_add_mod t₁ L).symm⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K,
      c = fun s => if ‖σ (α s)‖ = R then e s * α s ^ ε * μ s ^ ρ else 0 := ⟨_, rfl⟩
  have h_le_hyp_10642 : ∀ q, normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε) =
      ((R : ℂ) ^ 2) ^ (L * q + ρ) * ∑ s, σ (c s) * σ (ν s) ^ q := by
    intro q
    rw [normSumDef_4, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    by_cases hs : ‖σ (α s)‖ = R
    · simp only [hs, ↓reduceIte, map_mul, map_pow, hνs]
      rw [pow_add (σ (α s)), pow_mul (σ (α s)), hsq s hs, mul_pow, pow_add (σ (μ s)),
        pow_mul (σ (μ s))]
      ring
    · simp [hs]
  have h_step_hyp_58844 : ∀ q, (normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε)).re =
      (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [h_le_hyp_10642]
    have h1 : ((R : ℂ) ^ 2) ^ (L * q + ρ) = (((R ^ 2) ^ (L * q + ρ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have h_le_hyp_1782 : (∑ s, σ (c s) * σ (ν s) ^ q₁).re < 0 := by
    have h1 := hm₁
    rw [h_step_hyp_58844] at h1
    by_contra hcon
    push Not at hcon
    exact absurd h1 (not_lt.2 (mul_nonneg (pow_nonneg (sq_nonneg R) _) hcon))
  have hR : R ≠ 0 := by
    rintro rfl
    have h1 := hm₁
    rw [normSumDef_4, Finset.filter_false_of_mem (fun s _ => norm_ne_zero_iff.2 (h_step_hyp_62212 s)),
      Finset.sum_empty] at h1
    simp at h1
  have h_le_hyp_668 : 0 < R ^ 2 := lt_of_le_of_ne (sq_nonneg R) (Ne.symm (pow_ne_zero 2 hR))
  have hch : ∀ s, wittSubspaceDef_416 (c s) ≤ (Hc : ℝ) := fun s => by
    have h_step_hyp_37446 : (ρ : ℝ) ≤ L := by exact_mod_cast hρ.le
    have prop_fld_734 : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    rw [hc, h_step_hyp_56136]; dsimp only
    split_ifs
    · have h1 := abelian_heights_le_lem_124 (e s * α s ^ ε) (μ s ^ ρ)
      have h2 := abelian_heights_le_lem_124 (e s) (α s ^ ε)
      rw [abelian_heights_eq_lem_2638] at h1 h2
      have h3 := h_step_hyp_31348 s
      have h4 := h_step_hyp_53952 s
      have h5 := h_log_height_hyp_10 s
      have core_arithmetic_eq_lem_23628 := infPlaceFinPlaceDiscrDef (α s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ),
        mul_le_mul_of_nonneg_right prop_fld_734 core_arithmetic_eq_lem_23628,
        mul_le_mul_of_nonneg_right (h_step_hyp_37446.trans h_finrank_le_hyp_46) (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [log_height_eq_zero_lem_44]; positivity
  have h_norm_hyp_16 : ∀ s, ‖σ (c s)‖ ≤ (3 : ℝ) ^ (Module.finrank ℚ K * Hc) := fun s => by
    refine ((h_step_hyp_59074 K).2.2.2.2.2 σ (c s)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (exp_le_lem_622 (Module.finrank ℚ K * Hc))
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
    push_cast
    exact mul_le_mul_of_nonneg_left (hch s) core_arithmetic_exists_lem_828
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin (2 * n) → K, cc = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c ⟨i, hi⟩ else τ (c ⟨i - n, by have := i.isLt; omega⟩) :=
    ⟨_, rfl⟩
  obtain ⟨complexAnalyticDef_42, hee⟩ : ∃ complexAnalyticDef_42 : Fin (2 * n) → Fin n → ℤ, complexAnalyticDef_42 = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have h_step_hyp_18170 : ∀ x : Fin n → ℂ, IsNormEqPred x → sumDef_626 (fun i => σ (cc i)) complexAnalyticDef_42 x =
      ((2 * ∑ s, (σ (c s) * prodDef_58 x (E s)).re : ℝ) : ℂ) := fun x hx => by
    have h1 := abelian_heights_lt_lem_126 σ τ c E x
    simp_rw [hτ] at h1
    rw [hcc, hee]
    exact h1.trans (sum_eq_lem_2444 _ E hx)
  have h_abs_le_hyp_106 : ∀ i j, |complexAnalyticDef_42 i j| ≤ (D₀ : ℤ) := by
    intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact h_abs_le_hyp_220 _ _
    · rw [Pi.neg_apply, abs_neg]; exact h_abs_le_hyp_220 _ _
  have h_step_hyp_58910 : ∀ i, wittSubspaceDef_416 (cc i) ≤ (Hc : ℝ) := by
    intro i
    rw [hcc]; dsimp only
    split_ifs
    · exact hch _
    · rw [h_cont_hyp_180]; exact hch _
  have h_tendsto_hyp_40 : ∀ q : ℕ, ∑ s, (σ (c s) * prodDef_58 (fun i => y' i ^ q) (E s)).re =
      (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [abelian_heights_eq_lem_100, ← h_step_hyp_35664]
  rcases hMin K σ n (2 * n) D₀ Hc cc complexAnalyticDef_42 h_abs_le_hyp_106 h_step_hyp_58910
      (fun x hx => by rw [h_step_hyp_18170 x hx, Complex.ofReal_im]) with hpos | ⟨xs, hxs, h_step_hyp_48992⟩
  · exfalso
    have h1 := hpos _ (abelian_heights_eq_lem_1004 h_step_hyp_51216 q₁)
    rw [h_step_hyp_18170 _ (abelian_heights_eq_lem_1004 h_step_hyp_51216 q₁), Complex.ofReal_re, h_tendsto_hyp_40] at h1
    linarith
  have hxs' : 2 * (∑ s, σ (c s) * prodDef_58 xs (E s)).re ≤ -1 / (δ : ℝ) := by
    have h1 := h_step_hyp_48992
    rw [h_step_hyp_18170 xs hxs, Complex.ofReal_re, ← Complex.re_sum] at h1
    exact h1
  have hz : IsNormEqPred (fun j => prodDef_58 xs (E j)) := fun j => norm_eq_lem_32 hxs _
  have h_step_hyp_42404 : ∀ c' : Fin n → ℤ, prodDef_58 (fun j => σ (ν j)) c' = 1 →
      prodDef_58 (fun j => prodDef_58 xs (E j)) c' = 1 := by
    intro c' hc'
    have hres : IsNormEqPred (fun i : Fin IsMatrixSumEqPred2 => xs (Fin.castLE hsn i)) := fun i => hxs _
    have h1 := h_sum_hyp_196 _ hres c' hc'
    simpa only [h_mono_hyp_18] using h1
  have h_eq_hyp_7418 : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ linearRecurrenceDef_128 n k) →
      prodDef_58 (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖prodDef_58 (fun j => σ (ν j)) c' - 1‖ := by
    intro c' h_norm_hyp_38 coeff_ne_zero_of_val_lem
    rw [hmono] at coeff_ne_zero_of_val_lem ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => coeff_ne_zero_of_val_lem (by rw [h1, map_one])
    have h_step_hyp_18508 : wittSubspaceDef_416 (∏ j, ν j ^ c' j) ≤ ((n * linearRecurrenceDef_128 n k * h_step_hyp_56552 : ℕ) : ℝ) := by
      refine ((h_step_hyp_59074 K).2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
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
  have core_arithmetic_exists_lem_758 : 0 < k := by rw [h_step_hyp_5224]; exact Nat.succ_pos _
  have h_le_hyp_5262 : 0 < κ := by rw [h_step_hyp_31482]; positivity
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540, hqz⟩ := h_step_hyp_34406 n (fun j => σ (ν j)) (fun j => prodDef_58 xs (E j))
    h_step_hyp_11462 hz h_step_hyp_42404 k κ core_arithmetic_exists_lem_758 h_le_hyp_5262 h_eq_hyp_7418 (N₀ / (2 * L) + 1)
  have h_eq_hyp_3334 : ‖(∑ s, σ (c s) * σ (ν s) ^ q) - ∑ s, σ (c s) * prodDef_58 xs (E s)‖ ≤
      n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s, ‖σ (c s) * σ (ν s) ^ q - σ (c s) * prodDef_58 xs (E s)‖
        ≤ ∑ _s : Fin n, (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (h_norm_hyp_16 s) (hqz s).le (norm_nonneg _) (by positivity)
      _ = n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have core_arithmetic_eq_of_has_deriv_lem_2 := (Complex.re_le_norm _).trans h_eq_hyp_3334
  rw [Complex.sub_re] at core_arithmetic_eq_of_has_deriv_lem_2
  have prop_fld_1244 : (0 : ℝ) < δ := by
    rw [h_step_hyp_59250]; unfold linearRecurrenceDef_18; positivity
  have h_eq_hyp_322 : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) ≤ 1 / (2 * δ) := by
    have h_le_hyp_14672 : (k : ℝ) = 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by
      rw [h_step_hyp_5224]; push_cast; ring
    rw [h_le_hyp_14672]
    have hA : (0 : ℝ) ≤ 4 * n * 3 ^ (Module.finrank ℚ K * Hc) := by positivity
    have hpos : (0 : ℝ) < 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by positivity
    have h1 : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) *
        (1 / (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1))) =
        2 * n * 3 ^ (Module.finrank ℚ K * Hc) /
          (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1) := by
      ring
    rw [h1, div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  have h_le_hyp_4384 : (∑ s, σ (c s) * σ (ν s) ^ q).re ≤ -((1 / (δ : ℝ)) / 4) := by
    have h1 : 2 * (∑ s, σ (c s) * σ (ν s) ^ q).re ≤
        2 * (∑ s, σ (c s) * prodDef_58 xs (E s)).re +
          2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) := by linarith
    have h3 := hxs'
    have h5 : -1 / (δ : ℝ) = -(1 / δ) := by ring
    rw [h5] at h3
    have core_arithmetic_eq_lem_23628 : (1 : ℝ) / (2 * δ) = (1 / δ) / 2 := by ring
    linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s, ‖σ (α s)‖ = R := by
    by_contra hcon
    push Not at hcon
    have h1 := hm₁
    rw [normSumDef_4, Finset.filter_false_of_mem (fun s _ => hcon s), Finset.sum_empty] at h1
    simp at h1
  have h_le_hyp_13582 : R ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [← hs₀]
    refine ((h_step_hyp_59074 K).2.2.2.2.2 σ (α s₀)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (exp_le_lem_622 (Module.finrank ℚ K * h))
    push_cast
    exact mul_le_mul_of_nonneg_left (h_log_height_hyp_10 s₀) (Nat.cast_nonneg _)
  have h_finrank_le_hyp_164 : (1 : ℝ) ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := one_le_pow₀ (by norm_num)
  have h_le_hyp_6302 : R ^ ε ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    interval_cases ε
    · simpa using h_finrank_le_hyp_164
    · simpa using h_le_hyp_13582
  have h_le_hyp_8008 : abelianHeightsDef_372 n (Module.finrank ℚ K) h =
      4 * δ * 3 ^ (Module.finrank ℚ K * h) := by
    rw [h_step_hyp_59250, h_step_hyp_27828, h_step_hyp_56136, h_step_hyp_21182, h_step_hyp_36974]
    simp only [abelianHeightsDef_372]
  have h_lt_hyp_276 : (abelianHeightsDef_372 n (Module.finrank ℚ K) h : ℝ) =
      4 * δ * (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [h_le_hyp_8008]; push_cast; ring
  have hW : abelianHeightsDef_464 n (Module.finrank ℚ K) h = 2 * Lt * (linearRecurrenceDef_210 n k κ + 2) := by
    rw [h_step_hyp_31482, h_step_hyp_5224, h_step_hyp_59250, h_step_hyp_27828, h_step_hyp_56136, h_step_hyp_21182, h_step_hyp_36974]
    simp only [abelianHeightsDef_464]
  have hP : 0 < 2 * L := by omega
  have hdm := Nat.div_add_mod N₀ (2 * L)
  have absDef_164 := Nat.mod_lt N₀ hP
  have hm1 := Nat.mul_le_mul_left (2 * L) polynomial_rings_eq_lem_774
  have h_le_hyp_12590 : q + 1 ≤ N₀ / (2 * L) + 1 + linearRecurrenceDef_210 n k κ := norm_le_lem_540
  have matrix_linear_eq_zero_lem_508 := Nat.mul_le_mul_left (2 * L) h_le_hyp_12590
  have prop_fld_212 := Nat.mul_le_mul_right (linearRecurrenceDef_210 n k κ + 1) h_le_hyp_10150
  have h_le_hyp_5044 : 1 ≤ Lt := le_trans h_le_hyp_4022 h_le_hyp_10150
  refine ⟨2 * (L * q + ρ) + ε, ?_, ?_, ?_⟩
  · exact abelian_heights_le_lem_840 hdm absDef_164 hm1
  · rw [hW]
    exact abelian_heights_lt_lem_44 hdm matrix_linear_eq_zero_lem_508 prop_fld_212 h_le_hyp_5044 hρ (Nat.lt_succ_iff.1 hε)
  · have h_eq_hyp_1520 : 0 < (R ^ 2) ^ (L * q + ρ) := pow_pos h_le_hyp_668 _
    have hb := mul_le_mul_of_nonneg_left h_le_hyp_6302
      (mul_nonneg h_eq_hyp_1520.le (mul_pos (by norm_num : (0 : ℝ) < 4) prop_fld_1244).le)
    rw [h_step_hyp_58844]
    calc (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re
        ≤ (R ^ 2) ^ (L * q + ρ) * -((1 / (δ : ℝ)) / 4) :=
          mul_le_mul_of_nonneg_left h_le_hyp_4384 h_eq_hyp_1520.le
      _ = -((R ^ 2) ^ (L * q + ρ) / (4 * δ)) := by ring
      _ ≤ -((R ^ 2) ^ (L * q + ρ) * R ^ ε / (4 * δ * 3 ^ (Module.finrank ℚ K * h))) := by
          rw [neg_le_neg_iff, div_le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) prop_fld_1244)
            (pow_pos (by norm_num : (0 : ℝ) < 3) _)) (mul_pos (by norm_num : (0 : ℝ) < 4) prop_fld_1244)]
          nlinarith
      _ = -(R ^ (2 * (L * q + ρ) + ε)) / abelianHeightsDef_372 n (Module.finrank ℚ K) h := by
          rw [h_lt_hyp_276, pow_add, pow_mul]; ring

end Arithmetic2.Roth.Positivity
