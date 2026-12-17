import Proofs.General.AuxLemmas967
import Proofs.NumberField.NumberFieldFinrankEq
import Proofs.NumberField.NumberFieldFinrankLogLt3
import Proofs.General.AuxLemmas1002
import Proofs.NumberField.NumberFieldPlaceFinrankEq31

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 NumberField

def auxDef_7348 (n d h : ℕ) : ℕ :=
  let Lt := auxDef_661 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := auxDef_1116 d n (2 * n) (auxDef_9929 n (auxDef_11550 n d hν)) hc
  let k := 4 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (auxDef_12223 n k (3 ^ (d * (n * auxDef_7292 n k * hν + 1))) + 2)

def auxDef_5638 (n d h : ℕ) : ℕ :=
  let Lt := auxDef_661 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  4 * auxDef_1116 d n (2 * n) (auxDef_9929 n (auxDef_11550 n d hν)) hc * 3 ^ (d * h)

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

private theorem sum_lt_of_ring_hom_complex_lem {K : Type} [Field K] (σ : K →+* ℂ) (τ : K →+* K) {n : ℕ}
    (c : Fin n → K) (E : Fin n → Fin n → ℤ) (x : Fin n → ℂ) :
    complexSumDef_74
        (fun i : Fin (2 * n) => σ (if hi : (i : ℕ) < n then c ⟨i, hi⟩
          else τ (c ⟨i - n, by have := i.isLt; omega⟩)))
        (fun i : Fin (2 * n) => if hi : (i : ℕ) < n then E ⟨i, hi⟩
          else -E ⟨i - n, by have := i.isLt; omega⟩) x =
      ∑ s, (σ (c s) * complexProdDef_11 x (E s) + σ (τ (c s)) * complexProdDef_11 x (-E s)) := by
  rw [complexSumDef_74, sum_eq_lem_415]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ¬ (n + (s : ℕ) < n) := by omega
  simp [h1, s.2]

private theorem aux_lt_lem_434 {N₀ L Lt q ρ ε W a r : ℕ} (hdm : 2 * L * a + r = N₀)
    (aux_sym_3668 : 2 * L * (q + 1) ≤ 2 * L * (a + 1 + W)) (aux_sym_1236 : L * (W + 1) ≤ Lt * (W + 1))
    (h_step_18166 : 1 ≤ Lt) (hρ : ρ + 1 ≤ L) (hε : ε ≤ 1) :
    2 * (L * q + ρ) + ε < N₀ + 2 * Lt * (W + 2) := by
  nlinarith

private theorem aux_le_lem_7527 {N₀ L q ρ ε a r : ℕ} (hdm : 2 * L * a + r = N₀) (hr : r < 2 * L)
    (hm1 : 2 * L * (a + 1) ≤ 2 * L * q) : N₀ ≤ 2 * (L * q + ρ) + ε := by
  nlinarith

theorem finrank_le_of_number_field_ring_hom_lem_3 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (α e : Fin n → K) (R : ℝ)
    (hα0 : ∀ s, α s ≠ 0) (h_step_3691 : ∀ s, numberFieldDef_78 (α s) ≤ h) (h_step_47748 : ∀ s, numberFieldDef_78 (e s) ≤ h)
    (hneg : ∃ m₁, (complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) (N₀ : ℕ) :
    ∃ m, N₀ ≤ m ∧ m < N₀ + auxDef_7348 n (Module.finrank ℚ K) h ∧
      (complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).re ≤
        -(R ^ m) / auxDef_5638 n (Module.finrank ℚ K) h := by
  have h_step_48679 : numberFieldFinrankDef_34 := aux_lem_27684
  have aux_sym_9300 : numberFieldFinrankSubmoduleDef :=
    aux_lem_14148 aux_lem_6088 aux_lem_22085 aux_lem_11096
  have h_step_50116 : submoduleComplexDef_24 := aux_lem_21689
  have h_step_30335 : complexNormDef_4 := aux_lem_17730
  have hMin : numberFieldFinrankRingHomDef_17 := aux_lem_21068 aux_lem_19751 aux_lem_19053
    aux_lem_4400 aux_lem_29321 aux_lem_11964 aux_lem_11096
  have h_step_52281 : numberFieldFinrankRingHomDef_34 := aux_lem_11096
  classical
  obtain ⟨L, h_step_14704, h_step_36174, h_step_44684⟩ := h_step_48679 K
  set Lt := auxDef_661 (Module.finrank ℚ K) with h_step_32656
  set h_step_50049 := 2 * h * Lt with h_step_18733
  set Hc := 2 * h + 2 * h * Lt + 2 with h_step_49697
  set D₀ := auxDef_9929 n (auxDef_11550 n (Module.finrank ℚ K) h_step_50049) with h_step_24597
  set δ := auxDef_1116 (Module.finrank ℚ K) n (2 * n) D₀ Hc with h_step_52427
  set k := 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 with h_step_4589
  set κ := 3 ^ (Module.finrank ℚ K * (n * auxDef_7292 n k * h_step_50049 + 1)) with h_step_27772
  have h_step_55080 : ∀ s, σ (α s) ≠ 0 := fun s => (map_ne_zero σ).2 (hα0 s)
  have h_step_41725 : ∀ s, τ (α s) ≠ 0 := fun s => (map_ne_zero τ).2 (hα0 s)
  have h_step_37908 : ∀ x : K, numberFieldDef_78 (τ x) = numberFieldDef_78 x := (h_step_52281 K).2.2.2.2.1 τ
  have aux_sym_8602 : ∀ x : K, 0 ≤ numberFieldDef_78 x := (h_step_52281 K).2.2.1
  have h_step_14446 : (L : ℝ) ≤ Lt := by exact_mod_cast h_step_36174
  have h_step_24058 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => α s * (τ (α s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = α s * (τ (α s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (hα0 s) (inv_ne_zero (h_step_41725 s))
  have h_step_12390 : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have h_step_53862 : ∀ s, σ (μ s) = σ (α s) / starRingEnd ℂ (σ (α s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have h_step_2170 : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [h_step_53862, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (h_step_55080 s))]
  have hsq : ∀ s, ‖σ (α s)‖ = R → σ (α s) ^ 2 = (R : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (α s)) ≠ 0 := (map_ne_zero _).2 (h_step_55080 s)
    have hm : σ (α s) * starRingEnd ℂ (σ (α s)) = (R : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [h_step_53862, ← hm]
    field_simp
  have h_step_27654 : ∀ s, numberFieldDef_78 (μ s) ≤ 2 * h := fun s => by
    have h1 := le_of_number_field_lem_16 (α s) (τ (α s))⁻¹
    rw [eq_of_number_field_lem_13, h_step_37908] at h1
    have := h_step_3691 s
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
  have h_step_49124 : ∀ j i, |E j i| ≤ (D₀ : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact h_step_43088 _ _
    · simp
  obtain ⟨m₁, hm₁⟩ := hneg
  obtain ⟨ε, t₁, hε, rfl⟩ : ∃ ε t, ε < 2 ∧ m₁ = 2 * t + ε :=
    ⟨m₁ % 2, m₁ / 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod m₁ 2).symm⟩
  obtain ⟨ρ, q₁, hρ, rfl⟩ : ∃ ρ q, ρ < L ∧ t₁ = L * q + ρ :=
    ⟨t₁ % L, t₁ / L, Nat.mod_lt _ h_step_14704, (Nat.div_add_mod t₁ L).symm⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K,
      c = fun s => if ‖σ (α s)‖ = R then e s * α s ^ ε * μ s ^ ρ else 0 := ⟨_, rfl⟩
  have h_step_37990 : ∀ q, complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε) =
      ((R : ℂ) ^ 2) ^ (L * q + ρ) * ∑ s, σ (c s) * σ (ν s) ^ q := by
    intro q
    rw [complexNormFinsetDef_7, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    by_cases hs : ‖σ (α s)‖ = R
    · simp only [hs, ↓reduceIte, map_mul, map_pow, hνs]
      rw [pow_add (σ (α s)), pow_mul (σ (α s)), hsq s hs, mul_pow, pow_add (σ (μ s)),
        pow_mul (σ (μ s))]
      ring
    · simp [hs]
  have h_step_52087 : ∀ q, (complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε)).re =
      (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [h_step_37990]
    have h1 : ((R : ℂ) ^ 2) ^ (L * q + ρ) = (((R ^ 2) ^ (L * q + ρ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have h_step_6656 : (∑ s, σ (c s) * σ (ν s) ^ q₁).re < 0 := by
    have h1 := hm₁
    rw [h_step_52087] at h1
    by_contra hcon
    push Not at hcon
    exact absurd h1 (not_lt.2 (mul_nonneg (pow_nonneg (sq_nonneg R) _) hcon))
  have hR : R ≠ 0 := by
    rintro rfl
    have h1 := hm₁
    rw [complexNormFinsetDef_7, Finset.filter_false_of_mem (fun s _ => norm_ne_zero_iff.2 (h_step_55080 s)),
      Finset.sum_empty] at h1
    simp at h1
  have h_step_2433 : 0 < R ^ 2 := lt_of_le_of_ne (sq_nonneg R) (Ne.symm (pow_ne_zero 2 hR))
  have hch : ∀ s, numberFieldDef_78 (c s) ≤ (Hc : ℝ) := fun s => by
    have h_step_33061 : (ρ : ℝ) ≤ L := by exact_mod_cast hρ.le
    have aux_sym_3785 : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    rw [hc, h_step_49697]; dsimp only
    split_ifs
    · have h1 := le_of_number_field_lem_16 (e s * α s ^ ε) (μ s ^ ρ)
      have h2 := le_of_number_field_lem_16 (e s) (α s ^ ε)
      rw [eq_of_number_field_lem_56] at h1 h2
      have h3 := h_step_27654 s
      have h4 := h_step_47748 s
      have h5 := h_step_3691 s
      have aux_sym_10106 := aux_sym_8602 (α s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ),
        mul_le_mul_of_nonneg_right aux_sym_3785 aux_sym_10106,
        mul_le_mul_of_nonneg_right (h_step_33061.trans h_step_14446) (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [aux_eq_zero_lem_2119]; positivity
  have h_step_7252 : ∀ s, ‖σ (c s)‖ ≤ (3 : ℝ) ^ (Module.finrank ℚ K * Hc) := fun s => by
    refine ((h_step_52281 K).2.2.2.2.2 σ (c s)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (exp_le_lem_324 (Module.finrank ℚ K * Hc))
    have aux_sym_6653 : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
    push_cast
    exact mul_le_mul_of_nonneg_left (hch s) aux_sym_6653
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin (2 * n) → K, cc = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c ⟨i, hi⟩ else τ (c ⟨i - n, by have := i.isLt; omega⟩) :=
    ⟨_, rfl⟩
  obtain ⟨aux_sym_2758, hee⟩ : ∃ aux_sym_2758 : Fin (2 * n) → Fin n → ℤ, aux_sym_2758 = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have h_step_16059 : ∀ x : Fin n → ℂ, complexNormDef_5 x → complexSumDef_74 (fun i => σ (cc i)) aux_sym_2758 x =
      ((2 * ∑ s, (σ (c s) * complexProdDef_11 x (E s)).re : ℝ) : ℂ) := fun x hx => by
    have h1 := sum_lt_of_ring_hom_complex_lem σ τ c E x
    simp_rw [hτ] at h1
    rw [hcc, hee]
    exact h1.trans (complex_sum_lem_40 _ E hx)
  have h_step_19375 : ∀ i j, |aux_sym_2758 i j| ≤ (D₀ : ℤ) := by
    intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact h_step_49124 _ _
    · rw [Pi.neg_apply, abs_neg]; exact h_step_49124 _ _
  have h_step_52149 : ∀ i, numberFieldDef_78 (cc i) ≤ (Hc : ℝ) := by
    intro i
    rw [hcc]; dsimp only
    split_ifs
    · exact hch _
    · rw [h_step_37908]; exact hch _
  have h_step_17485 : ∀ q : ℕ, ∑ s, (σ (c s) * complexProdDef_11 (fun i => y' i ^ q) (E s)).re =
      (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [eq_of_complex_lem_36, ← h_step_31467]
  rcases hMin K σ n (2 * n) D₀ Hc cc aux_sym_2758 h_step_19375 h_step_52149
      (fun x hx => by rw [h_step_16059 x hx, Complex.ofReal_im]) with hpos | ⟨xs, hxs, h_step_43352⟩
  · exfalso
    have h1 := hpos _ (of_complex_lem_261 h_step_45354 q₁)
    rw [h_step_16059 _ (of_complex_lem_261 h_step_45354 q₁), Complex.ofReal_re, h_step_17485] at h1
    linarith
  have hxs' : 2 * (∑ s, σ (c s) * complexProdDef_11 xs (E s)).re ≤ -1 / (δ : ℝ) := by
    have h1 := h_step_43352
    rw [h_step_16059 xs hxs, Complex.ofReal_re, ← Complex.re_sum] at h1
    exact h1
  have hz : complexNormDef_5 (fun j => complexProdDef_11 xs (E j)) := fun j => norm_eq_of_complex_lem_4 hxs _
  have h_step_37423 : ∀ c' : Fin n → ℤ, complexProdDef_11 (fun j => σ (ν j)) c' = 1 →
      complexProdDef_11 (fun j => complexProdDef_11 xs (E j)) c' = 1 := by
    intro c' hc'
    have hres : complexNormDef_5 (fun i : Fin aux_sym_4960 => xs (Fin.castLE hsn i)) := fun i => hxs _
    have h1 := h_step_32783 _ hres c' hc'
    simpa only [h_step_32075] using h1
  have h_step_42523 : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ auxDef_7292 n k) →
      complexProdDef_11 (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖complexProdDef_11 (fun j => σ (ν j)) c' - 1‖ := by
    intro c' h_step_14911 aux_sym_8036
    rw [hmono] at aux_sym_8036 ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => aux_sym_8036 (by rw [h1, map_one])
    have h_step_16362 : numberFieldDef_78 (∏ j, ν j ^ c' j) ≤ ((n * auxDef_7292 n k * h_step_50049 : ℕ) : ℝ) := by
      refine ((h_step_52281 K).2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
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
  have aux_sym_6142 : 0 < k := by rw [h_step_4589]; exact Nat.succ_pos _
  have h_step_18868 : 0 < κ := by rw [h_step_27772]; positivity
  obtain ⟨q, aux_sym_1386, aux_sym_5010, hqz⟩ := h_step_30335 n (fun j => σ (ν j)) (fun j => complexProdDef_11 xs (E j))
    h_step_10062 hz h_step_37423 k κ aux_sym_6142 h_step_18868 h_step_42523 (N₀ / (2 * L) + 1)
  have h_step_18966 : ‖(∑ s, σ (c s) * σ (ν s) ^ q) - ∑ s, σ (c s) * complexProdDef_11 xs (E s)‖ ≤
      n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s, ‖σ (c s) * σ (ν s) ^ q - σ (c s) * complexProdDef_11 xs (E s)‖
        ≤ ∑ _s : Fin n, (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (h_step_7252 s) (hqz s).le (norm_nonneg _) (by positivity)
      _ = n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have aux_sym_8919 := (Complex.re_le_norm _).trans h_step_18966
  rw [Complex.sub_re] at aux_sym_8919
  have aux_sym_6035 : (0 : ℝ) < δ := by
    rw [h_step_52427]; unfold auxDef_1116; positivity
  have h_step_2030 : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) ≤ 1 / (2 * δ) := by
    have h_step_53081 : (k : ℝ) = 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by
      rw [h_step_4589]; push_cast; ring
    rw [h_step_53081]
    have hA : (0 : ℝ) ≤ 4 * n * 3 ^ (Module.finrank ℚ K * Hc) := by positivity
    have hpos : (0 : ℝ) < 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by positivity
    have h1 : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) *
        (1 / (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1))) =
        2 * n * 3 ^ (Module.finrank ℚ K * Hc) /
          (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1) := by
      ring
    rw [h1, div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  have h_step_16007 : (∑ s, σ (c s) * σ (ν s) ^ q).re ≤ -((1 / (δ : ℝ)) / 4) := by
    have h1 : 2 * (∑ s, σ (c s) * σ (ν s) ^ q).re ≤
        2 * (∑ s, σ (c s) * complexProdDef_11 xs (E s)).re +
          2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) := by linarith
    have h3 := hxs'
    have h5 : -1 / (δ : ℝ) = -(1 / δ) := by ring
    rw [h5] at h3
    have aux_sym_10106 : (1 : ℝ) / (2 * δ) = (1 / δ) / 2 := by ring
    linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s, ‖σ (α s)‖ = R := by
    by_contra hcon
    push Not at hcon
    have h1 := hm₁
    rw [complexNormFinsetDef_7, Finset.filter_false_of_mem (fun s _ => hcon s), Finset.sum_empty] at h1
    simp at h1
  have h_step_49090 : R ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [← hs₀]
    refine ((h_step_52281 K).2.2.2.2.2 σ (α s₀)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (exp_le_lem_324 (Module.finrank ℚ K * h))
    push_cast
    exact mul_le_mul_of_nonneg_left (h_step_3691 s₀) (Nat.cast_nonneg _)
  have h_step_53709 : (1 : ℝ) ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := one_le_pow₀ (by norm_num)
  have h_step_22698 : R ^ ε ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    interval_cases ε
    · simpa using h_step_53709
    · simpa using h_step_49090
  have h_step_28705 : auxDef_5638 n (Module.finrank ℚ K) h =
      4 * δ * 3 ^ (Module.finrank ℚ K * h) := by
    rw [h_step_52427, h_step_24597, h_step_49697, h_step_18733, h_step_32656]
    simp only [auxDef_5638]
  have h_step_7053 : (auxDef_5638 n (Module.finrank ℚ K) h : ℝ) =
      4 * δ * (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [h_step_28705]; push_cast; ring
  have hW : auxDef_7348 n (Module.finrank ℚ K) h = 2 * Lt * (auxDef_12223 n k κ + 2) := by
    rw [h_step_27772, h_step_4589, h_step_52427, h_step_24597, h_step_49697, h_step_18733, h_step_32656]
    simp only [auxDef_7348]
  have hP : 0 < 2 * L := by omega
  have hdm := Nat.div_add_mod N₀ (2 * L)
  have aux_sym_3024 := Nat.mod_lt N₀ hP
  have hm1 := Nat.mul_le_mul_left (2 * L) aux_sym_1386
  have h_step_45152 : q + 1 ≤ N₀ / (2 * L) + 1 + auxDef_12223 n k κ := aux_sym_5010
  have aux_sym_3668 := Nat.mul_le_mul_left (2 * L) h_step_45152
  have aux_sym_1236 := Nat.mul_le_mul_right (auxDef_12223 n k κ + 1) h_step_36174
  have h_step_18166 : 1 ≤ Lt := le_trans h_step_14704 h_step_36174
  refine ⟨2 * (L * q + ρ) + ε, ?_, ?_, ?_⟩
  · exact aux_le_lem_7527 hdm aux_sym_3024 hm1
  · rw [hW]
    exact aux_lt_lem_434 hdm aux_sym_3668 aux_sym_1236 h_step_18166 hρ (Nat.lt_succ_iff.1 hε)
  · have h_step_8840 : 0 < (R ^ 2) ^ (L * q + ρ) := pow_pos h_step_2433 _
    have hb := mul_le_mul_of_nonneg_left h_step_22698
      (mul_nonneg h_step_8840.le (mul_pos (by norm_num : (0 : ℝ) < 4) aux_sym_6035).le)
    rw [h_step_52087]
    calc (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re
        ≤ (R ^ 2) ^ (L * q + ρ) * -((1 / (δ : ℝ)) / 4) :=
          mul_le_mul_of_nonneg_left h_step_16007 h_step_8840.le
      _ = -((R ^ 2) ^ (L * q + ρ) / (4 * δ)) := by ring
      _ ≤ -((R ^ 2) ^ (L * q + ρ) * R ^ ε / (4 * δ * 3 ^ (Module.finrank ℚ K * h))) := by
          rw [neg_le_neg_iff, div_le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) aux_sym_6035)
            (pow_pos (by norm_num : (0 : ℝ) < 3) _)) (mul_pos (by norm_num : (0 : ℝ) < 4) aux_sym_6035)]
          nlinarith
      _ = -(R ^ (2 * (L * q + ρ) + ε)) / auxDef_5638 n (Module.finrank ℚ K) h := by
          rw [h_step_7053, pow_add, pow_mul]; ring

end aux_sym_5167.AuxNs191.AuxNs80
