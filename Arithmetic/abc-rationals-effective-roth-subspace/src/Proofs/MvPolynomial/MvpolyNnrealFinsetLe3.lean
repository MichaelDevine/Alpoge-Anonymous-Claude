import Proofs.WittVector.WittMvpolySubmodule93

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {ι κ φ : Type} [Fintype φ] {n s k : ℕ}

private theorem aux_le_lem_7989 {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(auxDef_4315 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  refine Nat.ceil_le.2 ?_
  calc (auxDef_4315 n k : ℝ) * x ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * ((k : ℝ) ^ 2 / 4) := by
        unfold auxDef_4315; push_cast; gcongr
    _ = ((n + 1) * k ^ 4 : ℕ) := by push_cast; ring

private theorem aux_le_lem_688 (hk : 1 ≤ k) (hnk : n ≤ k) {γ : ℕ → ℝ} {i : ℕ} (h_step_29846 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) :
    (auxDef_1418 n k γ i : ℝ) ≤ auxDef_4315 n k * γ i + (n + 1) * k ∧
      auxDef_1418 n k γ i ≤ 3 * k ^ 5 := by
  have hc := aux_le_lem_7989 (n := n) hγ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · unfold auxDef_1418
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (auxDef_4315 n k : ℝ) * γ i)]
  · have h1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
      calc (n + 1) * k ^ 4 ≤ 2 * k * k ^ 4 := by gcongr; omega
        _ = 2 * k ^ 5 := by ring
    have h2 : n * k ≤ k ^ 5 := by
      calc n * k ≤ k ^ 2 := by rw [sq]; gcongr
        _ ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
    unfold auxDef_1418
    omega

theorem le_of_mvpoly_card_lem_3 (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) {aux_sym_10966 : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (aux_sym_5952 : 0 < J) (hC : aux_sym_5167.aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ) :
    (∀ l, 0 ≤ τ l ∧ (aux_sym_5226 n k τ l : ℝ) ≤ auxDef_4315 n k * τ l + 1 ∧
      aux_sym_5226 n k τ l ≤ (n + 1) * k ^ 2) ∧
    (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (auxDef_4315 n k : ℝ) * γ i + n
      * k ≤ auxDef_1418 n k γ i ∧
      n * k + auxDef_1418 n k γ i ≤ auxDef_1843 n k ∧
      auxDef_7826 n k * auxDef_1418 n k γ i ≤ auxDef_2740 k γ i) ∧
    4 * auxDef_1843 n k + 2 * k ≤ auxDef_12524 k := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : (auxDef_4315 n k : ℝ) = 4 * ((n : ℝ) + 1) * k ^ 2 := by
    unfold auxDef_4315; push_cast; ring
  have hE : auxDef_1843 n k = 12 * ((n + 1) * k ^ 5) := by unfold auxDef_1843 auxDef_4315; ring
  have h_step_45680 : k ≤ k ^ 5 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 5)
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h_step_8231, hτ⟩ := hC.1 l
    have aux_sym_2101 : 0 ≤ aux_sym_5167.aux_sym_17 (z l) := Real.log_nonneg (le_max_left _ _)
    have h_step_31128 : 0 ≤ τ l := by nlinarith
    refine ⟨h_step_31128, (Nat.ceil_lt_add_one (by positivity)).le, Nat.ceil_le.2 ?_⟩
    calc (auxDef_4315 n k : ℝ) * τ l ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * (1 / 4) := by
          rw [hr]; gcongr
      _ = ((n + 1) * k ^ 2 : ℕ) := by push_cast; ring
  · obtain ⟨hf, -, h_step_29846, hγ⟩ := hC.2.2 i hi
    have hsum : ∑ f, (g i f : ℝ) * (aux_sym_5167.aux_sym_17 (eval z (u i f)) / J) ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
        by
      refine Finset.sum_le_sum fun f _ => ?_
      obtain ⟨-, hg, -, hl⟩ := hf f
      have aux_sym_2101 : 0 ≤ aux_sym_5167.aux_sym_17 (eval z (u i f)) := Real.log_nonneg (le_max_left _ _)
      refine mul_le_mul (by exact_mod_cast hg) ?_ (by positivity) (by positivity)
      rw [div_le_iff₀ aux_sym_5952]
      linarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have h_step_20840 : γ i ≤ (k : ℝ) ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right (show (Fintype.card φ : ℝ) ≤ k by exact_mod_cast hφ)
        (by positivity : (0 : ℝ) ≤ k * (1 / 4))
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      nlinarith
    obtain ⟨hD1, aux_sym_8433⟩ := aux_le_lem_688 hk hnk h_step_29846 h_step_20840
    refine ⟨h_step_29846, h_step_20840, ?_, ?_, ?_⟩
    · unfold auxDef_1418
      push_cast
      linarith [Nat.le_ceil ((auxDef_4315 n k : ℝ) * γ i)]
    · have hc := aux_le_lem_7989 (n := n) h_step_20840
      have h4 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
      have h1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 := by gcongr
      have h2 : n * k ≤ (n + 1) * k ^ 5 := by gcongr; omega
      rw [hE]
      unfold auxDef_1418
      omega
    · have aux_sym_5308 : (auxDef_1418 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by exact_mod_cast aux_sym_8433
      have hA : 1 / (auxDef_4315 n k : ℝ) * auxDef_1418 n k γ i ≤ γ         i + 1 / (4 * k) := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by rw [hr]; positivity)]
        calc (auxDef_1418 n k γ i : ℝ) ≤ auxDef_4315 n k * γ i + (n         + 1) * k := hD1
          _ = (γ i + 1 / (4 * k)) * auxDef_4315 n k := by rw [hr]; field_simp
      have hB : auxDef_11171 k * auxDef_1418 n k γ i ≤ 1 / (4 * k) :=        by
        calc auxDef_11171 k * auxDef_1418 n k γ i ≤ 1 / (40 * (k : ℝ)        ^ 6) * (3 * k ^ 5) := by
              unfold auxDef_11171; gcongr
          _ = 3 / 40 * (1 / k) := by field_simp
          _ ≤ 1 / (4 * k) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      unfold auxDef_7826 auxDef_2740
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by unfold auxDef_4985; positivity),
        add_mul]
      have : 1 / (2 * (k : ℝ)) = 1 / (4 * k) + 1 / (4 * k) := by ring
      linarith
  · rw [hE]
    unfold auxDef_12524
    have h1 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ 2 * k * k ^ 5 := by gcongr; omega
        _ = 2 * k ^ 6 := by ring
    have h2 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
    have h3 : k ≤ k ^ 8 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 8)
    omega

end aux_sym_4781.AuxNs1107
