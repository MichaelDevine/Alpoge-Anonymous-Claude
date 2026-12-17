import Proofs.WittVector.WittMvpolySubmodule26

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem le_of_mvpoly_lem_38 {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (aux_sym_5952 : 0 < J)
    (h : aux_sym_10514.mvpolyEvalSumDef_2 s k Q J z ρ u g τ γ) (l : ι) : 0 ≤ τ l ∧ τ l ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := h.1 l
  have h0 : 0 ≤ aux_sym_17 (z l) := Real.log_nonneg (le_max_left _ _)
  exact ⟨by nlinarith, h2⟩

theorem le_of_mvpoly_card_lem {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (aux_sym_5952 : 0 < J)
    (hφ : Fintype.card φ ≤ k) (h : aux_sym_10514.mvpolyEvalSumDef_2 s k Q J z ρ u g τ γ) {j : ℕ} (hj : j < s) :
    0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4 := by
  obtain ⟨hf, -, h_step_29846, hγ⟩ := h.2.2 j hj
  refine ⟨h_step_29846, ?_⟩
  have h_step_12338 : ∀ f, (g j f : ℝ) * (aux_sym_17 (eval z (u j f)) / J) ≤ (k : ℝ) * (1 / 4) := by
    intro f
    obtain ⟨-, hg, -, hl⟩ := hf f
    have h0 : 0 ≤ aux_sym_17 (eval z (u j f)) := Real.log_nonneg (le_max_left _ _)
    have hx : aux_sym_17 (eval z (u j f)) / J ≤ 1 / 4 := by
      rw [div_le_iff₀ aux_sym_5952]
      linarith
    exact mul_le_mul (by exact_mod_cast hg) hx (div_nonneg h0 aux_sym_5952.le) (Nat.cast_nonneg k)
  have hsum : ∑ f, (g j f : ℝ) * (aux_sym_17 (eval z (u j f)) / J) ≤
      (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
    calc _ ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) := Finset.sum_le_sum fun f _ => h_step_12338 f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hφ) (by positivity)
  have aux_sym_6640 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  nlinarith

end

theorem aux_eq_lem_16209 (n k : ℕ) : (aux_sym_6686 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold aux_sym_6686
  push_cast
  ring

theorem aux_le_lem_5488 {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(aux_sym_6686 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [aux_eq_lem_16209]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

theorem aux_le_lem_4860 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : aux_sym_7535 n k γ i ≤ 3 * k ^ 5 := by
  have hc := aux_le_lem_5488 (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold aux_sym_7535
  linarith

theorem aux_le_lem_1696 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (h_step_29846 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : auxDef_709 n k * (aux_sym_7535 n k γ i : ℝ) ≤ auxDef_6641 k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h_step_12408 : (0 : ℝ) < (aux_sym_6686 n k : ℝ) := by rw [aux_eq_lem_16209]; positivity
  have hr0 : (0 : ℝ) ≤ (aux_sym_6686 n k : ℝ) * γ i := mul_nonneg h_step_12408.le h_step_29846
  have hD1 : (aux_sym_7535 n k γ i : ℝ) ≤ (aux_sym_6686 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold aux_sym_7535
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have aux_sym_8433 : (aux_sym_7535 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast aux_le_lem_4860 hk hn hγ
  have hA : 1 / (aux_sym_6686 n k : ℝ) * (aux_sym_7535 n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (aux_sym_6686 n k : ℝ) * (aux_sym_7535 n k γ i : ℝ)
        ≤ 1 / (aux_sym_6686 n k : ℝ) * ((aux_sym_6686 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [aux_eq_lem_16209]
          field_simp
  have hB : auxDef_6706 k * (aux_sym_7535 n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ auxDef_6706 k := by unfold auxDef_6706; positivity
    calc auxDef_6706 k * (aux_sym_7535 n k γ i : ℝ) ≤ auxDef_6706 k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left aux_sym_8433 hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold auxDef_6706
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (aux_sym_6686 n k : ℝ) + auxDef_6706 k) * (aux_sym_7535 n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (auxDef_12700 k : ℝ) := by unfold auxDef_12700; push_cast; positivity
  unfold auxDef_709 auxDef_6641
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (auxDef_12700 k : ℝ) - (1 / (aux_sym_6686 n k : ℝ) + auxDef_6706 k) / (auxDef_12700 k : ℝ) * (aux_sym_7535 n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (aux_sym_6686 n k : ℝ) + auxDef_6706 k) * (aux_sym_7535 n k γ i : ℝ)) / (auxDef_12700 k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem aux_lem_5723 : mvpolyCardDef_15 := by
  intro ι κ φ _ _ _ n s k hφ hn hnk aux_sym_10966 J z ρ u g τ γ aux_sym_5952 h
  have hk : 1 ≤ k := by omega
  have aux_sym_6142 : 0 < k := by omega
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := le_of_mvpoly_lem_38 aux_sym_5952 h l
    have hr0 : (0 : ℝ) ≤ (aux_sym_6686 n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨h0, (Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold aux_sym_10288
    apply Nat.ceil_le.2
    rw [aux_eq_lem_16209]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨h_step_29846, hγ⟩ := le_of_mvpoly_card_lem aux_sym_5952 hφ h hi
    refine ⟨h_step_29846, hγ, ?_, ?_, aux_le_lem_1696 hk hnk h_step_29846 hγ⟩
    · unfold aux_sym_7535
      push_cast
      linarith [Nat.le_ceil ((aux_sym_6686 n k : ℝ) * γ i)]
    · have hc := aux_le_lem_5488 (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right aux_sym_6142 (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right aux_sym_6142 (by norm_num)
      have e : auxDef_6463 n k = 12 * ((n + 1) * k ^ 5) := by unfold auxDef_6463 aux_sym_6686; ring
      rw [e]
      unfold aux_sym_7535
      linarith
  · have aux_sym_8407 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have aux_sym_6691 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right aux_sym_6142 (by norm_num)
    have aux_sym_5404 : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right aux_sym_6142 (by norm_num)
    have e : auxDef_6463 n k = 12 * ((n + 1) * k ^ 5) := by unfold auxDef_6463 aux_sym_6686; ring
    rw [e]
    unfold aux_sym_1369
    linarith

end aux_sym_5167.E.AuxNs5223
