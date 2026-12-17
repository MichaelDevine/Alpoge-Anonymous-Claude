import Proofs.Topology.ZmodPrimeFilter7

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs1686
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020 aux_sym_4249.AuxNs4096.AuxNs3623

theorem aux_lem_14787 : logDef_133 := by
  classical
  intro A d c₀ n b C J hA hB aux_sym_5969
  have ht : (20 : ℝ) ≤ Real.log J := by
    have := hB.fld_360.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have aux_sym_393 : 3 ≤ Real.log J := by linarith
  have aux_sym_5952 : (20 : ℝ) ≤ J := hB.aux_sym_1946
  have hb2 : 2 ≤ b := le_trans (by norm_num) hB.fld_723
  obtain ⟨hη, aux_sym_600⟩ := aux_lem_23256 aux_sym_393
  have h0 : (1 : ℝ) / 2 ≤ 1 / 2 := le_rfl
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  have small : 3 * aux_sym_36 J < 1 - 1 / 2 := by
    have e1 : aux_sym_36 J ≤ 1 / 400 := by
      rw [aux_sym_36, inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hL : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := aux_sym_8493 (1 / 2) (aux_sym_36 J) (Real.log J ^ b) with hΛ
  have mem := aux_le_lem_2175 h0 h1 hη aux_sym_600 hL
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := aux_sym_5969 Λ (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (aux_le_lem_2636 h0 hη aux_sym_600 hL)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb2
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have p1 : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    have p2 := hB.fld_24
    have aux_sym_838 : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  choose ζ' aux_sym_5309 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    exists_of_prime_nnreal_lem (hKN P h.1 h.2).2 hη.le (aux_nonempty_lem_72 h0 h1 hη aux_sym_600 hL small)
      (aux_mem_lem_2692 h0 h1 hη aux_sym_600 low (high.trans h.1)) (card_le_lem_118 h0 h1 hη aux_sym_600) (lam := aux_sym_7722 b J)
      fun l hl => (mem l hl).2.trans aux_le_lem_9632
  let ζ : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then aux_sym_2084 (𝒥 P h.1 h.2) else fun _ _ => 0
  let h_step_37653 : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have aux_sym_7346 : AuxNs4072 d b C J Λ ζ := ⟨aux_sym_393, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
    (card_le_lem_288 h0 h1 hη aux_sym_600).trans_eq ?_, 𝒥, fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩
  rotate_left
  · rw [aux_sym_36, inv_pow, div_inv_eq_mul]
  · have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    funext σ _
    exact dif_pos hh
  have h_step_30073 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
      AuxNs5031 (aux_sym_36 J) Λ (aux_sym_7722 b J) (h_step_37653 P) (ζ P) := by
    intro P h h'
    have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    exact (aux_sym_5309 P hh).congr (by funext σ _; exact dif_pos hh) (by funext σ _; exact dif_pos hh)
  exact ⟨⟨b, C, c₀, J, hA, hB, ζ, h_step_37653, aux_sym_7346, h_step_30073⟩, rfl, rfl, rfl, rfl⟩

end aux_sym_5167.E.AuxNs1686
