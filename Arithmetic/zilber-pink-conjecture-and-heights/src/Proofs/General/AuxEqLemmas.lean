import Proofs.WittVector.WittMvpolySubmodule8

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_5167.E.AuxNs5223 (aux_sym_6686 aux_sym_10288 aux_sym_1369 auxDef_709 auxDef_6641 aux_sym_7535 auxDef_6463 auxDef_6706 auxDef_12700)

private theorem aux_eq_lem_16209 (n k : ℕ) : (aux_sym_6686 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold aux_sym_6686
  push_cast
  ring

private theorem aux_le_lem_5488 {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(aux_sym_6686 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [aux_eq_lem_16209]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

private theorem aux_le_lem_4860 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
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

private theorem aux_le_lem_1696 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (h_step_29846 : 0 ≤ γ i)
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

theorem aux_lem_32181 : auxDef_10443 := by
  intro ι n s k τ γ g hn hnk hτ h_step_9361
  have hk : 1 ≤ k := by omega
  have aux_sym_6142 : 0 < k := by omega
  have e : auxDef_6463 n k = 12 * ((n + 1) * k ^ 5) := by unfold auxDef_6463 aux_sym_6686; ring
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := hτ l
    have hr0 : (0 : ℝ) ≤ (aux_sym_6686 n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨(Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold aux_sym_10288
    apply Nat.ceil_le.2
    rw [aux_eq_lem_16209]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨-, h_step_29846, hγ⟩ := h_step_9361 i hi
    refine ⟨?_, ?_, aux_le_lem_1696 hk hnk h_step_29846 hγ⟩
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
    rw [e]
    unfold aux_sym_1369
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs5223
