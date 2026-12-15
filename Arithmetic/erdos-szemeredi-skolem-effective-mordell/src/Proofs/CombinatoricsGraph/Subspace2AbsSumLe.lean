module
public import Proofs.WittSubspace.Subspace2AbsStruct102

@[expose] public section

namespace Arithmetic2.Roth.Subspace2

private theorem abs_sum_le_lem_36 {s : ℕ} (H E : ℕ) (q : Fin s → ℕ) (c : Fin s → ℤ) (β : ℤ)
    (n : Fin s → ℕ) (hq : ∀ i, q i ≤ H) (hc : ∀ i, |c i| ≤ H) (hβ : |β| ≤ H)
    (hn : ∀ i, n i ≤ E) :
    |β - ∑ i, c i * (q i : ℤ) ^ n i| ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
  have h_abs_hyp_36 : ∀ i, |c i * (q i : ℤ) ^ n i| ≤ ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
    intro i
    rw [abs_mul, abs_pow, Nat.abs_cast]
    have h_ideal_mem_hyp_54 : (q i : ℤ) ≤ (H : ℤ) + 1 := by exact_mod_cast (hq i).trans (Nat.le_succ H)
    have h1 : |c i| ≤ (H : ℤ) + 1 := by linarith [hc i]
    have h2 : (q i : ℤ) ^ n i ≤ ((H : ℤ) + 1) ^ E :=
      (pow_le_pow_left₀ (by positivity) h_ideal_mem_hyp_54 _).trans
        (pow_le_pow_right₀ (by linarith [Int.natCast_nonneg H]) (hn i))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  calc |β - ∑ i, c i * (q i : ℤ) ^ n i|
      ≤ |β| + |∑ i, c i * (q i : ℤ) ^ n i| := abs_sub _ _
    _ ≤ |β| + ∑ i, |c i * (q i : ℤ) ^ n i| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (H : ℤ) + ∑ _i : Fin s, ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        gcongr with i; exact h_abs_hyp_36 i
    _ ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

theorem combinatorics_graph_eq_lem_5516 (A : ℕ → ℕ) : IsWittSubspaceEqPred528 A := by
  intro h_step_hyp_24732 h_step_hyp_31524 s L D H q C C' b hq h_ne_zero_hyp_4 hC hC' hb n z h_exists_hyp_20
  obtain ⟨n', z₁, h_sum_hyp_126, hn'⟩ := h_step_hyp_24732 s L D H q C C' b hq h_ne_zero_hyp_4 hC hC' hb n z h_exists_hyp_20
  obtain ⟨-, -, -, -, -, -, hbound⟩ := h_step_hyp_31524 L D H C' hC'
  let w : Fin L → ℤ := fun r => b r - ∑ i, C r i * (q i : ℤ) ^ n' i
  have hwz : ∀ r, ∑ d, C' r d * z₁ d = w r := fun r => by
    have := h_sum_hyp_126 r
    simp only [w]
    linarith
  have h_le_hyp_4532 : ∀ r, |w r| ≤ (coreArithmeticDef_1766 A s L H : ℤ) := fun r => by
    have := abs_sum_le_lem_36 H (abs_eq_lem_1468 A s L H) q (C r) (b r) n' h_ne_zero_hyp_4 (hC r) (hb r) hn'
    simp only [w, coreArithmeticDef_1766]
    push_cast
    exact this
  obtain ⟨z', hz', h_step_hyp_55740⟩ := hbound w (coreArithmeticDef_1766 A s L H) h_le_hyp_4532 ⟨z₁, hwz⟩
  refine ⟨n', z', fun r => ?_, fun i => (hn' i).trans ?_, fun d => (h_step_hyp_55740 d).trans ?_⟩
  · have := hz' r
    simp only [w] at this
    linarith
  · unfold matrixDef_480
    omega
  · have hle : coreArithmeticDef_2310 L H + L * coreArithmeticDef_2310 L H * (coreArithmeticDef_1766 A s L H + D * (H + 1) *
        coreArithmeticDef_2310 L H) ≤ matrixDef_480 A s L D H := by
      unfold matrixDef_480
      rw [add_assoc]
      exact Nat.le_add_left _ _
    exact_mod_cast hle

end Arithmetic2.Roth.Subspace2
