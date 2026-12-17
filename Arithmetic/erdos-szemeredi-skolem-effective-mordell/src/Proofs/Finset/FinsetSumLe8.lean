module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

private theorem sum_le_lem_70 {s : ℕ} (H E : ℕ) (q : Fin s → ℕ) (c : Fin s → ℤ) (β : ℤ)
    (n : Fin s → ℕ) (hq : ∀ i, q i ≤ H) (hc : ∀ i, |c i| ≤ H) (hβ : |β| ≤ H)
    (hn : ∀ i, n i ≤ E) :
    |β - ∑ i, c i * (q i : ℤ) ^ n i| ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
  have h_step_12338 : ∀ i, |c i * (q i : ℤ) ^ n i| ≤ ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
    intro i
    rw [abs_mul, abs_pow, Nat.abs_cast]
    have h_step_42409 : (q i : ℤ) ≤ (H : ℤ) + 1 := by exact_mod_cast (hq i).trans (Nat.le_succ H)
    have h1 : |c i| ≤ (H : ℤ) + 1 := by linarith [hc i]
    have h2 : (q i : ℤ) ^ n i ≤ ((H : ℤ) + 1) ^ E :=
      (pow_le_pow_left₀ (by positivity) h_step_42409 _).trans
        (pow_le_pow_right₀ (by linarith [Int.natCast_nonneg H]) (hn i))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  calc |β - ∑ i, c i * (q i : ℤ) ^ n i|
      ≤ |β| + |∑ i, c i * (q i : ℤ) ^ n i| := abs_sub _ _
    _ ≤ |β| + ∑ i, |c i * (q i : ℤ) ^ n i| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (H : ℤ) + ∑ _i : Fin s, ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        gcongr with i; exact h_step_12338 i
    _ ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

theorem aux_lem_29010 (A : ℕ → ℕ) : auxDef_4447 A := by
  intro h_step_21885 h_step_27805 s L D H q C C' b hq h_step_370 hC hC' hb n z h_step_2799
  obtain ⟨n', z₁, h_step_23541, hn'⟩ := h_step_21885 s L D H q C C' b hq h_step_370 hC hC' hb n z h_step_2799
  obtain ⟨-, -, -, -, -, -, hbound⟩ := h_step_27805 L D H C' hC'
  let w : Fin L → ℤ := fun r => b r - ∑ i, C r i * (q i : ℤ) ^ n' i
  have hwz : ∀ r, ∑ d, C' r d * z₁ d = w r := fun r => by
    have := h_step_23541 r
    simp only [w]
    linarith
  have h_step_16462 : ∀ r, |w r| ≤ (auxDef_8415 A s L H : ℤ) := fun r => by
    have := sum_le_lem_70 H (aux_decl_993 A s L H) q (C r) (b r) n' h_step_370 (hC r) (hb r) hn'
    simp only [w, auxDef_8415]
    push_cast
    exact this
  obtain ⟨z', hz', h_step_49360⟩ := hbound w (auxDef_8415 A s L H) h_step_16462 ⟨z₁, hwz⟩
  refine ⟨n', z', fun r => ?_, fun i => (hn' i).trans ?_, fun d => (h_step_49360 d).trans ?_⟩
  · have := hz' r
    simp only [w] at this
    linarith
  · unfold auxDef_6646
    omega
  · have hle : aux_decl_894 L H + L * aux_decl_894 L H * (auxDef_8415 A s L H + D * (H + 1) *
        aux_decl_894 L H) ≤ auxDef_6646 A s L D H := by
      unfold auxDef_6646
      rw [add_assoc]
      exact Nat.le_add_left _ _
    exact_mod_cast hle

end aux_sym_5167.AuxNs191.AuxNs380
