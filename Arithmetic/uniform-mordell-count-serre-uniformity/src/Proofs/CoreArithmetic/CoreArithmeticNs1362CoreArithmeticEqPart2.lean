module
public import Proofs.ArtinGalois.CoreArithmeticNs1362AbelianHeightsNs574

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362

open AbcStatement Matrix

namespace CoreArithmeticNs2692

theorem core_arithmetic_eq_of_prime_zmod_lem_26 {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (w : Fin 2 → ZMod p) :
    IsMatrixAbsZmodExistsPred2 (c • w) = IsMatrixAbsZmodExistsPred2 w := by
  ext a
  simp only [IsMatrixAbsZmodExistsPred2, Set.mem_ofPred_eq, Matrix.smul_vecMul]
  refine exists_congr fun t => ?_
  rw [smul_comm t c w, smul_right_inj hc]

end CoreArithmeticNs2692

open CoreArithmeticNs2692 in
theorem core_arithmetic_eq_lem_5046 : CoreArithmeticNs2692 := by
  intro p _ ν hν
  set g : ℕ := Int.gcd (ν 0) (ν 1) with hg
  have h_dvd_hyp_4 : (g : ℤ) ∣ ν 0 := Int.gcd_dvd_left ..
  have h_dvd_hyp_60 : (g : ℤ) ∣ ν 1 := Int.gcd_dvd_right ..
  obtain ⟨a, ha⟩ := h_dvd_hyp_4
  obtain ⟨b, hb⟩ := h_dvd_hyp_60
  have hg0 : g ≠ 0 := by
    intro h0
    apply hν
    funext i
    fin_cases i <;> simp [ha, hb, h0]
  have h_step_hyp_22856 : (g : ℤ) = ν 0 * Int.gcdA (ν 0) (ν 1) + ν 1 * Int.gcdB (ν 0) (ν 1) :=
    Int.gcd_eq_gcd_ab _ _
  have matrix_linear_le_lem_796 : a * Int.gcdA (ν 0) (ν 1) + b * Int.gcdB (ν 0) (ν 1) = 1 := by
    have h_ne_zero_hyp_186 : (g : ℤ) ≠ 0 := by exact_mod_cast hg0
    apply mul_left_cancel₀ h_ne_zero_hyp_186
    generalize Int.gcdA (ν 0) (ν 1) = A at h_step_hyp_22856 ⊢
    generalize Int.gcdB (ν 0) (ν 1) = B at h_step_hyp_22856 ⊢
    rw [ha, hb] at h_step_hyp_22856
    linear_combination -h_step_hyp_22856
  have abelianHeightsDef_556 : (fun i => (ν i : ZMod p)) = (g : ZMod p) • ![(a : ZMod p), b] := by
    funext i
    fin_cases i <;> simp [ha, hb]
  have hgp : (g : ZMod p) ≠ 0 := by
    intro h0
    apply hν
    rw [abelianHeightsDef_556, h0, zero_smul]
  refine ⟨a, b, -Int.gcdB (ν 0) (ν 1), Int.gcdA (ν 0) (ν 1), by linarith, ?_, ?_, ?_⟩
  · have h0 : a.natAbs ≤ (ν 0).natAbs := by
      rw [ha, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    have h1 : b.natAbs ≤ (ν 1).natAbs := by
      rw [hb, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    omega
  · intro h0
    apply hν
    rw [abelianHeightsDef_556, h0, smul_zero]
  · rw [abelianHeightsDef_556, core_arithmetic_eq_of_prime_zmod_lem_26 _ hgp]

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362
