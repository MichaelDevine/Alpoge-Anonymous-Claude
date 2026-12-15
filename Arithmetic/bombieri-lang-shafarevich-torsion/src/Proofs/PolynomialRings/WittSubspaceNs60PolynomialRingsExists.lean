module
public import Proofs.WittSubspace.WittSubspaceNs60Specialize
public import Proofs.MatrixLinear.CoreMvpolyPolyCoeff

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

theorem polynomial_rings_exists_lem_420 : IsWittSubspaceEqPred36 := by
  intro h_step_hyp_20258 h_eq_hyp_5490 d ι κ _ _ n s k hn hk
  obtain ⟨c, h_step_hyp_13634⟩ : ∃ c : ℕ, c = 5 * k * (d + 1) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [h_step_hyp_13634]; positivity
  have h_le_hyp_916 : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  obtain ⟨J₀, Q, hC⟩ := h_eq_hyp_5490 d ι κ n s (c * k) hn (Nat.mul_pos hc hk)
  have hQ : (0 : ℝ) < (Q : ℝ) + J₀ + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + J₀ + 1), by positivity, ?_⟩
  intro F _ _ hd J z r u g τ γ M h_le_hyp_15032 hz hr hg hM h_matrix_hyp_10
  obtain ⟨hD1, h_step_hyp_28838⟩ := h_step_hyp_20258 F
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + J₀ + 1) * J → ((Q : ℝ) + J₀ + 1) * x ≤ J := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [← mul_assoc, mul_one_div_cancel hQ.ne', one_mul] at this
  have h_eq_hyp_2196 := scale _ h_le_hyp_15032
  have hJ1 : (Q : ℝ) + J₀ + 1 ≤ J := by nlinarith
  have h_lt_hyp_1466 : 0 < J := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q), (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 5 * k * (d + 1) := by rw [h_step_hyp_13634]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_le_hyp_4674 : J ≤ c * J := by nlinarith
  have h_step_hyp_39864 : ((c * k : ℕ) : ℝ) = c * k := by push_cast; ring
  obtain ⟨p, hp, σ, h_not_hyp_164, hkp, hnorm, hG⟩ := hC F hd (c * J) z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (by nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)])
    (by
      have : (Q : ℝ) * discrLogAbsDef_6 F ≤ ((Q : ℝ) + J₀ + 1) * discrLogAbsDef_6 F := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith [(Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
      have e : discrLogAbsDef_6 F = 1 + Real.log |(discr F : ℝ)| := rfl
      rw [← e]
      linarith)
    (fun l => by
      refine ⟨?_, ?_⟩
      · have h1 : logHeightFinrankDef_2 (z l) ≤ τ l * J := (hz l).1
        have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact h1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨((hr i).1).trans h_le_hyp_916, fun a => ?_, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ logHeightFinrankDef_2 ((r i).coeff a) := (h_step_hyp_28838 ((r i).coeff a) 1).2.2.2.1
      have h2 : (Q : ℝ) * logHeightFinrankDef_2 ((r i).coeff a) ≤ J := by
        nlinarith [(Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
      exact h2.trans h_le_hyp_4674)
    (fun j hj => by
      obtain ⟨hg1, h_le_hyp_8336, hγ⟩ := hg j hj
      have hn1 : artinGaloisDef (Algebra.norm ℤ (z (u j))) ≤ d * logHeightFinrankDef_2 (z (u j)) := by
        have := (h_step_hyp_28838 (z (u j)) 1).2.2.2.2.2.2.1
        rwa [hd] at this
      have matrix_linear_eq_lem_13028 : logHeightFinrankDef_2 (z (u j)) ≤ k * J := by
        nlinarith [(hz (u j)).1, (hz (u j)).2]
      refine ⟨hg1.trans h_le_hyp_916, ?_, div_nonneg h_le_hyp_8336 hcpos.le, ?_⟩
      · rw [hcR]
        nlinarith [mul_le_mul_of_nonneg_left matrix_linear_eq_lem_13028 core_arithmetic_exists_lem_828]
      · have e₁ : γ j / c + 1 / ((c * k : ℕ) : ℝ) = (γ j + 1 / k) / c := by
          rw [h_step_hyp_39864]
          field_simp
        have e₂ : (g j : ℝ) * (artinGaloisDef (Algebra.norm ℤ (z (u j))) / (c * J)) =
            (g j * (artinGaloisDef (Algebra.norm ℤ (z (u j))) / J)) / c := by
          field_simp
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_step_hyp_39864]
      have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := by linarith
      have : (k : ℝ) * J ≤ (c * k) * (c * J) := mul_le_mul (by nlinarith) h_le_hyp_4674 h_lt_hyp_1466.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_not_hyp_164, lt_of_le_of_lt h_le_hyp_916 hkp, hnorm, fun G hG' =>
    hG G (Arithmetic2.WittSubspaceWeightNs10.Core.matrix_linear_le_of_prime_lem_30 p _ n h_le_hyp_916 hcpos _ _ γ _ s hG')⟩

end Arithmetic2.V.WittSubspaceNs60
