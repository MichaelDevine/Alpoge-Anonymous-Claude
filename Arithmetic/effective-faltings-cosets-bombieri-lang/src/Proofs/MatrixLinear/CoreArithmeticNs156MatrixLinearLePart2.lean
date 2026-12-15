module
public import Proofs.WittSubspace.CoreArithmeticNs156WittSubspaceNs616Part2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace MatrixLinearNs2590

theorem matrix_linear_le_lem_20 {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ))) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end MatrixLinearNs2590

theorem matrix_linear_eq_lem_1654 : ∀ (_ : WittSubspaceNs616) (_ : WittSubspaceNs294), MatrixLinearNs2590 := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have h_le_hyp_838 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := supp_iff_lem_50.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [supp_iff_lem_32.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, h_step_hyp_3804⟩ := hκ p hp K (Fin 2) (primeDef_54 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ h_le_hyp_838
  refine ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (submodule_abs_exists_lem_22 hγ (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => Nat.succ_pos m) hh) h_step_hyp_3804)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have h_eq_hyp_4562 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact MatrixLinearNs2590.matrix_linear_le_lem_20 hIc)
  simpa using h_eq_hyp_4562

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
