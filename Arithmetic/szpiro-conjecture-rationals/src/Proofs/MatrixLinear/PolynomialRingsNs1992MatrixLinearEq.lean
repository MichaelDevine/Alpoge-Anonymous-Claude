import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart2

open MvPolynomial Finsupp PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

theorem matrix_linear_eq_lem_2428 : IsPolynomialRingsEqPred1568 := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := witt_subspace_exists_lem_40 hP hP0
  have h_le_hyp_838 : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := supp_iff_lem_50.1 (witt_subspace_le_lem_594 h1) a ha
    rw [supp_iff_lem_32.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ h_le_hyp_838
  refine ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (submodule_abs_exists_lem_22 hγ (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := witt_subspace_mem_lem_202 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end Arithmetic2.PolynomialRingsNs1992
