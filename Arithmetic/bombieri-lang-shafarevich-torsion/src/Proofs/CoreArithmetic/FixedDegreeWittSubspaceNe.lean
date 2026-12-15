import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrix

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField

private lemma witt_subspace_ne_zero_of_matrix_lem (hD : ArtinGaloisNs58) {F ι : Type} [Field F] {n : ℕ}
    (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (i : Fin n) : (MatrixCardStruct M τ).2 i i ≠ 0 := by
  unfold MatrixCardStruct
  split_ifs with h
  · obtain ⟨Y, B, h_step_hyp_56102⟩ := hD F ι n M τ h
    have hs : PolynomialRingsNs46 M τ (Classical.epsilon fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        PolynomialRingsNs46 M τ p.1 p.2).1 (Classical.epsilon fun p : Matrix ι (Fin n) F ×
        Matrix (Fin n) (Fin n) F => PolynomialRingsNs46 M τ p.1 p.2).2 :=
      Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        PolynomialRingsNs46 M τ p.1 p.2) ⟨(Y, B), h_step_hyp_56102⟩
    intro h0
    have hi := hs.2.2.1 i
    rw [h0, zero_mul] at hi
    exact h i.succ hi.symm
  · simp

private lemma det_prod_ne_zero_lem_2 {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : WittSubspaceFactorsNs F s r)
    (b : Bool) : d.computableDef_40 b ≠ 0 := by
  have nat_deg_eq_of_mvpoly_poly_lem_12 : d.tensorLiouvilleDef_6 ≠ 0 := (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  cases b <;> simp [WittSubspaceFactorsNs.computableDef_40, nat_deg_eq_of_mvpoly_poly_lem_12]

theorem core_arithmetic_eq_lem_2564 : IsWittSubspaceNeZeroPred40 := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_le_hyp_8720, -, -, -, -, hK, -⟩ := hP
  refine ⟨fun l => h_le_hyp_8720.ne_zero l, fun a => ⟨(hK.1 a).1, det_prod_ne_zero_lem_2 d a⟩, fun j => ⟨?_, ?_⟩⟩
  · exact hC.2.2.1 j
  · intro f i
    exact witt_subspace_ne_zero_of_matrix_lem hD _ _ i

end Arithmetic2.FixedDegree
