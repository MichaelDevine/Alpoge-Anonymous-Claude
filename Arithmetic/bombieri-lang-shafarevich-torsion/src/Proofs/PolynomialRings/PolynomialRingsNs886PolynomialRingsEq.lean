import Proofs.ArtinGalois.UniformPoints2ArtinGaloisNs2372
import Proofs.PolynomialRings.PolynomialRingsNs886LinearRecurrenceNs142
import Proofs.MatrixLinear.MatrixLinearNs1692IdealIffPred14

set_option autoImplicit false
namespace UniformPoints2.PolynomialRingsNs886
open MvPolynomial
theorem polynomial_rings_eq_lem_2496 (dom : PolynomialRingsNs2250.A.MatrixLinearNs1186) (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206) (matrixLinearDef_900 : PolynomialRingsNs1080.MatrixLinearNs1998.IsPolynomialRingsEqPred1598) (exs : PolynomialRingsNs1080.PolynomialRingsNs96.IsPolynomialRingsExistsPred184) (ideal_eq_lem_406 : PolynomialRingsNs1080.PolynomialRingsStruct272) (polynomial_rings_eq_lem_818 : PolynomialRingsNs1080.IdealPrimeStruct74) : UniformPoints2.IsArtinGaloisEqPred1510 := by
  obtain ⟨L⟩ := matrixLinearDef_900
  refine (PolynomialRingsNs2040.PolynomialRingsNs886.computable_tot_deg_le_lem K exs L dom ideal_eq_lem_406 polynomial_rings_eq_lem_818 fun _ _ _ _ => PolynomialRingsNs1080.MatrixLinearNs1692.matrix_linear_eventually_lem_50).imp fun g h => ⟨h.1, fun σ ι κ _ _ α π q w l hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact Nat.zero_le _) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  exact PolynomialRingsNs2040.PolynomialRingsNs886.zmodZmodDef f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ _ le_rfl α _ _ _ (fun a => (totalDegree_rename_le _ _).trans (hq a))
    ((totalDegree_rename_le _ _).trans hw))
end UniformPoints2.PolynomialRingsNs886
