import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.ConeCoreArithmeticNs2252

noncomputable section

namespace Arithmetic2.MilnorWood.Cone

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

theorem polynomial_rings_eq_lem_4052 : IsPolynomialRingsEqPred1164 := by
  intro h_step_hyp_55808 hPL hSP n X O
  obtain ⟨⟨s, hs⟩, hP⟩ := h_step_hyp_55808 n X
  obtain ⟨d, y, T, hinj, h0, h1, htop, hyT, -⟩ := hP s hs
  let C : PolynomialRingsNs966.ConvexMeasureNs2086 d :=
    { K := X.K, n := n, y := y, T := T, D := X.D, injective := hinj, zero := h0, one := h1,
      top := htop, basis := hyT ▸ X.basis, dual := hyT ▸ X.dual }
  have hC : C.τ = X.τ := hyT
  obtain ⟨hq, hl⟩ := hPL d C O
  rw [hC] at hq hl
  exact ⟨hq, hl, fun π hπ log_height_le_lem_26 hlt => hSP d C O π log_height_le_lem_26 hπ hlt⟩

end Arithmetic2.MilnorWood.Cone
