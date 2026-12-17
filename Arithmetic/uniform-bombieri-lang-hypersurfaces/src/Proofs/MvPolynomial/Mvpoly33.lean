import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs11

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

theorem aux_lem_18286 : auxDef_9875 := by
  intro h_step_49430 hPL hSP n X O
  obtain ⟨⟨s, hs⟩, hP⟩ := h_step_49430 n X
  obtain ⟨d, y, T, hinj, h0, h1, htop, hyT, -⟩ := hP s hs
  let C : AuxNs2938.AuxNs6477 d :=
    { K := X.K, n := n, y := y, T := T, D := X.D, injective := hinj, zero := h0, one := h1,
      top := htop, basis := hyT ▸ X.basis, dual := hyT ▸ X.dual }
  have hC : C.τ = X.τ := hyT
  obtain ⟨hq, hl⟩ := hPL d C O
  rw [hC] at hq hl
  exact ⟨hq, hl, fun π hπ aux_sym_2075 hlt => hSP d C O π aux_sym_2075 hπ hlt⟩

end aux_sym_5167.aux_sym_7962.Cone
