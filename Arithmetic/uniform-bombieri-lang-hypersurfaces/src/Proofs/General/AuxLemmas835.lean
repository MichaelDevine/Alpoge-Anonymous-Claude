import Proofs.General.AuxDefs28
import Proofs.General.AuxLemmas684
import Proofs.MvPolynomial.MvpolyPolyRingHom43
import Proofs.Derivation.DerivationMvpolyPoly40
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly106
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly107
import Proofs.IntermediateField.IntermediateFieldValuationDerivation33
import Proofs.General.AuxLemmas63
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly38
import Proofs.Valuation.ValuationDerivationPolyEq3
import Proofs.Valuation.ValuationPolyCoeffLe
import Proofs.Valuation.ValuationPolyLocalRingLt
import Proofs.Derivation.DerivationKaehlerLinearMap
import Proofs.IntermediateField.IntermediateFieldValuationDerivation43
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe13
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly62
import Proofs.MvPolynomial.MvpolyMatrixDet125
import Proofs.NumberField.NumberFieldPlaceMvpolyLe11
import Proofs.NumberField.NumberFieldMvpoly7
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly55
import Proofs.MvPolynomial.MvpolyPolyLocalRing
import Proofs.MvPolynomial.MvpolyLocalizationOptionExists
import Proofs.MvPolynomial.MvpolyFinsetCoeff20
import Proofs.Valuation.ValuationMvpolyPoly8
import Proofs.MvPolynomial.MvpolyPolyFinsetLt
import Proofs.MvPolynomial.MvpolyIdealLocalRingIff2
import Proofs.MvPolynomial.MvpolyAlgHomCoeffNeZero
import Proofs.IntermediateField.IntermediateFieldValuationDerivation39
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly96
import Proofs.Valuation.ValuationDerivationMvpolyEq4
import Proofs.Derivation.DerivationMvpolyPolyEq22
import Proofs.Derivation.DerivationMvpolyMatrixEq40
import Proofs.MvPolynomial.MvpolyFinsetCard16
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly112
import Proofs.Valuation.ValuationDerivationMvpolyMem3
import Proofs.Valuation.ValuationDerivationMvpolyMem4

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.aux_sym_6159

theorem aux_lem_27563 {G : ℕ → ℕ} (h₀ : aux_sym_8606 G) (aux_sym_8186 : AuxNs5983 G^[99 ^ 0] AuxNs32.AuxNs263) : AuxNs210 (aux_sym_1727 G) := by
  have h₁ := h₀.aux_sym_1727
  have l := AuxNs2660.aux_sym_7389
  have lb := aux_lem_29357 (AuxNs289.aux_lem_29315 AuxNs289.aux_sym_10260 AuxNs289.aux_lem_27291 AuxNs289.aux_decl_940)
    AuxNs289.aux_lem_5944
  have un := aux_lem_14064 aux_lem_27646 aux_lem_12359 AuxNs1778 lb aux_lem_13388
  have aux_sym_10535 := l.pole (l.finite AuxNs5957.aux_lem_28544 l.place)
  have ce := h₀.aux_lem_28837 0 fun _ h => AuxNs228.aux_lem_30814 _ _ h
  have aux_sym_8154 := h₀.aux_lem_28837 0 fun _ h => AuxNs228.aux_lem_19657 _ _ h (aux_sym_8186.at h₀ 0)
  have aux_sym_3 := h₀.aux_lem_28837 0 fun _ h => AuxNs228.aux_lem_1378 _ _ h (aux_sym_8186.at h₀ 0)
  have fa := h₀.aux_lem_28837 1 fun _ h => AuxNs228.aux_lem_10342 _ _ h (aux_sym_8186.at h₀ 1) (aux_sym_8154.at h₀ 1)
  have al := h₀.aux_lem_28837 1 fun _ h => l.aux_sym_4310 aux_sym_10535 _ _ h (aux_sym_8186.at h₀ 1) (ce.at h₀ 1) (aux_sym_3.at h₀ 1)
  have aux_sym_2891 := h₀.aux_lem_28837 2 fun _ h => l.simple _ _ h (aux_sym_8186.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have aux_sym_1403 := h₀.aux_lem_28837 0 fun _ h => Field.aux_lem_23329 _ _ h (aux_sym_8186.at h₀ 0)
  have re := h₀.aux_lem_28837 0 fun _ h => aux_lem_20137 aux_lem_27646 _ _ h (aux_sym_8186.at h₀ 0)
  have ge := h₀.aux_lem_28837 1 fun _ h =>
    aux_lem_22546 aux_lem_27646 AuxNs5957.aux_sym_1777 _ _ h (aux_sym_8186.at h₀ 1) (aux_sym_1403.at h₀ 1)
  have aux_sym_6198 := h₀.aux_lem_28837 2 fun _ h => aux_lem_22703 aux_lem_27646 aux_lem_20526 aux_lem_12359 AuxNs1778
    aux_lem_23845 aux_lem_26239 un aux_lem_30498 _ _ h (aux_sym_8186.at h₀ 2) (ge.at h₀ 2)
  have st := h₀.aux_lem_28837 3 fun _ h =>
    aux_lem_6192 aux_lem_20526 aux_lem_17759 _ _ h (aux_sym_8186.at h₀ 3) (re.at h₀ 3) (aux_sym_6198.at h₀ 3)
  exact ⟨h₁, AuxNs5957.aux_lem_28544, AuxNs5957.aux_lem_7385, AuxNs5957.aux_lem_4631,
    AuxNs416.AuxNs4368.aux_lem_12964 AuxNs5957.aux_lem_28544 l.place AuxNs416.AuxNs4368.aux_lem_8197,
    aux_lem_26239, lb, aux_lem_17759, aux_lem_20526, aux_lem_13388, Field.aux_lem_1053,
    Field.aux_lem_20980, AuxNs6103.aux_lem_6597, aux_sym_8186.next h₀, ce.next h₀,
    h₀.aux_lem_2203 fun _ h => AuxNs32.aux_sym_1864 _ _ h (aux_sym_8186.at h₀ 0).1 (aux_sym_8186.at h₀ 0).2.2.2.1,
    ge.next h₀, re.next h₀, st.next h₀,
    h₁.aux_lem_2203 fun _ h => AuxNs228.aux_lem_14257 AuxNs289.aux_sym_10260 AuxNs289.aux_lem_27291 AuxNs289.aux_decl_940 _ _ h
      ((aux_sym_8186.next h₀).at h₁ 0) ((aux_sym_8154.next h₀).at h₁ 0) ((aux_sym_3.next h₀).at h₁ 0),
    h₁.aux_lem_2203 fun _ h => l.model _ _ h ((aux_sym_8186.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((aux_sym_2891.next h₀).at h₁ 0)⟩

theorem aux_sym_9494 (p : AuxNs2938.AuxNs5867) (s : AuxNs1675) (aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4) (aux_sym_2126 : AuxNs6255.numberFieldDef_198)
    (lower : AuxNs6255.numberFieldPolyFinrankDef_13) (aux_sym_4531 : intermediateFieldDerivationAlgHomDef) {G₀ G : ℕ → ℕ} (h₀ : aux_sym_8606 G) (h_step_44909 : ∀ b, G₀ b ≤ G b) :
    (aux_sym_6159.auxDef_9033 G₀ → AuxNs5983 (aux_sym_1727^[11] G) (AuxNs239 auxDef_9775)) ∧
      (logDef_5 G₀ → AuxNs5983 (aux_sym_1727^[11] G) (AuxNs239 fun d _ => numberFieldFinrankLogDef_55 d)) := by
  have t := aux_lem_27563 (h₀.aux_sym_9103 3) fun _ h => aux_lem_22941 _ _ ⟨h₀, h⟩
  have le := fun b => ((h_step_44909 b).trans (h₀.aux_sym_4452 0 3 b)).trans ((h₀.aux_sym_9103 3).aux_sym_5424 b)
  have h_step_17387 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [h_step_17387]
  generalize aux_sym_1727 (aux_sym_1727^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.aux_sym_1727.aux_sym_1727.aux_sym_1727.aux_sym_1727
  have up := fun b => (((h₄.aux_sym_5424 b).trans (h₄.aux_sym_1727.aux_sym_5424 b)).trans (h₄.aux_sym_1727.aux_sym_1727.aux_sym_5424 b)).trans
    (h₄.aux_sym_1727.aux_sym_1727.aux_sym_1727.aux_sym_5424 b)
  have aux_sym_6979 := aux_lem_20197 t p aux_sym_10018 h₈ (fun b => (le b).trans (up b)) up (aux_lem_5154 t p aux_sym_4531)
  exact ⟨fun v => aux_lem_31798 s aux_sym_2126 lower h₈.aux_sym_1727.aux_sym_1727 (aux_sym_6979.1 v),
    fun v _ h => aux_sym_6979.2 v _ fun b => (h₈.aux_sym_1727.aux_sym_1727.aux_sym_1554 (by norm_num) b).trans (h b)⟩

end aux_sym_5167.aux_sym_7962.AuxNs2938
