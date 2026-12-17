module
public import Proofs.MvPolynomial.MvpolyIdealLocalization9
public import Proofs.MvPolynomial.MvpolyAlgHomFinset8

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem AuxNs3328.aux_lem_22654 (hF : AuxNs5208) (hρ : AuxNs70 ρ) {T : AuxNs3260 ρ}
    (hT : ∀ j, T.AuxStruct170 j) {t : ℕ} (X : AuxNs3328 T t) (hX : X.algHomDef_80) : X.mvpolyAlgHomDef_32 := by
  obtain ⟨D⟩ := AuxNs3328.aux_lem_1342 hT hX
  exact D.aux_lem_8207 hF hρ hT

end AuxNs3019.AuxNs3294
