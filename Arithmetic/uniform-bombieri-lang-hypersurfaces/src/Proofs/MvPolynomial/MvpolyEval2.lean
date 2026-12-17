import Proofs.IntermediateField.IntermediateFieldSubmoduleRingHom2
import Proofs.Derivation.DerivationMvpolyPoly17
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe3
import Proofs.General.AuxLemmas294

set_option autoImplicit false
namespace aux_sym_9017.AuxNs1712
open MvPolynomial

theorem aux_lem_8275 : aux_sym_9017.iUnionDef_3 := by
  intro k _ _ _ N δ
  obtain ⟨B, hB⟩ := comp (k := k) (ι := Fin N) (AuxNs891.MvpolySubmoduleNs14.aux_sym_4440 AuxNs891.AuxNs4234.aux_sym_3032) δ
  refine ⟨B, ?_⟩
  rintro Z ⟨T, hT, e⟩
  obtain ⟨𝒵, h1, h2, h3⟩ := hB Z fun x hx => e.ge fun A hA => hx A (hT A hA) fun y hy => e.le hy A hA
  refine ⟨𝒵, h1, h2, fun W hW => ⟨⟨⟨{A | ∀ y ∈ W, eval y A = 0}, Set.Subset.antisymm (fun x hx => ⟨h2.le ⟨W, hW, hx⟩, fun A hA => hA x hx⟩)
    fun x hx => (h3 W hW).2 x fun A _ hA => hx.2 A hA⟩, (h3 W hW).1⟩, {A | A.totalDegree ≤ B ∧ ∀ y ∈ W, eval y A = 0}, fun A hA => hA.1,
    Set.Subset.antisymm (fun x hx A hA => hA.2 x hx) fun x hx => (h3 W hW).2 x fun A a b => hx A ⟨a, b⟩⟩⟩

end aux_sym_9017.AuxNs1712
