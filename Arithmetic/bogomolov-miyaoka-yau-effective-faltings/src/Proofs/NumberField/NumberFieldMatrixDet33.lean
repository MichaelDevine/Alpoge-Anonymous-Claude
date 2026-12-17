module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero9

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389

namespace AuxNs455
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : AuxNs455 k r)

def auxDef_5511 (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Fin Z.n → Z.K :=
  (t / Z.ξ b ^ e)⁻¹ • Z.aux_sym_5438 (t / Z.ξ b ^ e)

def matrixDetDef_38 {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (v : Fin Z.n → Z.K) (J : Fin Z.n → Fin g)
    (i₀ : Fin Z.n) : Z.K :=
  (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ v).det

open Classical in
def finsetDef_178 {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (t : Z.K) (e : ℕ) (b : Fin (r + 1)) :
    Finset Z.K :=
  Finset.univ.image (fun I => Z.aux_sym_14 w I) ∪
    Finset.univ.image
      (fun p : (Fin Z.n → Fin g) × Fin Z.n => Z.matrixDetDef_38 w (Z.auxDef_5511 t e b) p.1 p.2)

end AuxNs455

end AuxNs3019.AuxNs4389
