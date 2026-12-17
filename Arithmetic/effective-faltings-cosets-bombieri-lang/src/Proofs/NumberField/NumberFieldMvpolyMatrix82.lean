module
public import Proofs.NumberField.NumberFieldMvpolyAlgHom13
public import Proofs.NumberField.NumberFieldMatrixDet33

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def numberFieldMvpolyDef_13 {k : Type} [Field k] [NumberField k] (Z : AuxNs455 k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) : Fin ω.g → Fin Z.n → Z.K :=
  fun a i => Z.aux_sym_198 ω a (Z.D i)

def numberFieldMvpolyISupDef {k : Type} [Field k] [NumberField k] (Z : AuxNs455 k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) (t : Z.K) (e : ℕ) {F : Type} [Field F]
    (φ : aux_sym_5167.V.AuxStruct13 Z.K F) (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) : ℝ :=
  ⨆ f : Z.finsetDef_178 (numberFieldMvpolyDef_13 Z ω) t e b, v (φ.val f)

def matrixDetDef_8 {k : Type} [Field k] [NumberField k] (Z : AuxNs455 k r) (w : aux_sym_4987 r B → Z.K)
    {F : Type} [Field F] (φ : aux_sym_5167.V.AuxStruct13 Z.K F) (I : Fin Z.n → aux_sym_4987 r B) : F :=
  (Matrix.of fun j t => φ.val (Z.D j (w (I t))) / φ.val (w (I t))).det

def auxDef_4349 (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[10] m

def auxDef_1834 (G : ℕ → ℕ) (m d : ℕ) : ℕ := 2 * G (G^[12] m + d)

end aux_sym_7037

end AuxNs3019.AuxNs4389
