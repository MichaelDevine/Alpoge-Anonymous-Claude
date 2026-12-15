module
public import Proofs.PolynomialRings.GeneratedCotangentRelationsMvpolyPoly98
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmetic1144

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def mvpolyPolyDef_884 {k : Type} [Field k] [NumberField k] (Z : PolynomialRingsNs116 k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) : Fin ω.g → Fin Z.n → Z.K :=
  fun a i => Z.sum_eq_lem_32 ω a (Z.D i)

def mvpolyPolyDef_396 {k : Type} [Field k] [NumberField k] (Z : PolynomialRingsNs116 k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) (t : Z.K) (e : ℕ) {F : Type} [Field F]
    (φ : Arithmetic2.V.CoreArithmeticNs62 Z.K F) (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) : ℝ :=
  ⨆ f : Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 Z ω) t e b, v (φ.val f)

def wittSubspaceDef_178 {k : Type} [Field k] [NumberField k] (Z : PolynomialRingsNs116 k r) (w : PolynomialRingsNs1086 r B → Z.K)
    {F : Type} [Field F] (φ : Arithmetic2.V.CoreArithmeticNs62 Z.K F) (I : Fin Z.n → PolynomialRingsNs1086 r B) : F :=
  (Matrix.of fun j t => φ.val (Z.D j (w (I t))) / φ.val (w (I t))).det

def polynomialRingsDef_392 (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[10] m

def polynomialRingsDef_172 (G : ℕ → ℕ) (m d : ℕ) : ℕ := 2 * G (G^[12] m + d)

end EffectiveForm

end Corollaries.GeneratedCotangent
