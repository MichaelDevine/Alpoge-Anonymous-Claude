module
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNe

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent

namespace PolynomialRingsNs116
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PolynomialRingsNs116 k r)

def coreArithmeticDef_1144 (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Fin Z.n → Z.K :=
  (t / Z.ξ b ^ e)⁻¹ • Z.deriv_sum_eq_lem_42 (t / Z.ξ b ^ e)

def coreArithmeticDef_2838 {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (v : Fin Z.n → Z.K) (J : Fin Z.n → Fin g)
    (i₀ : Fin Z.n) : Z.K :=
  (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ v).det

open Classical in
def coreArithmeticDef_1128 {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (t : Z.K) (e : ℕ) (b : Fin (r + 1)) :
    Finset Z.K :=
  Finset.univ.image (fun I => Z.mvpolyPolyMvpolyDef w I) ∪
    Finset.univ.image
      (fun p : (Fin Z.n → Fin g) × Fin Z.n => Z.coreArithmeticDef_2838 w (Z.coreArithmeticDef_1144 t e b) p.1 p.2)

end PolynomialRingsNs116

end Corollaries.GeneratedCotangent
