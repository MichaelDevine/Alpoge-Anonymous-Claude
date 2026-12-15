module
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeights2

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

namespace AbelianHeightsNs180

variable {F : Type} [Field F] {δ : ℕ} (f : AbelianHeightsNs180 F δ)

def mvpoly_poly_tot_deg_exists_lem (e : Fin 2) (a : ℕ) : F := (f.form e).coeff (Finsupp.single 0 a + Finsupp.single 1 (δ - a))

def matrixDef_194 (p : Fin 2 × Fin (δ + 1)) : F := f.mvpoly_poly_tot_deg_exists_lem p.1 p.2

def coreArithmeticDef_82 : Matrix (Fin 2 × Fin δ) (Fin 2 × Fin δ) F := fun r c =>
  if (r.2 : ℕ) ≤ (c.2 : ℕ) + δ * (c.1 : ℕ) ∧ (c.2 : ℕ) + δ * (c.1 : ℕ) ≤ δ + r.2 then
    f.mvpoly_poly_tot_deg_exists_lem r.1 (δ + r.2 - ((c.2 : ℕ) + δ * (c.1 : ℕ)))
  else 0

def mvpolyPolyDetDef : F := f.coreArithmeticDef_82.det

def mvpolyPolyMvpolyDef_16 : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (mvpolyPolyMvpolyDef_16 i) (f.form e)

def mvpolyPolyProdDef_40 (j : ℕ) (a : Fin j → Fin δ) : MvPolynomial (Fin 2) F :=
  ∏ i : Fin j, f.mvpolyPolyMvpolyDef_16 i 0 ^ (a i : ℕ) * f.mvpolyPolyMvpolyDef_16 i 1 ^ (δ - 1 - a i)

def ArtinGaloisNs3078 (v : AbsoluteValue F ℝ) : Prop :=
  IsNonarchimedean v ∧ v f.mvpolyPolyDetDef = (⨆ p, v (f.matrixDef_194 p)) ^ (2 * δ)

end AbelianHeightsNs180

def suppCoeffMvpolyDef_4 {F : Type} [Field F] {σ : Type} (P : MvPolynomial σ F) (v : AbsoluteValue F ℝ) : ℝ :=
  ⨆ s : P.support, v (P.coeff s)

end Arithmetic2.PolynomialRingsNs518
