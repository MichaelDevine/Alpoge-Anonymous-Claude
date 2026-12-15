module
public import Proofs.CoreArithmetic.EffectiveFormCoreArithmetic1554
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNs116
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart5

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm

variable {r : ℕ} {B : Finset (Fin (r + 1))}

abbrev PolynomialRingsNs1086 (r : ℕ) (B : Finset (Fin (r + 1))) : Type :=
  Unit ⊕ Fin (r + 1) ⊕ (Fin (r + 1) × B) ⊕ (Fin (r + 1) × B) ⊕ B

def PolynomialRingsNs1086.matrixLinearDef_20 : PolynomialRingsNs1086 r B := Sum.inl ()

def PolynomialRingsNs1086.artinGaloisDef_50 (l : Fin (r + 1)) : PolynomialRingsNs1086 r B := Sum.inr (Sum.inl l)

def PolynomialRingsNs1086.coreArithmeticDef_68 (l : Fin (r + 1)) (b : B) : PolynomialRingsNs1086 r B := Sum.inr (Sum.inr (Sum.inl (l, b)))

def PolynomialRingsNs1086.shift (l : Fin (r + 1)) (b : B) : PolynomialRingsNs1086 r B :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b))))

def PolynomialRingsNs1086.mvpolyPolyDef_38 (b : B) : PolynomialRingsNs1086 r B := Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))

def mvpolyPolyCardDef_18 (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (PolynomialRingsNs1086 r B) ℤ :=
  rename (fun o : Option (Fin (r + 1)) => o.elim PolynomialRingsNs1086.matrixLinearDef_20 PolynomialRingsNs1086.artinGaloisDef_50) q

theorem card_eq_lem_72 :
    Fintype.card (PolynomialRingsNs1086 r B) =
      1 + (r + 1 + ((r + 1) * B.card + ((r + 1) * B.card + B.card))) := by
  simp [PolynomialRingsNs1086, Fintype.card_sum, Fintype.card_prod]

theorem card_le_lem_1000 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g : ℕ} (hr : r + 1 ≤ g) :
    Fintype.card (PolynomialRingsNs1086 r B) ≤ G g := by
  have hB : B.card ≤ r + 1 := by simpa using B.card_le_univ
  have h3 : (g + 2) ^ 3 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have hm : (r + 1) * B.card ≤ g * g := Nat.mul_le_mul hr (hB.trans hr)
  rw [card_eq_lem_72]
  nlinarith

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1102 {A : Type} [CommRing A] (v : PolynomialRingsNs1086 r B → A)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval v (mvpolyPolyCardDef_18 q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (v PolynomialRingsNs1086.matrixLinearDef_20)
      fun l => v (PolynomialRingsNs1086.artinGaloisDef_50 l)) q := by
  rw [mvpolyPolyCardDef_18, aeval_rename]
  congr 2
  funext o
  cases o <;> rfl

def mvpolyPolyMvpolyDef_160 (μ : MvPolynomial Unit ℤ) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    (o : Fin (r + 1)) : PolynomialRingsNs1086 r B → MvPolynomial (PolynomialRingsNs1086 r B) ℤ
  | Sum.inl () => rename (fun _ => PolynomialRingsNs1086.matrixLinearDef_20) μ
  | Sum.inr (Sum.inl l) => if l = o then X (PolynomialRingsNs1086.artinGaloisDef_50 l) - 1 else 0
  | Sum.inr (Sum.inr (Sum.inl (l, b))) =>
    X (PolynomialRingsNs1086.coreArithmeticDef_68 l b) * X (PolynomialRingsNs1086.artinGaloisDef_50 b.1) - X (PolynomialRingsNs1086.artinGaloisDef_50 l)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) =>
    X (PolynomialRingsNs1086.shift l b) - 1 - X (PolynomialRingsNs1086.coreArithmeticDef_68 l b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) =>
    X (PolynomialRingsNs1086.mvpolyPolyDef_38 b) * X (PolynomialRingsNs1086.artinGaloisDef_50 b.1) ^ e - mvpolyPolyCardDef_18 qs

def absDef_38 (o : Fin (r + 1)) : Finset (PolynomialRingsNs1086 r B) :=
  (Finset.univ.erase o).image PolynomialRingsNs1086.artinGaloisDef_50

def wittSubspaceDef_616 {F : Type} [Field F] (t : F) (ζ : Fin (r + 1) → F) (e : ℕ) (σ : F) :
    PolynomialRingsNs1086 r B → F
  | Sum.inl () => t
  | Sum.inr (Sum.inl l) => ζ l
  | Sum.inr (Sum.inr (Sum.inl (l, b))) => ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) => 1 + ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) => σ / ζ b ^ e

def polynomialRingsDef_576 (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[16] m

end EffectiveForm

end Corollaries.GeneratedCotangent
