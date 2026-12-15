module
public import Proofs.AbelianHeights.LogCotangentHomogeneous2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs284
open MvPolynomial

variable (S : Type) [Fintype S] [DecidableEq S] (r : ℕ)

abbrev CoreArithmeticNs1836 : Type := Option (S × Fin 4)

def dim : ℕ := Fintype.card (Fin (r + 1) × CoreArithmeticNs1836 S) - 1

def abelianHeightsDef_4 : Fin (r + 1) × CoreArithmeticNs1836 S ≃ Fin (dim S r + 1) :=
  Fintype.equivFinOfCardEq (Nat.sub_add_cancel Fintype.card_pos).symm

abbrev PolynomialRingsNs1582 (ι : Type) : Type :=
  ((Fin (r + 1) × CoreArithmeticNs1836 S) × (Fin (r + 1) × CoreArithmeticNs1836 S)) ⊕ (ι × CoreArithmeticNs1836 S) ⊕ (Fin (r + 1) × S × Fin 3)

variable {S r}

def Y {R : Type} [CommSemiring R] (p : Fin (r + 1) × CoreArithmeticNs1836 S) : MvPolynomial (Fin (dim S r + 1)) R :=
  X (abelianHeightsDef_4 S r p)

def abelian_heights_le_lem_14 (s : S) (j : Fin 2) : CoreArithmeticNs1836 S := some (s, ![0, 2] j)

def den (s : S) (j : Fin 2) : CoreArithmeticNs1836 S := some (s, ![1, 3] j)

variable {k : Type} [Field k] {ι : Type}

def mvpolyPolyAbsDef_2 (l : Fin (r + 1)) (s : S) (t : Fin 3) : MvPolynomial (Fin (dim S r + 1)) k :=
  ![Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2,
    Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none),
    Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2] t

def eqns (ρ : ι → MvPolynomial (Fin (r + 1)) k) : PolynomialRingsNs1582 S r ι → MvPolynomial (Fin (dim S r + 1)) k
  | .inl (p, q) => Y p * Y q - Y (p.1, q.2) * Y (q.1, p.2)
  | .inr (.inl (i, κ)) => rename (fun m => abelianHeightsDef_4 S r (m, κ)) (ρ i)
  | .inr (.inr (l, s, t)) => mvpolyPolyAbsDef_2 l s t

variable (S)

def cardDef_118 (g : ℕ) : Fin g ⊕ (S × Fin 2) ≃ Fin (g + Fintype.card (S × Fin 2)) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv

variable {S}

def mvpolyPolyDef_1274 (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (j : Fin (dim S r + 1)) : Finset (Fin (dim S r + 1)) :=
  Finset.univ.filter fun j' =>
    (((abelianHeightsDef_4 S r).symm j').1 ∈ Λ ((abelianHeightsDef_4 S r).symm j).1 ∧ ((abelianHeightsDef_4 S r).symm j').2 = ((abelianHeightsDef_4 S r).symm j).2) ∨
      (((abelianHeightsDef_4 S r).symm j).2 ≠ none ∧ ((abelianHeightsDef_4 S r).symm j').1 = ((abelianHeightsDef_4 S r).symm j).1)

def mvpolyPolyMvpolyDef_312 (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1)) (κ : CoreArithmeticNs1836 S)
    (q : Fin (r + 1) × CoreArithmeticNs1836 S) : MvPolynomial (Fin (dim S r + 1)) k :=
  if q.2 = κ then Y (b, κ) * rename (fun m => abelianHeightsDef_4 S r (m, κ)) (c q.1) else 0

def mvpolyPolyDef_174 (M : ℕ) (s : S) (j : Fin 2) (b : Fin (r + 1)) (κ : CoreArithmeticNs1836 S) (q : Fin (r + 1) × CoreArithmeticNs1836 S) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  if q = (b, none) then -Y (b, κ) ^ (M + 1)
  else if q = (b, abelian_heights_le_lem_14 s j) then
    (if κ = none then Y (b, none) ^ M * Y (b, den s j) else Y (b, κ) ^ (M + 1))
  else 0

variable {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def coeff (ω : PolynomialRingsNs1216 ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2))) (j j' : Fin (dim S r + 1)) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  match (cardDef_118 S ω.g).symm a with
  | .inl a => mvpolyPolyMvpolyDef_312 (ω.c a ((abelianHeightsDef_4 S r).symm j).1) ((abelianHeightsDef_4 S r).symm j).1 ((abelianHeightsDef_4 S r).symm j).2 ((abelianHeightsDef_4 S r).symm j')
  | .inr (s, t) => mvpolyPolyDef_174 ω.M s t ((abelianHeightsDef_4 S r).symm j).1 ((abelianHeightsDef_4 S r).symm j).2 ((abelianHeightsDef_4 S r).symm j')

def suppCoeffDef {F : Type} [Field F] (c : S → F) : CoreArithmeticNs1836 S → F
  | none => 1
  | some (s, t) => ![c s, (c s)⁻¹, 1 - c s, (1 - c s)⁻¹] t

def schemesCurvesDef_318 {F : Type} [Field F] (z : Fin (r + 1) → F) (c : S → F) : Fin (dim S r + 1) → F :=
  fun j => z ((abelianHeightsDef_4 S r).symm j).1 * suppCoeffDef c ((abelianHeightsDef_4 S r).symm j).2

end Corollaries.LogCotangent.PolynomialRingsNs284
