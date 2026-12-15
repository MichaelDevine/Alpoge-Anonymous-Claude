module
public import Proofs.AbelianHeights.AbelianHeightsRootsNsRootsHyperbolic
public import Proofs.ArtinGalois.ArtinGaloisNs1996ArtinGaloisNs2880

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsRootsNs

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement Arithmetic2.AmpleCotangent.ArtinGaloisNs1996

def primeDef_144 {k n : ℕ} (j : Fin (k + 1)) : Fin (k + n + 1) := ⟨j, by omega⟩

def abelianHeightsDef_262 {k n : ℕ} (i : Fin n) : Fin (k + n + 1) := ⟨k + 1 + i, by omega⟩

def coreArithmeticDef_2378 {A : Type} {k n : ℕ} (ρ : Fin (k + 1) → A) (x : Fin n → A) : Fin (k + n + 1) → A := fun i =>
  if h : (i : ℕ) < k + 1 then ρ ⟨i, h⟩ else x ⟨i - (k + 1), by have := i.isLt; omega⟩

def mvpolyPolyDef_618 {k n : ℕ} (a : Fin (k + 2)) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  Fin.cases 0 (fun j => X (primeDef_144 j)) a

def IsMvpolyPolyLtPred2 (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.filter fun p => p.1 < p.2

def mvpolyPolyProdDef_32 (k n : ℕ) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  (∏ j : Fin (k + 1), X (primeDef_144 j)) * (∏ p ∈ IsMvpolyPolyLtPred2 k, (X (primeDef_144 p.1) - X (primeDef_144 p.2))) *
    ∏ i : Fin n, ∏ a : Fin (k + 2), (X (abelianHeightsDef_262 i) - mvpolyPolyDef_618 a)

def cardDef_100 (k n : ℕ) : ℕ := (k + 1) + (IsMvpolyPolyLtPred2 k).card + n * (k + 2)

theorem mvpoly_poly_eq_lem_522 (k n : ℕ) : (mvpolyPolyProdDef_32 k n).IsHomogeneous (cardDef_100 k n) := by
  have matrixLinearDef_1242 : ∀ (i : Fin n) (a : Fin (k + 2)),
      (X (abelianHeightsDef_262 i) - mvpolyPolyDef_618 a : MvPolynomial (Fin (k + n + 1)) ℤ).IsHomogeneous 1 := by
    intro i a
    refine (isHomogeneous_X _ _).sub ?_
    cases a using Fin.cases with
    | zero => exact isHomogeneous_zero _ _ _
    | succ j => exact isHomogeneous_X _ _
  have h1 := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 1))) (fun j => X (primeDef_144 j)) (fun _ => 1)
    (fun j _ => isHomogeneous_X (R := ℤ) (primeDef_144 (n := n) j))
  have h2 := IsHomogeneous.prod (IsMvpolyPolyLtPred2 k) (fun p => (X (primeDef_144 p.1) - X (primeDef_144 p.2) :
    MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => 1) (fun p _ => (isHomogeneous_X _ _).sub (isHomogeneous_X _ _))
  have h3 := IsHomogeneous.prod (Finset.univ : Finset (Fin n)) (fun i => ∏ a : Fin (k + 2),
    (X (abelianHeightsDef_262 i) - mvpolyPolyDef_618 a : MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => k + 2)
    (fun i _ => by
      simpa using IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) _ (fun _ => 1) (fun a _ => matrixLinearDef_1242 i a))
  have := (h1.mul h2).mul h3
  simpa [mvpolyPolyProdDef_32, cardDef_100, mul_comm] using this

def abelianHeightsDef_660 {k n : ℕ} (Q : ArtinGaloisNs2880 (k + n)) {d : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin d) Q.K (Derivation ℚ Q.K Q.K))
    (hg : aeval Q.x (mvpolyPolyProdDef_32 k n) ≠ 0) : Pair where
  K := Q.K
  M := k + n
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  adjoin_x := Q.adjoin_x
  n := d
  deriv_sum_eq_of_coeff_lem := deriv_sum_eq_of_coeff_lem
  r := 1
  g := fun _ => mvpolyPolyProdDef_32 k n
  deg := fun _ => cardDef_100 k n
  homogeneous := fun _ => mvpoly_poly_eq_lem_522 k n
  proper := ⟨0, hg⟩

def IsMvpolyPolyIdealExistsPred194 : Prop :=
  ∀ (k n e : ℕ) (ε : ℝ), 0 < ε → ∀ P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ), P₀.IsPrime → X 0 - 1 ∈ P₀ →
    (∀ j, X j ∉ P₀) → (∀ j l, j ≠ l → X j - X l ∉ P₀) →
    ∃ (q : MvPolynomial (Fin (k + n + 1)) ℚ) (C : ℝ), q ∉ Ideal.map (rename (primeDef_144 (n := n))) P₀ ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
        (∀ G ∈ P₀, aeval ρ G = 0) → ∀ x : Fin n → L, aeval (coreArithmeticDef_2378 ρ x) q ≠ 0 →
          ∑ i, logHeightDef_10 ρ (x i) ≤ sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred6 ρ ∪ ⋃ i, IsPrimeSpectrumAbsExistsPred8 ρ (x i)) +
            ε * logHeight (coreArithmeticDef_2378 ρ x) + log |(discr L : ℝ)| + e * C

end Arithmetic2.AbelianHeightsRootsNs
