import Proofs.AbelianHeights.ProjectiveVarietiesSaturated
import Proofs.PolynomialRings.SmoothHypersurfacesDefsConvexMeasureNs88

noncomputable section

open MvPolynomial Filter Topology SmoothHypersurfaces
open scoped InnerProductSpace

namespace ProjectiveVarieties

variable {N p : ℕ} {J : Type}

def mvpolyPolyMvpolyDef {A : Type} [CommRing A] {c : ℕ} (G : J → MvPolynomial (Fin N) A) (ι : Fin c → J) (κ : Fin c → Fin N) :
    MvPolynomial (Fin N) A := (Matrix.of fun i j => pderiv (κ j) (G (ι i))).det

def cone_2 (G : J → MatrixLinearNs2040 N) : Set (Fin N → ℂ) := {x | x ≠ 0 ∧ ∀ j, eval x (G j) = 0}

def IsAnalyticCoeffEqPred (U : Set (Fin p → ℂ)) (f : (Fin p → ℂ) → MatrixLinearNs2040 N) : Prop := ∀ α, AnalyticOnNhd ℂ (fun y => (f y).coeff α) U

structure ComplexAnalyticStruct8 (n d a b : ℕ) (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → MatrixLinearNs2040 N) : Prop where
  isOpen : IsOpen U
  holo : ∀ j, IsAnalyticCoeffEqPred U fun y => G y j
  form : ∀ y ∈ U, ∀ j, (G y j).IsHomogeneous d
  smooth : ∀ y ∈ U, ∀ x ∈ cone_2 (G y), ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
    eval x (mvpolyPolyMvpolyDef (G y) ι κ) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (y, x), (∀ i, eval q.2 (G q.1 (ι i)) = 0) → ∀ j, eval q.2 (G q.1 j) = 0
  canonical : ∃ (e : ℕ) (γ : (Fin p → ℂ) → Fin N → (Fin a → Fin (n + 1) → Fin N) → MatrixLinearNs2040 N),
    (∀ l S, IsAnalyticCoeffEqPred U fun y => γ y l S) ∧ ∀ y ∈ U, WittSubspaceNs614 n a b e (Ideal.span (Set.range (G y))) (γ y)

def derivCoeffSumDef (d : ℕ) (G : (Fin p → ℂ) → J → MatrixLinearNs2040 N) (y v : Fin p → ℂ) : J → MatrixLinearNs2040 N :=
  fun j => ∑ α ∈ mvpolyPolyMatrixDef_40 N d, monomial α (fderiv ℂ (fun y' => (G y' j).coeff α) y v)

def IsComplexAnalyticEventuallyPred6 (Z : Set (Fin N → ℂ)) (f : (Fin N → ℂ) → ℂ) : Prop :=
  ∀ x ∈ Z, ∃ g : (Fin N → ℂ) → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ x' in 𝓝[Z] x, f x' = g x'

abbrev ComplexAnalyticStruct16 : Type := lp (fun _ : ℕ => ℂ) 2

abbrev ConvexMeasureNs86 (N : ℕ) (J : Type) : Type := (J → MatrixLinearNs2040 N) → (J → MatrixLinearNs2040 N) →ₗ[ℂ] ComplexAnalyticStruct16

def mvpolyPolyDef_720 (d : ℕ) (θ : ConvexMeasureNs86 N J) (G : (Fin p → ℂ) → J → MatrixLinearNs2040 N) (y v : Fin p → ℂ) : ComplexAnalyticStruct16 := θ (G y) (derivCoeffSumDef d G y v)

def convex_measure_eq_lem_7024 (d : ℕ) (θ : ConvexMeasureNs86 N J) (G : (Fin p → ℂ) → J → MatrixLinearNs2040 N) (y : Fin p → ℂ) : ℝ :=
  matrixDetDef_84 fun i => mvpolyPolyDef_720 d θ G y (Pi.single i 1)

structure ContSuppStruct (n d a b : ℕ) (c : ℝ) (θ : ConvexMeasureNs86 N J) : Prop where
  pos : 0 < c
  cont : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, ComplexAnalyticStruct8 n d a b U G → ∀ v v',
    ContinuousOn (fun y => ⟪mvpolyPolyDef_720 d θ G y v, mvpolyPolyDef_720 d θ G y v'⟫_ℂ) U
  support : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, ComplexAnalyticStruct8 n d a b U G → ∀ y ∈ U, 0 < convex_measure_eq_lem_7024 d θ G y → ∀ v,
    IsEuclidExpNormEventuallyPred (fun s => convex_measure_eq_lem_7024 d θ G (y + s • v)) 0 (c * ‖mvpolyPolyDef_720 d θ G y v‖ ^ 2)
  invariant : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' (g : (Fin p → ℂ) → Matrix (Fin N) (Fin N) ℂ),
    ComplexAnalyticStruct8 n d a b U G → ComplexAnalyticStruct8 n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ cone_2 (G' y) ↔ (g y).mulVec x ∈ cone_2 (G y)) →
      ∀ y ∈ U, ∀ v, ‖mvpolyPolyDef_720 d θ G' y v‖ = ‖mvpolyPolyDef_720 d θ G y v‖
  bound : ∃ (B : ℝ) (e e' : ℕ), ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, ComplexAnalyticStruct8 n d a b U G → ∀ y ∈ U, ∀ (v) (R ρ : ℝ), 1 ≤ R →
    0 ≤ ρ → (∀ j α, ‖(G y j).coeff α‖ ≤ R ∧ ‖(derivCoeffSumDef d G y v j).coeff α‖ ≤ 1) →
    (∀ x ∈ cone_2 (G y), ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
      ρ ≤ ‖eval x (mvpolyPolyMvpolyDef (G y) ι κ)‖) → ‖mvpolyPolyDef_720 d θ G y v‖ * ρ ^ e' ≤ B * R ^ e

def IsDerivSumExistsPred (n d a b : ℕ) (θ : ConvexMeasureNs86 N J) : Prop := ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, ComplexAnalyticStruct8 n d a b U G →
  ∀ y ∈ U, ∀ v, mvpolyPolyDef_720 d θ G y v = 0 → ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, IsComplexAnalyticEventuallyPred6 (cone_2 (G y)) (Y i)) ∧
    ∀ x ∈ cone_2 (G y), (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
      ∀ j, ∑ i, eval x (pderiv i (G y j)) * Y i x = eval x (derivCoeffSumDef d G y v j)

def MatrixLinearNs206 (a b : ℕ) : Prop := ∀ (N n d : ℕ) (J : Type) [Fintype J], ∃ (c : ℝ) (θ : ConvexMeasureNs86 N J),
  ContSuppStruct n d a b c θ ∧ IsDerivSumExistsPred n d a b θ

end ProjectiveVarieties
