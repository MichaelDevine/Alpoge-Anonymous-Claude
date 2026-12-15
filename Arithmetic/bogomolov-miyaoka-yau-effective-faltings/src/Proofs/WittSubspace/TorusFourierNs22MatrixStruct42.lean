import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Proofs.SchemesCurves.AbelianVarietySchemesCurvesNs526

namespace ExplicitBounds.TorusFourierNs22

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev MatrixStruct42 (n : Type) : Type := (n → ℝ) × (n → ℝ)

def ComplexAnalyticNs12 (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def wittSubspaceDef_304 (t : ℂ) : ℂ := exp (Real.pi * I * t)

def matrixDef_856 (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def matrixDef_640 (Ω : Matrix n n ℂ) (a : MatrixStruct42 n) : n → ℂ :=
  Ω *ᵥ matrixDef_856 a.1 + matrixDef_856 a.2

def wittSubspaceDef_82 (a b : MatrixStruct42 n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def wittSubspaceDef_170 (l : (n → ℤ) × (n → ℤ)) : MatrixStruct42 n := (fun i => l.1 i, fun i => l.2 i)

def IsMatrixExistsPred50 (a : MatrixStruct42 n) : Prop :=
  ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = wittSubspaceDef_170 l

def ComplexAnalyticNs112 (Ω : Matrix n n ℂ) (k : ℝ) (F : MatrixStruct42 n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a,
    F a = wittSubspaceDef_304 (k * (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)) * f (matrixDef_640 Ω a)

noncomputable def complex_analytic_prop_lem_48 (k : ℝ) (b : MatrixStruct42 n) (F : MatrixStruct42 n →
    ℂ) (a : MatrixStruct42 n) : ℂ := wittSubspaceDef_304 (k * wittSubspaceDef_82 b a) * F (a + b)

noncomputable def matrixSumMatrixDef_28 (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, wittSubspaceDef_304 ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def matrixDef_518 (Ω : Matrix n n ℂ) (a : MatrixStruct42 n) : ℂ :=
  wittSubspaceDef_304 (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a) * matrixSumMatrixDef_28 Ω (matrixDef_640 Ω a)

noncomputable def matrixDef_680 {m : ℕ} (b : CoreArithmeticStruct10 n m) : MatrixStruct42 n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def combinatoricsGraphDef_348 (m : ℕ) (Ω : Matrix n n ℂ) (a : MatrixStruct42 n)
    (b : CoreArithmeticStruct10 n m) : ℂ :=
  complex_analytic_prop_lem_48 1 (matrixDef_680 b) (matrixDef_518 Ω) ((m : ℝ) • a)

noncomputable def matrixDef_642 (m : ℕ) (Ω : Matrix n n ℂ) (z : n →
    ℂ) (b : CoreArithmeticStruct10 n m) : ℂ :=
  wittSubspaceDef_304 (matrixDef_856 (matrixDef_680 b).1 ⬝ᵥ (matrixDef_640 Ω (matrixDef_680 b) +
    (2 * m : ℂ) • z)) * matrixSumMatrixDef_28 Ω ((m : ℂ) • z + matrixDef_640 Ω (matrixDef_680 b))

end ExplicitBounds.TorusFourierNs22

namespace ExplicitBounds.TorusFourierNs22

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev WittSubspaceStruct296 (n : Type) : Type := (n → ℚ) × (n → ℚ)

def wittSubspaceDef_194 (a b : WittSubspaceStruct296 n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def submoduleMatrixPrimeDef (n : Type) : AddSubgroup (WittSubspaceStruct296 n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def wittSubspaceDef_624 {m : ℕ} (b : CoreArithmeticStruct10 n m) : WittSubspaceStruct296 n :=
  (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def wittSubspaceDef_998 (a : WittSubspaceStruct296 n) : MatrixStruct42 n := (fun i => a.1 i, fun i => a.2 i)

structure ArtinGaloisNs1016 (r : ℕ) (e : ℚ → k) (θ : WittSubspaceStruct296 n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  convex_measure_exists_lem_240 : ∀ a, ∀ l ∈ submoduleMatrixPrimeDef n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + wittSubspaceDef_194 a l) * θ a
  norm_sum_exists_of_card_lem : ∃ c : CoreArithmeticStruct10 n r → ℚ, ∀ a : Fin (2 * r) → WittSubspaceStruct296 n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + wittSubspaceDef_194 (wittSubspaceDef_624 b) (∑ j, a j)) * ∏ i,
        θ (a i + wittSubspaceDef_624 b)

def IsWittSubspaceExistsPred124 (r : ℕ) (θ : WittSubspaceStruct296 n → k) : Prop :=
  ∀ a, ∃ b, r • b ∈ submoduleMatrixPrimeDef n ∧ θ (a + b) ≠ 0

def wittSubspaceDef_944 (m : ℕ) (e : ℚ → k) (θ : WittSubspaceStruct296 n → k) (a : WittSubspaceStruct296 n) (b : CoreArithmeticStruct10 n m) :
    k :=
  e (wittSubspaceDef_194 (wittSubspaceDef_624 b) (m • a)) * θ (m • a + wittSubspaceDef_624 b)

end ExplicitBounds.TorusFourierNs22

namespace ExplicitBounds.TorusFourierNs22

open Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def IsWittSubspacePropPred48 {k : Type} [Field k] (E : ℚ → k) (θ : WittSubspaceStruct296 n → k) (g : k → k) (N : ℕ)
    (U : WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n) : Prop :=
  (∀ l ∈ submoduleMatrixPrimeDef n, U l ∈ submoduleMatrixPrimeDef n) ∧ ∀ a, N • a ∈ submoduleMatrixPrimeDef n →
    g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ submoduleMatrixPrimeDef n → g (E (wittSubspaceDef_194 a b)) = E (wittSubspaceDef_194 (U a) (U b))

end

end ExplicitBounds.TorusFourierNs22

section
open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {w : B.X ⟶ B.X}
  {j : MatrixStruct42 (Fin g) →+ SchemesCurvesPointsNs2 B (e.comp (algebraMap M artinGaloisDef_782))} {σ : RingAut ℂ}

def _root_.ExplicitBounds.WittSubspaceNs492.matrixDef_118 {k : Type} [CommRing k] (s : Matrix (Fin g) (Fin g) ℤ)
    (a : (Fin g → k) × (Fin g → k)) :
    (Fin g → k) × (Fin g → k) := (s.map (↑) *ᵥ a.1, sᵀ.map (↑) *ᵥ a.2)

end ExplicitBounds.TorusFourierNs22

end

namespace ExplicitBounds.TorusFourierNs22

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def IsMvpolyPolyWeightedHomogNeZeroPred2 (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end ExplicitBounds.TorusFourierNs22

namespace ExplicitBounds.TorusFourierNs22

open Matrix MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k}
section

theorem witt_subspace_eq_of_mvpoly_poly_lem_256 {I : Type} {P : MvPolynomial (I ⊕ I) k} {s t : ℕ}
    (h : IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) P (s, t))
    (c : k) (u v : I → k) : eval (Sum.elim (c • u) v) P = c ^ s * eval (Sum.elim u v) P := by
  have key : ∀ m : I ⊕ I →₀ ℕ, (m.prod fun i n => Sum.elim (c • u) v i ^ n) =
      c ^ (Finsupp.weight (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) m).1 *
        m.prod fun i n => Sum.elim u v i ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' a b =>
      rw [map_add, Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _, a, b, Prod.fst_add, pow_add]
      ring
    | single s n => rcases s with s | s <;> simp [Finsupp.weight_single, mul_pow]
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := key m
  rw [h (mem_support_iff.1 hm)] at this
  exact (congrArg _ this).trans (mul_left_comm _ _ _)

end

end ExplicitBounds.TorusFourierNs22
