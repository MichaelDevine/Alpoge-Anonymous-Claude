import Proofs.PolynomialRings.ConstantTupleSuppSubsetPred2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.Sized2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

class PolynomialRingsNs10 where
  sz : ℕ → ℕ
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ k, 100 * k ^ 3 + 24 ≤ sz k

variable [PolynomialRingsNs10]

abbrev CoreArithmeticNs30 (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (PolynomialRingsNs10.sz k)) × (Fin s → Fin (k * k * PolynomialRingsNs10.sz k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)

section polynomialRingsDef_1060
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure ConvexMeasureConeNs24 : Prop where
  le : s ≤ k
  pos : 0 < artinGaloisDef_1422 k s
  nu : sumDef_160 k s 0 < 1
  count : polynomialRingsDef_984 k s s / PolynomialRingsNs10.sz k < (artinGaloisDef_1422 k s / 2) ^ Fintype.card (ConvexMeasureNs106 (absDef_140 ι κ φ n s))
  theta : 3 ≤ artinGaloisDef_1422 k s * PolynomialRingsNs10.sz k
  measurableDef_6 : matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s < PolynomialRingsNs10.sz k
  log : (k + 1 : ℝ) * Real.log ((matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤ polynomialRingsDef_244 k / k * PolynomialRingsNs10.sz k
  IsCombinatoricsGraphIffPred16 : (k + 2) ^ s * ((1 + (matrixLinearDef_164 ι n s k + 1) ^ Fintype.card ι) + 4) ≤ PolynomialRingsNs10.sz k

variable {ι κ φ s k}
def absDef_454 (x : CoreArithmeticNs30 ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (PolynomialRingsNs10.sz k : ℝ≥0)
def absDef_50 (x : CoreArithmeticNs30 ι φ s k) : CombinatoricsGraphNs618 ι κ φ s → ℝ≥0
  | .inl l => absDef_454 x l
  | .inr (.inr (.inr (.inl (_, l)))) => absDef_454 x l
  | _ => 1
def polynomialRingsDef_682 (x : CoreArithmeticNs30 ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (PolynomialRingsNs10.sz k : ℝ)

variable (κ)
open Classical in
def polynomialRingsDef_1220 (x : CoreArithmeticNs30 ι φ s k) (i : Fin s) : CombinatoricsGraphNs618 ι κ φ s → ℝ≥0 := fun l => if l ∈ IsAbsLePred118 κ i then absDef_50 x l else 0

open Classical in
def polynomialRingsDef_996 (x : CoreArithmeticNs30 ι φ s k) (i : Fin s) (Pre : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)))) :
    WittSubspaceNs74 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)) where
  z := .inr (.inl i)
  T := IsAbsLePred118 κ i
  θ := artinGaloisDef_1422 k s
  ω := polynomialRingsDef_1220 κ x i
  γ := polynomialRingsDef_222 k s (i + 1) (polynomialRingsDef_682 x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n }

def absDef_298 (x : CoreArithmeticNs30 ι φ s k) : ℕ → ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)))
  | 0 => absDef_304 κ n
  | j + 1 => if h : j < s then absDef_298 x j ⊓ (polynomialRingsDef_996 κ n x ⟨j, h⟩ (absDef_298 x j)).K (.inl ()) else absDef_298 x j

def polynomialRingsDef_194 (x : CoreArithmeticNs30 ι φ s k) (i : Fin s) : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k))) :=
  (polynomialRingsDef_996 κ n x i (absDef_298 κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def polynomialRingsDef_1060 (x : CoreArithmeticNs30 ι φ s k) : WittSubspaceNs848 where
  ι := CombinatoricsGraphNs618 ι κ φ s
  V := CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)
  fin := inferInstance
  dec := h_step_hyp_45430 ι κ φ s
  k := PolynomialRingsNs10.sz k
  n := n
  dep := absDef_140 ι κ φ n s
  τ := absDef_50 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => polynomialRingsDef_996 κ n x i (absDef_298 κ n x i)
end polynomialRingsDef_1060

end Arithmetic2.ConstantTuple.Sized2
