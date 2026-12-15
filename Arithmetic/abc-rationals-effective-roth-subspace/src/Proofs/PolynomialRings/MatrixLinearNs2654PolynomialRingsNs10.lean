import Proofs.PolynomialRings.CoreArithmeticNs200PolynomialRings1178

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.MatrixLinearNs2654
open Arithmetic2 Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

class PolynomialRingsNs10 where
  sz : ℕ → ℕ
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  measurableDef_6 : ℕ → ℕ → ℕ → ℕ
  core_arithmetic_le_lem_3716 : ∀ d n M, measurableDef_6 d n M ≤ mvpolyPolyDef_666 d n M

variable [PolynomialRingsNs10]

abbrev PolynomialRingsStruct64 (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (PolynomialRingsNs10.sz k)) × (Fin s → Fin (k * k * PolynomialRingsNs10.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def wittSubspaceDef_388 (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := PolynomialRingsNs10.measurableDef_6 (Fintype.card ι) n
    (CoreArithmeticNs200.polynomialRingsDef_436 k s)
def polynomialRingsDef_1216 {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (wittSubspaceDef_388 ι n s k + 1))
    (m : ι) : Fin (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (PolynomialRingsNs10.core_arithmetic_le_lem_3716 _ _ _))

section polynomialRingsDef_602
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure IsMatrixExpNormExistsPred10 : Prop where
  le : s ≤ k
  pos : 0 < CoreArithmeticNs200.polynomialRingsDef_56 k s
  count : CoreArithmeticNs200.polynomialRingsDef_302 k s s / PolynomialRingsNs10.sz k < (CoreArithmeticNs200.polynomialRingsDef_56 k s / 2) ^ Fintype.card (ConvexMeasureNs106
      (CoreArithmeticNs200.primeDef_182 ι κ φ n s))
  theta : 3 ≤ CoreArithmeticNs200.polynomialRingsDef_56 k s * PolynomialRingsNs10.sz k
  measurableDef_6 : wittSubspaceDef_388 ι n s k < PolynomialRingsNs10.sz k
  log : (k + 1 : ℝ) * Real.log ((CoreArithmeticNs200.abelianHeightsDef_770 (Fintype.card ι) n k s + 2) *
      (k + 1)) + 2 ≤ CoreArithmeticNs200.polynomialRingsDef_1178 k / k * PolynomialRingsNs10.sz k
  IsCombinatoricsGraphIffPred16 : (k + 2) ^ s * ((1 + (wittSubspaceDef_388 ι n s k + 1) ^ Fintype.card ι) + 4) ≤ PolynomialRingsNs10.sz k

variable {ι κ φ s k}
def absDef_326 (x : PolynomialRingsStruct64 ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) /
    (PolynomialRingsNs10.sz k : ℝ≥0)
def IsSuppLePred2 (x : PolynomialRingsStruct64 ι φ s k) : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℝ≥0
  | .inl l => absDef_326 x l
  | .inr (.inr (.inr (.inl (_, l)))) => absDef_326 x l
  | _ => 1
def polynomialRingsDef_1094 (x : PolynomialRingsStruct64 ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (PolynomialRingsNs10.sz k : ℝ)

variable (κ)
open Classical in
def polynomialRingsDef_216 (i : Fin s) : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) (CoreArithmeticNs200.PointBounds ι s
    (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k))) :=
  .coreArithmeticDef_30 (.atom (.t (.inr (.inr (i,
      fun _ => 0))) (CoreArithmeticNs200.IsAbsLePred146 κ i) (2 * CoreArithmeticNs200.polynomialRingsDef_56 k s)))
    ((Finset.univ : Finset (ι → Fin (wittSubspaceDef_388 ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, polynomialRingsDef_1216 g))) (CoreArithmeticNs200.IsAbsLePred146 κ i) (2 * CoreArithmeticNs200.polynomialRingsDef_56
          k s)))

open Classical in
def polynomialRingsDef_628 (x : PolynomialRingsStruct64 ι φ s k) (i : Fin s) : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℝ≥0 := fun l =>
    if l ∈ CoreArithmeticNs200.IsAbsLePred146 κ i then IsSuppLePred2 x l else 0

open Classical in
def polynomialRingsDef_116 (x : PolynomialRingsStruct64 ι φ s k) (i : Fin s) (Pre : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s)
    (CoreArithmeticNs200.PointBounds ι s
    (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k)))) :
    WittSubspaceNs74 (CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) (CoreArithmeticNs200.PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k)) where
  z := .inr (.inl i)
  T := CoreArithmeticNs200.IsAbsLePred146 κ i
  θ := CoreArithmeticNs200.polynomialRingsDef_56 k s
  ω := polynomialRingsDef_628 κ x i
  γ := CoreArithmeticNs200.polynomialRingsDef_110 k s (i + 1) (polynomialRingsDef_1094 x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := CoreArithmeticNs200.polynomialRingsDef_986 k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ polynomialRingsDef_216 κ n i ⊓ CoreArithmeticNs200.mvpolyPolyAbsDef_40 κ n }

def absDef_392 (x : PolynomialRingsStruct64 ι φ s k) : ℕ → ArtinGaloisJoinNs (CoreArithmeticNs2806 (CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s)
    (CoreArithmeticNs200.PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k)))
  | 0 => CoreArithmeticNs200.mvpolyPolyAbsDef_40 κ n
  | j + 1 => if h : j < s then absDef_392 x j ⊓ (polynomialRingsDef_116 κ n x ⟨j, h⟩ (absDef_392 x j)).K (.inl
      ()) else absDef_392 x j

def polynomialRingsDef_1240 (x : PolynomialRingsStruct64 ι φ s k) (i : Fin s) : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s)
    (CoreArithmeticNs200.PointBounds ι s
    (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k))) :=
  (polynomialRingsDef_116 κ n x i (absDef_392 κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def polynomialRingsDef_602 (x : PolynomialRingsStruct64 ι φ s k) : WittSubspaceNs848 where
  ι := CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s
  V := CoreArithmeticNs200.PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k)
  fin := inferInstance
  dec := CoreArithmeticNs200.val_fld_4158 ι κ φ s
  k := PolynomialRingsNs10.sz k
  n := n
  dep := CoreArithmeticNs200.primeDef_182 ι κ φ n s
  τ := IsSuppLePred2 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => polynomialRingsDef_116 κ n x i (absDef_392 κ n x i)
end polynomialRingsDef_602

end ExplicitBounds.MatrixLinearNs2654
