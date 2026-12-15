import Proofs.MatrixLinear.ConstantTupleAbs420
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
import Proofs.ConvexMeasure.ConvexMeasureNs1770Abs456
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646

section

noncomputable section
namespace ExplicitBounds.CoreArithmeticNs200
open scoped NNReal BigOperators
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section IsValIffPred12
def polynomialRingsDef_1178 (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)

def polynomialRingsDef_1106 (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k

def polynomialRingsDef_958 (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * polynomialRingsDef_1106 k) *
    (polynomialRingsDef_1178 k / (k : ℝ) ^ 2) ^ (s - j)

def polynomialRingsDef_56 (k s : ℕ) : ℝ := polynomialRingsDef_958 k s 1 * polynomialRingsDef_1178 k / (20 * (k : ℝ) ^ 2)

def polynomialRingsDef_1194 (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * polynomialRingsDef_56 k s

def sumDef_214 (k s j : ℕ) : ℝ := polynomialRingsDef_56 k s + polynomialRingsDef_1106 k * ∑ i ∈ Finset.Ioc j s, polynomialRingsDef_958 k s i

def polynomialRingsDef_46 (k s j : ℕ) (N : ℝ) : ℕ := ⌊polynomialRingsDef_958 k s j * N⌋₊

def polynomialRingsDef_622 (k s j G : ℕ) : ℝ := G *
    (polynomialRingsDef_958 k s j - 2 * polynomialRingsDef_958 k s (j - 1) - 4 * polynomialRingsDef_56 k s) - 4 * polynomialRingsDef_56 k s

def polynomialRingsDef_986 (k s j G : ℕ) : ℝ := max 0 (polynomialRingsDef_622 k s j G)

def polynomialRingsDef_110 (k s j : ℕ) (γ' : ℝ) : ℝ := polynomialRingsDef_958 k s j * γ' + polynomialRingsDef_1194 k s j + polynomialRingsDef_56 k s

def polynomialRingsDef_436 (k s : ℕ) : ℕ := ⌈(k : ℝ) / polynomialRingsDef_56 k s⌉₊

def abelianHeightsDef_770 (d n k s : ℕ) : ℕ := Arithmetic2.ConstantTuple.mvpolyPolyDef_666 d n (polynomialRingsDef_436 k s)

def polynomialRingsDef_302 (k s j : ℕ) : ℝ :=
    ((k : ℝ) ^ 2 / (3 * polynomialRingsDef_1178 k) + 2) ^ (j + 1) / (polynomialRingsDef_958 k s 1 * polynomialRingsDef_1178 k)

end IsValIffPred12
def wittSubspaceDef_388 (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := abelianHeightsDef_770 (Fintype.card ι) n k s

abbrev PolynomialRingsNs2322 (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit

noncomputable instance (priority := high) val_fld_4158 (ι κ φ : Type) (s : ℕ) :
    DecidableEq (PolynomialRingsNs2322 ι κ φ s) := Classical.decEq _

abbrev PointBounds (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section polynomialRingsDef_1060
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
def primeDef_182 : PolynomialRingsNs2322 ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}
variable (κ)
open Classical in
def IsAbsLePred146 (i : Fin s) : Finset (PolynomialRingsNs2322 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True

open Classical in
def absDef_566 : Finset (PolynomialRingsNs2322 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False

open Classical in
def polynomialRingsDef_216 (i : Fin s) : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 (PolynomialRingsNs2322 ι κ φ s) (PointBounds ι s (wittSubspaceDef_388 ι n s k))) :=
  .coreArithmeticDef_30 (.atom (.t (.inr (.inr (i, fun _ => 0))) (IsAbsLePred146 κ i) (2 * polynomialRingsDef_56 k s)))
    ((Finset.univ : Finset (ι → Fin (wittSubspaceDef_388 ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (IsAbsLePred146 κ i) (2 * polynomialRingsDef_56 k s)))

def mvpolyPolyAbsDef_40 : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 (PolynomialRingsNs2322 ι κ φ s) (PointBounds ι s (wittSubspaceDef_388 ι n s k))) :=
    .atom (.t (.inl ()) (absDef_566 κ) (polynomialRingsDef_56 k s))

end polynomialRingsDef_1060
section val_prod_le_lem
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def matrixDef_224 (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    PointBounds ι s (wittSubspaceDef_388 ι n s k) → PolynomialRingsNs2322 ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def primeDef_228 (n : ℕ) (v : ConvexMeasureNs106 (fun _ : ι => n)) : ConvexMeasureNs106 (primeDef_182 ι κ φ n s) :=
    ⟨(.inl v.1.1, v.1.2), v.2⟩

def primeDef_264 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
    (primeDef_182 ι κ φ n s) :=
  rename (primeDef_228 (κ := κ) (φ := φ) (s := s) n)

end val_prod_le_lem
end ExplicitBounds.CoreArithmeticNs200
