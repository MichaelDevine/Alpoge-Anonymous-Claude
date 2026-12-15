import Proofs.MatrixLinear.ConstantTupleAbs420Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section IsValIffPred12
def polynomialRingsDef_244 (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)
def mvpoly_poly_tot_deg_eq_lem_16 (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k
def mvpoly_poly_coeff_le_lem_92 (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * mvpoly_poly_tot_deg_eq_lem_16 k) * (polynomialRingsDef_244 k / (k : ℝ) ^ 2) ^ (s - j)
def artinGaloisDef_1422 (k s : ℕ) : ℝ := mvpoly_poly_coeff_le_lem_92 k s 1 * polynomialRingsDef_244 k / (20 * (k : ℝ) ^ 2)
def polynomialRingsDef_974 (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * artinGaloisDef_1422 k s
def sumDef_160 (k s j : ℕ) : ℝ := artinGaloisDef_1422 k s + mvpoly_poly_tot_deg_eq_lem_16 k * ∑ i ∈ Finset.Ioc j s, mvpoly_poly_coeff_le_lem_92 k s i
def polynomialRingsDef_1172 (k s j : ℕ) (N : ℝ) : ℕ := ⌊mvpoly_poly_coeff_le_lem_92 k s j * N⌋₊
def polynomialRingsDef_228 (k s j G : ℕ) : ℝ := G * (mvpoly_poly_coeff_le_lem_92 k s j - 2 * mvpoly_poly_coeff_le_lem_92 k s (j - 1) - 4 * artinGaloisDef_1422 k s) - 4 * artinGaloisDef_1422 k s
def polynomialRingsDef_214 (k s j G : ℕ) : ℝ := max 0 (polynomialRingsDef_228 k s j G)
def polynomialRingsDef_222 (k s j : ℕ) (γ' : ℝ) : ℝ := mvpoly_poly_coeff_le_lem_92 k s j * γ' + polynomialRingsDef_974 k s j + artinGaloisDef_1422 k s
def polynomialRingsDef_390 (k s : ℕ) : ℕ := ⌈(k : ℝ) / artinGaloisDef_1422 k s⌉₊
def matrix_linear_eq_of_cont_lem_18 (d n k s : ℕ) : ℕ := mvpolyPolyDef_666 d n (polynomialRingsDef_390 k s)
def polynomialRingsDef_984 (k s j : ℕ) : ℝ := ((k : ℝ) ^ 2 / (3 * polynomialRingsDef_244 k) + 2) ^ (j + 1) / (mvpoly_poly_coeff_le_lem_92 k s 1 * polynomialRingsDef_244 k)
end IsValIffPred12

def matrixLinearDef_164 (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s

abbrev CombinatoricsGraphNs618 (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
noncomputable instance (priority := high) h_step_hyp_45430 (ι κ φ : Type) (s : ℕ) : DecidableEq (CombinatoricsGraphNs618 ι κ φ s) :=
    Classical.decEq _

abbrev CoreArithmeticNs4006 (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section polynomialRingsDef_1060
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

def absDef_140 : CombinatoricsGraphNs618 ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}

variable (κ)
open Classical in
def IsAbsLePred118 (i : Fin s) : Finset (CombinatoricsGraphNs618 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
def absDef_418 : Finset (CombinatoricsGraphNs618 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
variable {κ}

variable (κ)
def MatrixLinearNs2734 (i : Fin s) : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k))) :=
  .atom (.t (.inr (.inl i)) (IsAbsLePred118 κ i) (artinGaloisDef_1422 k s))
def absDef_304 : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k))) := .atom (.t (.inl ()) (absDef_418 κ) (artinGaloisDef_1422 k s))

variable (ι φ s k)

end polynomialRingsDef_1060

section val_prod_le_lem
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def artinGaloisDef_864 (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ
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

def primeDef_138 (n : ℕ) (v : ConvexMeasureNs106 (fun _ : ι => n)) : ConvexMeasureNs106 (absDef_140 ι κ φ n s) := ⟨(.inl v.1.1, v.1.2), v.2⟩
def IsCoreArithmeticEqPred10 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s) :=
  rename (primeDef_138 (κ := κ) (φ := φ) (s := s) n)
end val_prod_le_lem

end Arithmetic2.ConstantTuple
