import Mathlib
import Proofs.AbelianHeights.AbcStatementNaturalRadicalPart2

noncomputable section
namespace Arithmetic2.D
open NumberField Polynomial

abbrev ArtinGaloisNs1316 (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

structure PolynomialRingsNs232 (a N : ℕ) (G : (ArtinGaloisNs1316 F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

def tensor_liouville_le_lem_2 (G H : (ArtinGaloisNs1316 F)[X]) : ArtinGaloisNs1316 F := Algebra.norm (ArtinGaloisNs1316 F) (AdjoinRoot.mk G H)

def val_iff_lem_160 (i : Fin 2) (G : (ArtinGaloisNs1316 F)[X]) : (ArtinGaloisNs1316 F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def mvpolyPolyDerivDef_68 (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F) : (ArtinGaloisNs1316 F)[X] :=
  C (MvPolynomial.C α) * val_iff_lem_160 0 G + C (MvPolynomial.C β) * val_iff_lem_160 1 G + C lam * derivative G

structure Data2 (a N : ℕ) (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : PolynomialRingsNs232 a N G
  val_fld_4140 : lam.IsHomogeneous (a - 1)
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : ArtinGaloisNs1316 F, h ∣ tensor_liouville_le_lem_2 G (derivative G) → h ∣ tensor_liouville_le_lem_2 G (mvpolyPolyDerivDef_68 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def Smooth2 (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

def SuperellipticCondition (N m : ℕ) : Prop := 2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

end Defs

section Heights
variable {F : Type} [Field F] [NumberField F]
def hP_2 {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)
def suppCoeffSumDef (G : (ArtinGaloisNs1316 F)[X]) : ℝ := ∑ i ∈ G.support, hP_2 (G.coeff i)
def hU_2 (f : F[X]) : ℝ := ∑ i ∈ f.support, AbcStatement.ht (f.coeff i)
end Heights

def CoreArithmeticNs3096 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        AbcStatement.ht t ≤ A * (1 + suppCoeffSumDef G + AbcStatement.ht α + AbcStatement.ht β + hP_2 lam + Real.log |(discr F : ℝ)|)

def IsPolynomialRingsExistsPred120 : Prop := ∀ a N d : ℕ, ∃ A : ℝ, CoreArithmeticNs3096 a N d A

def IsPolynomialRingsEqPred228 (PolynomialRingsNs498 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ a N d, CoreArithmeticNs3096 a N d (PolynomialRingsNs498 a N d)

def IsComputableExistsPred124 : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ IsPolynomialRingsEqPred228 A

def IsExpSumExistsPred (N m d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      AbcStatement.ht t ≤ A * (1 + hU_2 f + Real.log |(discr F : ℝ)|)

def IsPolynomialRingsExistsPred464 : Prop := ∀ N m d : ℕ, SuperellipticCondition N m → ∃ A : ℝ, IsExpSumExistsPred N m d A

def IsPolynomialRingsEqPred206 (PolynomialRingsNs498 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ N m d, SuperellipticCondition N m → IsExpSumExistsPred N m d (PolynomialRingsNs498 N m d)

def IsComputableExistsPred30 : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ IsPolynomialRingsEqPred206 A

def MvpolyPolyDiscrStruct2 (N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, Smooth2 N G → ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 →
      ∀ i j, P i ≠ 0 → AbcStatement.ht (P j / P i) ≤ A * (1 + hP_2 G + Real.log |(discr F : ℝ)|)

def IsPolynomialRingsExistsPred282 : Prop := ∀ N d : ℕ, 4 ≤ N → ∃ A : ℝ, MvpolyPolyDiscrStruct2 N d A

def IsPolynomialRingsLePred60 (PolynomialRingsNs498 : ℕ → ℕ → ℕ) : Prop := ∀ N d, 4 ≤ N → MvpolyPolyDiscrStruct2 N d (PolynomialRingsNs498 N d)

def IsComputableExistsPred128 : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ IsPolynomialRingsLePred60 A

end Arithmetic2.D
