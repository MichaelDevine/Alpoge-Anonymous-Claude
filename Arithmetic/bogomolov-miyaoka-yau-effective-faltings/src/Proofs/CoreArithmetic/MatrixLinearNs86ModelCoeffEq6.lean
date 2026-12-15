import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticPred44

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Module
open scoped NNReal Classical

section CoreArithmeticNs2430
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def coeff_eq_lem_6 (n : ℤ) (z : F) (P : Place k F) (i : ℤ) (q : F) : k := P.mvpoly_poly_tot_deg_exists_lem z i (q / X.D z ^ n)

def sum_eq_lem_6 (n : ℤ) (a : Derivation ℤ F F) (q : F) : F := a q + n * X.D (a X.x) * q

def mvpoly_poly_val_exists_lem (f : F) : Derivation ℤ F F := f • X.D.restrictScalars ℤ

def CoreArithmeticNs524 (a : Derivation ℤ F F) (D : Finset (Place k F)) (z : Place k F → F) (N : ℕ) : Prop :=
  (∀ P ∈ D, P.nat_deg_exists_lem (z P) = 1 ∧ P.suppSumProdDef (1 - N) (a (z P))) ∧ ∀ P ∉ D, P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18)

def MatrixLinearDefsNs (n : ℤ) (P : Place k F) (z : F) (e : ℕ → F) : Prop :=
  ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧ ∀ i, coeff_eq_lem_6 X n z P (matrix_linear_eq_lem_8260 i) (e j) = if i = j then 1 else 0

def IsCoreArithmeticPropPred56 (n : ℤ) (a : Derivation ℤ F F) (D : Finset (Place k F)) (z : Place k F → F) (N : ℕ)
    (e : Place k F → ℕ → F) (q : Fin r → F) (τ : k) : Prop :=
  IsMatrixLinearPropPred88 (fun P => coeff_eq_lem_6 X n (z P) P) (sum_eq_lem_6 X n a) n (fun P => P.mvpoly_poly_tot_deg_exists_lem (z P) 1 (a (z P))) D N e q τ

def ConvexMeasureNs74 (n : ℤ) (a : Derivation ℤ F F) (D : Finset (Place k F)) (z : Place k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, MatrixLinearDefsNs X n P (z P) (e P)) ∧ IsCoreArithmeticPropPred56 X n a D z N e q τ

end CoreArithmeticNs2430

section ArtinGaloisNs3152
variable {L ι : Type} [Field L] (S : MatrixLinearNs2202 L) {r : ℕ}

def IsCoreArithmeticEqPred2178 (n : ℤ) (f q : ∀ i, S.K i) : ∀ i, S.K i := fun i => sum_eq_lem_6 (S.X i) n (mvpoly_poly_val_exists_lem (S.X i) (f i)) (q i)

def IsCoreArithmeticEqPred1172 (n : ℤ) (z : ∀ β : S.CoreArithmeticNs3758, S.K β.1) (β : S.CoreArithmeticNs3758) (i : ℤ) (q : ∀ i, S.K i) : L :=
  coeff_eq_lem_6 (S.X β.1) n (z β) β.2 i (q β.1)

def IsCoreArithmeticLePred472 (f : ∀ i, S.K i) (z : ∀ β : S.CoreArithmeticNs3758, S.K β.1) (β : S.CoreArithmeticNs3758) : L := β.2.mvpoly_poly_tot_deg_exists_lem (z β) 1 (f β.1 * (S.X β.1).D (z β))

def IsCoreArithmeticExistsPred298 (π : ι → S.CoreArithmeticNs3758) (D : Finset ι) : Prop :=
  Set.InjOn π D ∧ (∀ x ∈ D, π x ∉ S.convexMeasureDef_14) ∧ ∀ i, ∃ x ∈ D, (π x).1 = i

def IsCoreArithmeticMemPred6 (f : ∀ i, S.K i) (π : ι → S.CoreArithmeticNs3758) (D : Finset ι) (z : ∀ β : S.CoreArithmeticNs3758, S.K β.1) (N : ℕ) : Prop :=
  ∀ β : S.CoreArithmeticNs3758, β.2.nat_deg_exists_lem (z β) = 1 ∧
    β.2.suppSumProdDef (if β ∈ D.image π then 1 - N else if β ∈ S.convexMeasureDef_14 then 1 else 0) (f β.1 * (S.X β.1).D (z β))

def IsCoreArithmeticMemPred38 (n : ℤ) (β : S.CoreArithmeticNs3758) (z : ∀ β : S.CoreArithmeticNs3758, S.K β.1) (e : ℕ → ∀ i, S.K i) : Prop :=
  ∀ j : ℕ, e j ∈ S.CoreArithmeticStepNs2 n (Pi.single β.1 (Finsupp.single β.2 ((j : ℤ) + 1))) ∧
    ∀ i, IsCoreArithmeticEqPred1172 S n z β (matrix_linear_eq_lem_8260 i) (e j) = if i = j then 1 else 0

def IsCoreArithmeticPropPred50 (n : ℤ) (f : ∀ i, S.K i) (π : ι → S.CoreArithmeticNs3758) (D : Finset ι) (z : ∀ β : S.CoreArithmeticNs3758, S.K β.1) (N : ℕ)
    (e : ι → ℕ → ∀ i, S.K i) (q : Fin r → ∀ i, S.K i) (τ : L) : Prop :=
  IsMatrixLinearPropPred88 (fun x => IsCoreArithmeticEqPred1172 S n z (π x)) (IsCoreArithmeticEqPred2178 S n f) n (fun x => IsCoreArithmeticLePred472 S f z (π x)) D N e q τ

end ArtinGaloisNs3152

section Model
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S)

def cen (x : Place Ω F) : F := M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))

def coreArithmeticDef_2488 (β : S.CoreArithmeticNs3758) : S.K β.1 := M.red β.1 (M.par β)

def coreArithmeticDef_2802 (a : Derivation ℤ F F) (i : S.ι) : S.K i := M.red i (a (M.z i))

def IsCoreArithmeticEqPred2454 (β : S.CoreArithmeticNs3758) (c : Ω) : Prop := M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c

def IsIntegrableSubmoduleLogEqPred (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c, b (d c) ≤ b c

variable (L) in
def Flat (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c : L, b (d (algebraMap L Ω c)) < 1

structure Integral (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F) (D : Finset (Place Ω F))
    (N : ℕ) : Prop where
  log : IsIntegrableSubmoduleLogEqPred b d
  lift : ConvexMeasureNs256 d a
  marks : IsCoreArithmeticExistsPred298 S M.sp D
  combinatoricsGraphDef_72 : CoreArithmeticNs524 a D (cen M) N
  size : ∀ i, M.v i (a (M.z i)) ≤ 1

def MatrixLinearExpansionNs (b : Valuation Ω ℝ≥0) (c : Ω) (l : L) : Prop := b (c - algebraMap L Ω l) < 1

def IsCoreArithmeticLtPred66 {t : Ω} (b : ArtinGaloisDefsNs6 L t) (τ : Ω) (ρ : ℚ) : Prop := (matrixLinearDef_900 (b.1 t) = -1 → b.1 (-t * τ - ρ) < 1) ∧
  ∀ c : L, matrixLinearDef_900 (b.1 (t - algebraMap L Ω c)) = 1 → b.1 ((t - algebraMap L Ω c) * τ - ρ) < 1

end Model

def CoreArithmeticNs3454 (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F), p k F X

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
