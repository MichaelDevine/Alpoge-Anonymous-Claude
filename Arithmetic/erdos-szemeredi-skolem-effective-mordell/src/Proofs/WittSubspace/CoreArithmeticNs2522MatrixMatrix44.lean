import Proofs.CoreArithmetic.CoreArithmeticUnitPart9
import Proofs.MatrixLinear.KMatrixLinearNs1282

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def matrixMatrixDef_44 (M : ℕ) (Ω : Matrix ν ν ℂ) (b : MatrixLinearNs1568 ν M) : ℂ := CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b)

noncomputable def mvpoly_poly_ideal_eq_zero_lem_10 (Ω : Matrix ν ν ℂ) (a : V ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    ex ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ artinGaloisDef_132 a.2)

noncomputable def matrixDef_10 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) : Matrix (MatrixLinearNs1568 ν N) (Option ν) ℂ :=
  of fun b j => ex (sym (IsConvexMeasureExistsPred2 b) a) * mvpoly_poly_ideal_eq_zero_lem_10 Ω (a + IsConvexMeasureExistsPred2 b) j

noncomputable def core_arithmetic_nonempty_lem (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (b : MatrixLinearNs1568 ν N) : ℂ := matrixDef_10 N Ω a b none

noncomputable def tangent_2 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (I : Option ν → MatrixLinearNs1568 ν N) : ℂ :=
  ((matrixDef_10 N Ω a).submatrix I id).det

noncomputable def core_arithmetic_eq_lem_118 (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : V ν := (M : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem l

end

def PolynomialRingsRepresentsNs {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop := ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure WittSubspaceNs800 (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : MatrixLinearNs1568 (Fin g) M → L
  absDef_314 : MatrixLinearNs1282 Ω
  root : ∃ ζ, i ζ = ex (1 / M ^ 2)
  core_arithmetic_prop_of_matrix_lem_110 : PolynomialRingsRepresentsNs i y (matrixMatrixDef_44 M Ω)

def CoreArithmeticNs1016 (g M : ℕ) (C : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : WittSubspaceNs800 g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def IsWittSubspaceNeZeroPred26 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ CoreArithmeticNs1016 g (M g) (C g)

def IsMatrixNeZeroPred2 (g N : ℕ) : Prop := ∀ Ω : Matrix (Fin g) (Fin g) ℂ, MatrixLinearNs1282 Ω → ∀ a, tangent_2 N Ω a ≠ 0

def LogHeightFinrankStruct6 (g N M c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : WittSubspaceNs800 g M L) l w,
  PolynomialRingsRepresentsNs z.i w (tangent_2 N z.Ω (core_arithmetic_eq_lem_118 M l)) → (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def IsWittSubspaceExistsPred24 : Prop := ∀ g, ∃ N ≠ 0, 8 ∣ N ∧ IsMatrixNeZeroPred2 g N ∧ ∀ M ≠ 0, N ∣ M → ∃ c, LogHeightFinrankStruct6 g N M c

def IsComputableExistsPred72 : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ IsMatrixNeZeroPred2 g (N g) ∧ ∀ M ≠ 0, N g ∣ M → LogHeightFinrankStruct6 g (N g) M (c g M)

def IsMvpolyPolyMatrixNeZeroPred10 : Prop := ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (MatrixLinearNs1568 (Fin g) N) ℂ), MatrixLinearNs1282 Ω →
  Q.IsHomogeneous k → (∀ a, eval (core_arithmetic_nonempty_lem N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (core_arithmetic_nonempty_lem N Ω a) (pderiv b Q) * matrixDef_10 N Ω a b j = 0

def IsLogHeightExistsPred : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : WittSubspaceNs800 g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, PolynomialRingsRepresentsNs z.i x (core_arithmetic_nonempty_lem N z.Ω (core_arithmetic_eq_lem_118 M l)) ∧ logHeight x ≤ logHeight z.y

def AbelianHeightsNs196 : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × MatrixLinearNs1568 (Fin g) N) ℂ)), MatrixLinearNs1282 Ω → Even N → M ≠ 0 → N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → V (Fin g), eval (fun v => core_arithmetic_nonempty_lem N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M (l v.1)) v.2) H ≠ 0

def PolynomialRingsNs504 (k : ℕ → ℕ → ℕ) : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : WittSubspaceNs800 g M L),
  Even N → IsMatrixNeZeroPred2 g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → MatrixLinearNs1568 (Fin g) N) (d : ℕ) (ρ : MatrixLinearNs1568 (Fin g) N → (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (core_arithmetic_nonempty_lem N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (core_arithmetic_nonempty_lem N z.Ω a) Q = 0) ∧ ∃ a, eval (core_arithmetic_nonempty_lem N z.Ω a) (pderiv b Q) ≠ 0

def PolynomialRingsNs70 : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, WittSubspaceNs424.PolynomialRingsNs780 e C → IsMvpolyPolyMatrixNeZeroPred10 →
    IsLogHeightExistsPred → AbelianHeightsNs196 → PolynomialRingsNs504 k → ∀ g N c, N ≠ 0 → Even N → IsMatrixNeZeroPred2 g N →
      LogHeightFinrankStruct6 g N (N * (m g N + 1)) c →
        CoreArithmeticNs1016 g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def IsComputableEqPred : Prop := ∀ e C, WittSubspaceNs424.PolynomialRingsNs780 e C →
  (∃ M C', IsWittSubspaceNeZeroPred26 M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ IsWittSubspaceNeZeroPred26 M C')

end CoreArithmeticNs2522
