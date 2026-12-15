import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640

open scoped Polynomial

noncomputable section

def IsAbelianHeightsPropPred24 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (l : AlgebraicClosure K) :
    Prop :=
  ∃ ConvexMeasureNs1758 : WeierstrassCurve.VariableChange (AlgebraicClosure K),
    ConvexMeasureNs1758 • W.baseChange (AlgebraicClosure K) = CoreArithmeticNs2748 l

def logDef_20 (d : ℕ) (hl : ℝ) (N : ℕ) : ℕ :=
  ⌈36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ)))⌉₊

def FinrankStruct120 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), IsAbelianHeightsPropPred24 W l → ¬ IsAbelianHeightsExistsPred60 W → IsAbelianHeightsExistsPred120 W N →
      N ≤ logDef_20 (Module.finrank ℚ K) (affineHeight l) N ^ 90

def CombinatoricsGraphNs10 (L : PeriodPair) : Prop :=
  0 < (L.ω₂ / L.ω₁).im ∧ |(L.ω₂ / L.ω₁).re| ≤ 1 / 2 ∧ 1 ≤ ‖L.ω₂ / L.ω₁‖

def polyDef_8 (L : PeriodPair) (c : ℂ) : ℂ[X] :=
  (Polynomial.X + Polynomial.C (c / 3)) ^ 3 -
    Polynomial.C (L.g₂ / 4) * (Polynomial.X + Polynomial.C (c / 3)) - Polynomial.C (L.g₃ / 4)

structure AbelianHeightsNs22 (l : ℂ) where
  L1 : PeriodPair
  L2 : PeriodPair
  M : Matrix (Fin 2) (Fin 2) ℤ
  sum_eq_zero_of_det_lem : CombinatoricsGraphNs10 L1
  witt_subspace_eq_zero_of_sum_lem_4 : CombinatoricsGraphNs10 L2
  prop_fld_1538 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂
  hM1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂
  prim : ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1
  logExpDef_12 : polyDef_8 L1 (polynomial_rings_le_lem_2 l) = f l

namespace AbelianHeightsNs22

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

def N : ℕ := Λ.M.det.natAbs

def core_arithmetic_eq_lem_17920 (i : Fin 4) : PeriodPair := if (i : ℕ) < 2 then Λ.L1 else Λ.L2

def linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (i : Fin 4) : ℂ[X] := polyDef_8 (Λ.core_arithmetic_eq_lem_17920 i) (polynomial_rings_le_lem_2 l)

def abelianHeightsDef_14 (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.weierstrassP (Λ.core_arithmetic_eq_lem_17920 i) z - polynomial_rings_le_lem_2 l / 3

def derivDef_4 (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP (Λ.core_arithmetic_eq_lem_17920 i) z / 2

def IsSuppAbsLePred (z : Fin 4 → ℂ) : Fin 8 → ℂ :=
  Fin.addCases (m := 4) (n := 4) (fun i => Λ.abelianHeightsDef_14 i (z i)) (fun i => Λ.derivDef_4 i (z i))

def abelianHeightsDef_634 : Fin 4 → ℂ := ![Λ.L1.ω₁, Λ.L1.ω₂, Λ.L2.ω₁, Λ.L2.ω₂]

def tensorLiouvilleDef_20 : Fin 8 → ℂ := Λ.IsSuppAbsLePred fun i => Λ.abelianHeightsDef_634 i / 2

def MatrixLinearNs596 : AddSubgroup (Fin 4 → ℂ) :=
  AddSubgroup.pi Set.univ fun i => (Λ.core_arithmetic_eq_lem_17920 i).lattice.toAddSubgroup

def CoreArithmeticNs1466 : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of ![![(Λ.M 0 0 : ℂ), (Λ.M 0 1 : ℂ)], ![(Λ.M 1 0 : ℂ), (Λ.M 1 1 : ℂ)], ![1, 0], ![0, 1]]

def submoduleMatrixDef_18 : Submodule ℂ (Fin 4 → ℂ) := LinearMap.range (Matrix.toLin' Λ.CoreArithmeticNs1466)

def abelianHeightsDef_260 : Fin 4 → ℂ := fun k => Λ.CoreArithmeticNs1466 k 0

def complexAnalyticDef_38 : Fin 4 → ℂ := fun k => Λ.CoreArithmeticNs1466 k 1

end AbelianHeightsNs22

abbrev MatrixLinearNs2040 : Type := MvPolynomial (Fin 8) ℂ

def convexMeasureDef_152 (i : Fin 4) : MatrixLinearNs2040 := MvPolynomial.X (Fin.castAdd 4 i)

def artinGaloisDef_864 (i : Fin 4) : MatrixLinearNs2040 := MvPolynomial.X (Fin.natAdd 4 i)

def mvpolyPolyDef_1246 : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MatrixLinearNs2040 := MvPolynomial.rename (Fin.castAdd 4)

namespace AbelianHeightsNs22

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

def mvpolyPolyDerivDef_18 (i : Fin 4) : Derivation ℂ MatrixLinearNs2040 MatrixLinearNs2040 :=
  (2 * artinGaloisDef_864 i) • MvPolynomial.pderiv (Fin.castAdd 4 i) +
    (Polynomial.aeval (convexMeasureDef_152 i) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i))) • MvPolynomial.pderiv (Fin.natAdd 4 i)

def val_iff_lem_160 (v : Fin 4 → ℂ) : Derivation ℂ MatrixLinearNs2040 MatrixLinearNs2040 := ∑ i, v i • Λ.mvpolyPolyDerivDef_18 i

def abelianHeightsDef_568 (κ : Fin 2 → ℕ) : MatrixLinearNs2040 → MatrixLinearNs2040 :=
  (⇑(Λ.val_iff_lem_160 Λ.abelianHeightsDef_260))^[κ 0] ∘ (⇑(Λ.val_iff_lem_160 Λ.complexAnalyticDef_38))^[κ 1]

end AbelianHeightsNs22

def abelianHeightsDef_396 (ℓ : ℕ) : ℕ := ℓ ^ 14

def CoreArithmeticNs1994 (ℓ : ℕ) : ℕ := 2 * 10 ^ 5 * abelianHeightsDef_396 ℓ ^ 2

def abelianHeightsDef_556 {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) : Fin 9 → K1 :=
  ![1, l1, -(1 + l1), -(r 0 + r 1 + r 2), r 0 * r 1 + r 0 * r 2 + r 1 * r 2, -(r 0 * r 1 * r 2),
    r 0, r 1, r 2]

def tensorLiouvilleDef_12 {K1 : Type} [Field K1] [CharZero K1] (l1 : K1) (N : ℕ) : ℝ :=
  3 * affineHeight l1 + 26 * Real.log (6 * (N : ℝ))

def IsMvpolyPolyLogHeightExistsPred6 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (abelianHeightsDef_556 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ tensorLiouvilleDef_12 l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * tensorLiouvilleDef_12 l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
      ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < abelianHeightsDef_396 ℓ) ∧
        ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < CoreArithmeticNs1994 ℓ →
          MvPolynomial.aeval Λ.tensorLiouvilleDef_20 (Λ.abelianHeightsDef_568 κ (mvpolyPolyDef_1246 (MvPolynomial.map (Int.castRingHom ℂ) F))) = 0

def IsDiffOnDiffMatrixLePred : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (D T : ℕ), 9 * ((144 * D) ^ 2 + 1) < T →
    ∀ F : MvPolynomial (Fin 4) ℂ, F ≠ 0 → (∀ i, F.degreeOf i < D) →
      (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.tensorLiouvilleDef_20 (Λ.abelianHeightsDef_568 κ (mvpolyPolyDef_1246 F)) = 0) →
      (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
        Λ.N ≤ (144 * D) ^ 6

def AbelianHeightsStruct78 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), IsAbelianHeightsPropPred24 W l → affineHeight l ≤ affineHeight W.j + 10

def IsLogLePred50 : Prop :=
  ∀ N : ℕ, 1 ≤ N → Real.log (6 * (N : ℝ)) ≤ 180 * (6 * (N : ℝ)) ^ ((1 : ℝ) / 180)

def CoreArithmeticNs24 : Prop := FinrankStruct120 → AbelianHeightsStruct78 → IsLogLePred50 → FinrankStruct126 (10 ^ 1800) 180

theorem abelian_heights_le_lem_378 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 9 * ((144 * abelianHeightsDef_396 ℓ) ^ 2 + 1) < CoreArithmeticNs1994 ℓ := by
  have hD : 1 ≤ abelianHeightsDef_396 ℓ ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hℓ)
  unfold CoreArithmeticNs1994
  rw [mul_pow]
  omega

theorem convex_measure_le_lem_52 (ℓ : ℕ) (hℓ : 144 ≤ ℓ) : (144 * abelianHeightsDef_396 ℓ) ^ 6 ≤ ℓ ^ 90 := by
  unfold abelianHeightsDef_396
  calc (144 * ℓ ^ 14) ^ 6 = 144 ^ 6 * ℓ ^ 84 := by ring
    _ ≤ ℓ ^ 6 * ℓ ^ 84 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hℓ 6)
    _ = ℓ ^ 90 := by ring

theorem matrix_lt_lem_68 {l : ℂ} (Λ : AbelianHeightsNs22 l) : Λ.abelianHeightsDef_634 ∈ Λ.submoduleMatrixDef_18 := by
  refine ⟨![Λ.L2.ω₁, Λ.L2.ω₂], ?_⟩
  ext k
  fin_cases k <;>
    simp [AbelianHeightsNs22.abelianHeightsDef_634, AbelianHeightsNs22.CoreArithmeticNs1466, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Λ.prop_fld_1538, Λ.hM1]

theorem abelian_heights_lt_lem_66 {l : ℂ} (Λ : AbelianHeightsNs22 l) : Λ.abelianHeightsDef_634 ∈ Λ.MatrixLinearNs596 := by
  intro k _
  fin_cases k <;> simp [AbelianHeightsNs22.abelianHeightsDef_634, AbelianHeightsNs22.core_arithmetic_eq_lem_17920, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice]

end

end AbelianHeightsNs446.MatrixLinearNs1640
