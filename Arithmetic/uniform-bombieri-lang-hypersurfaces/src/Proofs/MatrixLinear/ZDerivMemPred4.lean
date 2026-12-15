import Mathlib
import Proofs.AbelianHeights.MatrixLinearNs1640AbelianHeightsPred24

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.Z

open AbelianHeightsNs446.MatrixLinearNs1640

noncomputable section

def IsDerivMemPred4 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def IsDerivNePred2 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice → a + b ∉ L.lattice →
    PeriodPair.weierstrassP L a ≠ PeriodPair.weierstrassP L b →
      PeriodPair.weierstrassP L (a + b) =
        ((PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) /
            (PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b)) ^ 2 / 4 -
          PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b

def IsIdealDerivExistsPred : Prop :=
  ∀ (L : PeriodPair) (x y : ℂ), y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃ →
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x ∧ PeriodPair.derivWeierstrassP L z = y

section h_step_hyp_34454

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

def mvpolyPolyIdealDef_48 : Ideal MatrixLinearNs2040 :=
  Ideal.span (Set.range fun i : Fin 4 => artinGaloisDef_864 i ^ 2 - Polynomial.aeval (convexMeasureDef_152 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i))

def CoreArithmeticNs2696 (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) : Ideal MatrixLinearNs2040 :=
  mvpolyPolyIdealDef_48 Λ ⊔ Ideal.span {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n ∧ b = Λ.abelianHeightsDef_568 κ (mvpolyPolyDef_1246 F)}

def IsIdealEqPred24 (z : Fin 4 → ℂ) : Prop := ∀ i, z i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice

def PolynomialRingsNs988 (p : Ideal MatrixLinearNs2040) : Set (Fin 4 → ℂ) :=
  {z | IsIdealEqPred24 Λ z ∧ ∀ b ∈ p, MvPolynomial.aeval (Λ.IsSuppAbsLePred z) b = 0}

theorem matrix_eq_lem_1552 (v w : Fin 4 → ℂ) : Λ.val_iff_lem_160 (v + w) = Λ.val_iff_lem_160 v + Λ.val_iff_lem_160 w := by
  simp [AbelianHeightsNs22.val_iff_lem_160, add_smul, Finset.sum_add_distrib]

theorem matrix_linear_eq_zero_lem_1484 (c : ℂ) (v : Fin 4 → ℂ) : Λ.val_iff_lem_160 (c • v) = c • Λ.val_iff_lem_160 v := by
  simp [AbelianHeightsNs22.val_iff_lem_160, Finset.smul_sum, smul_smul]

theorem ideal_submodule_eq_zero_lem_2 : Λ.val_iff_lem_160 0 = 0 := by
  simp [AbelianHeightsNs22.val_iff_lem_160]

def Stab (p : Ideal MatrixLinearNs2040) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ b ∈ p, Λ.val_iff_lem_160 v b ∈ p}
  add_mem' := by
    intro v w core_arithmetic_eq_lem_15176 hw b hb
    show Λ.val_iff_lem_160 (v + w) b ∈ p
    rw [matrix_eq_lem_1552, Derivation.add_apply]
    exact p.add_mem (core_arithmetic_eq_lem_15176 b hb) (hw b hb)
  zero_mem' := by
    intro b _
    rw [ideal_submodule_eq_zero_lem_2]
    simp
  smul_mem' := by
    intro c v core_arithmetic_eq_lem_15176 b hb
    show Λ.val_iff_lem_160 (c • v) b ∈ p
    rw [matrix_linear_eq_zero_lem_1484, Derivation.smul_apply]
    exact Submodule.smul_of_tower_mem p c (core_arithmetic_eq_lem_15176 b hb)

end h_step_hyp_34454

def absDef_26 (J : Finset (Fin 4)) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ i, i ∉ J → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c v core_arithmetic_eq_lem_15176 i hi
    simp [core_arithmetic_eq_lem_15176 i hi]

def proj {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (absDef_26 J) V) :
    (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  (absDef_26 J).subtype ∘ₗ Submodule.projectionOnto (absDef_26 J) V h

section h_step_hyp_23038

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

def sig {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (absDef_26 J) V) : ℕ :=
  Module.finrank ℂ (Λ.submoduleMatrixDef_18.map (proj h))

def matrixLinearDef_1222 (J : Finset (Fin 4)) : AddSubgroup (Fin 4 → ℂ) :=
  Λ.MatrixLinearNs596 ⊓ (absDef_26 J).toAddSubgroup

end h_step_hyp_23038

def matrixLinearDef_680 {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (μ : Fin n →₀ ℕ) : B → B :=
  (List.finRange n).foldr (fun j g => (⇑(δ j))^[μ j] ∘ g) id

def matrixLinearDef_488 {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : MvPowerSeries (Fin n) ℂ :=
  fun μ => (∏ j, ((μ j).factorial : ℂ))⁻¹ * α (matrixLinearDef_680 δ μ b)

def idealDef_180 (n : ℕ) : Ideal (MvPowerSeries (Fin n) ℂ) :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := ℂ))

def wt (σ T' : ℕ) {n : ℕ} : Fin n → ℕ := fun j => if (j : ℕ) < σ then 1 else T'

section h_step_hyp_11726

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

def mvpolyPolyIdealDef_64 {n : ℕ} (u : Fin n → Fin 4 → ℂ) (w : Fin 4 → ℂ) : MatrixLinearNs2040 → MvPowerSeries (Fin n) ℂ :=
  matrixLinearDef_488 (fun j => Λ.val_iff_lem_160 (u j)) (MvPolynomial.aeval (Λ.IsSuppAbsLePred w)).toRingHom

def GeneralPosition (p : Ideal MatrixLinearNs2040) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Prop :=
  p1 ∈ absDef_26 J ∧ ∀ i ∈ J, (∀ γ ∈ Γ, 2 * (p1 i + γ i) ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice) ∧
    ∀ c : ℂ, convexMeasureDef_152 i - MvPolynomial.C c ∈ p →
      2 * p1 i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice ∧ Λ.abelianHeightsDef_14 i (p1 i) ≠ c ∧ Λ.abelianHeightsDef_14 i (2 * p1 i) ≠ c

def ConvexMeasureNs1540 (p : Ideal MatrixLinearNs2040) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 z : Fin 4 → ℂ) :
    Prop :=
  z ∈ PolynomialRingsNs988 Λ p ∧ IsIdealEqPred24 Λ (z - p1) ∧
    ∀ γ ∈ Γ, IsIdealEqPred24 Λ (z + γ) ∧ ∀ i ∈ J, Λ.abelianHeightsDef_14 i (p1 i + γ i) ≠ Λ.abelianHeightsDef_14 i (z i - p1 i)

def idealMvpolyPolyDef (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) (p : Ideal MatrixLinearNs2040) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ)
    (γ : Fin 4 → ℂ) : Ideal (MvPowerSeries (Fin m) ℂ) :=
  Ideal.span {f | ∃ (z : Fin 4 → ℂ) (b : MatrixLinearNs2040), ConvexMeasureNs1540 Λ p J Γ p1 z ∧ b ∈ CoreArithmeticNs2696 Λ F n ∧
    f = mvpolyPolyIdealDef_64 Λ u (z + γ) b}

end h_step_hyp_11726

abbrev MvpolyPolyStruct244 : Type := MvPolynomial (Fin 8 ⊕ Fin 8) ℂ

def mvpolyPolyDef_502 (i : Fin 4) : MvpolyPolyStruct244 := MvPolynomial.X (Sum.inl (Fin.castAdd 4 i))
def mvpolyPolyDef_312 (i : Fin 4) : MvpolyPolyStruct244 := MvPolynomial.X (Sum.inl (Fin.natAdd 4 i))
def mvpolyPolyDef_596 (i : Fin 4) : MvpolyPolyStruct244 := MvPolynomial.X (Sum.inr (Fin.castAdd 4 i))
def IsAbsLePred194 (i : Fin 4) : MvpolyPolyStruct244 := MvPolynomial.X (Sum.inr (Fin.natAdd 4 i))

def IsAbsExistsPred380 (J : Finset (Fin 4)) : Set (Fin 8) :=
  {k | ∃ i ∈ J, k = Fin.castAdd 4 i ∨ k = Fin.natAdd 4 i}

def mvpolyPolyDef_1084 (l : ℂ) (i : Fin 4) : MvpolyPolyStruct244 :=
  (mvpolyPolyDef_312 i - IsAbsLePred194 i) ^ 2 - (MvPolynomial.C (polynomial_rings_le_lem_2 l) + mvpolyPolyDef_502 i + mvpolyPolyDef_596 i) * (mvpolyPolyDef_502 i - mvpolyPolyDef_596 i) ^ 2

def spec (a : Fin 8 → ℂ) : MvpolyPolyStruct244 →ₐ[ℂ] MatrixLinearNs2040 :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X fun k => MvPolynomial.C (a k))

section h_step_hyp_5036

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

def mvpolyPolyDerivDef_44 (i : Fin 4) : Derivation ℂ MvpolyPolyStruct244 MvpolyPolyStruct244 :=
  (2 * IsAbsLePred194 i) • MvPolynomial.pderiv (Sum.inr (Fin.castAdd 4 i)) +
    (Polynomial.aeval (mvpolyPolyDef_596 i) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i))) •
      MvPolynomial.pderiv (Sum.inr (Fin.natAdd 4 i))

def sumDef_220 (v : Fin 4 → ℂ) : Derivation ℂ MvpolyPolyStruct244 MvpolyPolyStruct244 := ∑ i, v i • mvpolyPolyDerivDef_44 Λ i

def mvpolyPolyDef_198 (κ : Fin 2 → ℕ) : MvpolyPolyStruct244 → MvpolyPolyStruct244 :=
  (⇑(sumDef_220 Λ Λ.abelianHeightsDef_260))^[κ 0] ∘ (⇑(sumDef_220 Λ Λ.complexAnalyticDef_38))^[κ 1]

def CombinatoricsGraphNs (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ) : MvpolyPolyStruct244 :=
  ∑ m ∈ F.support, MvPolynomial.C (F.coeff m) *
    ∏ i : Fin 4, if i ∈ J then (mvpolyPolyDef_502 i - mvpolyPolyDef_596 i) ^ (2 * D - 2 * m i) * mvpolyPolyDef_1084 l i ^ m i
      else mvpolyPolyDef_596 i ^ m i

def mvpolyPolyDef_238 (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal MatrixLinearNs2040) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Set MatrixLinearNs2040 :=
  {b | ∃ (κ : Fin 2 → ℕ) (z : Fin 4 → ℂ), κ 0 + κ 1 ≤ n ∧ ConvexMeasureNs1540 Λ p J Γ p1 z ∧
    b = spec (Λ.IsSuppAbsLePred (z - p1)) (mvpolyPolyDef_198 Λ κ (CombinatoricsGraphNs l J D F))}

end h_step_hyp_5036

def IsMatrixLinearNeZeroPred36 : Prop :=
  ∀ (I : ℕ → Ideal MatrixLinearNs2040) (q : Ideal MatrixLinearNs2040), q.IsPrime → (∀ r < 9, I r ≤ I (r + 1)) → I 9 ≤ q →
    ∃ r < 9, ∃ p : Ideal MatrixLinearNs2040, p.IsPrime ∧ I (r + 1) ≤ p ∧ p ≤ q ∧
      ∃ e : MatrixLinearNs2040, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I r

def IsDerivLePred2 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (z : Fin 4 → ℂ), IsIdealEqPred24 Λ z →
    ∀ b ∈ mvpolyPolyIdealDef_48 Λ, MvPolynomial.aeval (Λ.IsSuppAbsLePred z) b = 0

def IsMvpolyPolyHasDerivEqPred : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (z v : Fin 4 → ℂ) (t : ℂ) (b : MatrixLinearNs2040), IsIdealEqPred24 Λ (z + t • v) →
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + s • v)) b)
      (MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + t • v)) (Λ.val_iff_lem_160 v b)) t

def IsIdealMemPred18 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (p : Ideal MatrixLinearNs2040) (z v : Fin 4 → ℂ), z ∈ PolynomialRingsNs988 Λ p → v ∈ Stab Λ p →
    IsIdealEqPred24 Λ (z + v) → z + v ∈ PolynomialRingsNs988 Λ p

def IsMvpolyPolyIdealNeZeroPred4 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (p : Ideal MatrixLinearNs2040) (F : MvPolynomial (Fin 4) ℂ), F ≠ 0 → mvpolyPolyDef_1246 F ∈ p →
    (PolynomialRingsNs988 Λ p).Nonempty → Stab Λ p ≠ ⊤

def IsSeparableEqPred4 : Prop :=
  IsDerivMemPred4 → ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (i : Fin 4), (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i).Separable

def IsMvpolyPolyIdealEqZeroPred4 : Prop :=
  IsDerivMemPred4 → ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (p : Ideal MatrixLinearNs2040), p.IsPrime → mvpolyPolyIdealDef_48 Λ ≤ p →
    ∀ (i : Fin 4) (c : ℂ), convexMeasureDef_152 i - MvPolynomial.C c ∈ p → ∀ v ∈ Stab Λ p, v i = 0

def ArtinGaloisNs2428 : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] (n : ℕ) (δ : Fin n → Derivation ℂ B B),
    (∀ i j b, δ i (δ j b) = δ j (δ i b)) → ∀ α : B →+* ℂ,
      ∃ Φ : B →+* MvPowerSeries (Fin n) ℂ, ∀ b, Φ b = matrixLinearDef_488 δ α b

def IsMvpolyPolyIdealLePred8 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal MatrixLinearNs2040)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ), (∀ i, F.degreeOf i < D) →
      ∀ b ∈ mvpolyPolyDef_238 Λ F D n p J Γ p1,
        b ∈ MvPolynomial.supported ℂ (IsAbsExistsPred380 J) ∧ b.totalDegree ≤ 12 * D

def IsMvpolyPolyIdealLtPred6 : Prop :=
  IsDerivNePred2 → ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal MatrixLinearNs2040)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ), (∀ i, F.degreeOf i < D) → (∀ j, u j ∈ absDef_26 J) →
      (∀ γ ∈ Γ, γ ∈ absDef_26 J) → GeneralPosition Λ p J Γ p1 →
        ∀ γ ∈ Γ, Ideal.span (mvpolyPolyIdealDef_64 Λ u (p1 + γ) '' mvpolyPolyDef_238 Λ F D n p J Γ p1) =
          idealMvpolyPolyDef Λ F n p J Γ p1 u γ

def IsIdealPrimeExistsPred30 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (p : Ideal MatrixLinearNs2040), p.IsPrime →
    ∀ (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)), ∃ p1 : Fin 4 → ℂ, GeneralPosition Λ p J Γ p1

def IsMvpolyPolyIdealExistsPred120 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (F : MvPolynomial (Fin 4) ℂ) (T' r : ℕ) (p : Ideal MatrixLinearNs2040)
    (J : Finset (Fin 4)) (h : IsCompl (absDef_26 J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    CoreArithmeticNs2696 Λ F ((r + 1) * T') ≤ p → (∀ j : Fin m, (j : ℕ) < sig Λ h → u j ∈ Λ.submoduleMatrixDef_18.map (proj h)) →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.MatrixLinearNs596, proj h la = γ) →
      ∀ γ ∈ Γ, ∀ f ∈ idealMvpolyPolyDef Λ F (r * T') p J Γ p1 u γ,
        (T' : ℕ∞) ≤ f.weightedOrder (wt (sig Λ h) T')

def IsMvpolyPolyIdealLePred4 : Prop :=
  IsIdealDerivExistsPred → IsDerivMemPred4 → ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (F : MvPolynomial (Fin 4) ℂ) (n c : ℕ) (p : Ideal MatrixLinearNs2040)
    (e : MatrixLinearNs2040) (J : Finset (Fin 4)) (h : IsCompl (absDef_26 J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    p.IsPrime → mvpolyPolyIdealDef_48 Λ ≤ p → CoreArithmeticNs2696 Λ F n ≤ p → e ∉ p → Ideal.span {e} * p ^ c ≤ CoreArithmeticNs2696 Λ F n →
    (PolynomialRingsNs988 Λ p).Nonempty → m = J.card → (∀ j, u j ∈ absDef_26 J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.MatrixLinearNs596, proj h la = γ) → GeneralPosition Λ p J Γ p1 →
      ∀ γ ∈ Γ, ∀ k : ℕ, idealDef_180 m ^ (4 * c) ≤ idealMvpolyPolyDef Λ F n p J Γ p1 u γ ⊔ idealDef_180 m ^ k

def ArtinGaloisNs1022 : Prop :=
  IsDerivMemPred4 → ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (D T' c σ : ℕ) (J : Finset (Fin 4)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) (L : Set MatrixLinearNs2040),
    1 ≤ T' → m = J.card → σ ≤ m → (∀ j, u j ∈ absDef_26 J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, γ ∈ absDef_26 J) → (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ matrixLinearDef_1222 Λ J → γ = γ') →
    p1 ∈ absDef_26 J → (∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice) →
    (∀ b ∈ L, b ∈ MvPolynomial.supported ℂ (IsAbsExistsPred380 J) ∧ b.totalDegree ≤ 12 * D) →
    (∀ γ ∈ Γ, (∀ f ∈ Ideal.span (mvpolyPolyIdealDef_64 Λ u (p1 + γ) '' L),
        (T' : ℕ∞) ≤ f.weightedOrder (wt σ T')) ∧
      ∀ k : ℕ, idealDef_180 m ^ (4 * c) ≤ Ideal.span (mvpolyPolyIdealDef_64 Λ u (p1 + γ) '' L) ⊔ idealDef_180 m ^ k) →
      Γ.card * T' ^ σ ≤ (144 * D) ^ m

def ArtinGaloisNs990 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (D : ℕ) (V : Submodule ℂ (Fin 4 → ℂ)), V ≠ ⊤ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k) →
    (∀ (J : Finset (Fin 4)) (h : IsCompl (absDef_26 J) V) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.MatrixLinearNs596, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ matrixLinearDef_1222 Λ J → γ = γ') →
        Γ.card * ((144 * D) ^ 2 + 1) ^ sig Λ h ≤ (144 * D) ^ J.card) →
      Λ.N ≤ (144 * D) ^ 6


theorem mvpoly_poly_le_lem_316 {l : ℂ} (Λ : AbelianHeightsNs22 l) : IsIdealEqPred24 Λ (fun i => Λ.abelianHeightsDef_634 i / 2) := by
  intro i
  fin_cases i <;>
    simp [AbelianHeightsNs22.abelianHeightsDef_634, AbelianHeightsNs22.core_arithmetic_eq_lem_17920, PeriodPair.ω₁_div_two_notMem_lattice,
      PeriodPair.ω₂_div_two_notMem_lattice]

theorem matrix_linear_le_of_mvpoly_poly_lem_38 {l : ℂ} (Λ : AbelianHeightsNs22 l) (F : MvPolynomial (Fin 4) ℂ) {n n' : ℕ} (hn : n ≤ n') :
    CoreArithmeticNs2696 Λ F n ≤ CoreArithmeticNs2696 Λ F n' := by
  refine sup_le_sup_left (Ideal.span_mono ?_) _
  rintro b ⟨κ, hκ, rfl⟩
  exact ⟨κ, hκ.trans hn, rfl⟩

def IsMatrixLinearEqPred76 : Prop :=
  IsMatrixLinearNeZeroPred36 → IsDerivLePred2 → IsMvpolyPolyIdealNeZeroPred4 → IsMvpolyPolyIdealLePred8 → IsMvpolyPolyIdealLtPred6 → IsIdealPrimeExistsPred30 → IsMvpolyPolyIdealExistsPred120 → IsMvpolyPolyIdealLePred4 → ArtinGaloisNs1022 → ArtinGaloisNs990 → IsDerivMemPred4 → IsDerivNePred2 → IsIdealDerivExistsPred → IsDiffOnDiffMatrixLePred

end

end AbelianHeightsNs446.MatrixLinearNs1640.Z
