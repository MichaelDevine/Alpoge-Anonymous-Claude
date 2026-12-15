module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodZmodEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNePart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
public import Proofs.CoreArithmetic.ConvexMeasureNs2076CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
import Proofs.MatrixLinear.MatrixLinearNs370ZmodEqZeroPart2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesComapConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs52


section CoreArithmeticNs2430

def matrixDef_26 (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -a; 0, 1]

theorem det_inj_ne_zero_lem_2 (a : ℤ) : (matrixDef_26 a).det = 1 := by
  simp [matrixDef_26, Matrix.det_fin_two]

theorem convex_measure_ne_of_inj_lem {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) :
    Pairwise fun v v' => matrixDef_26 (ν v) 0 0 * matrixDef_26 (ν v') 0 1 - matrixDef_26 (ν v) 0 1 * matrixDef_26 (ν v') 0 0 ≠ 0 := by
  intro v v' h
  have h' := hν.ne h
  simp [matrixDef_26]
  omega

def IsInjNeZeroPred {k : ℕ} (ν : Fin k → ℤ) (pt : ℤ × ℤ) : Prop :=
  Int.gcd pt.1 pt.2 = 1 ∧ ∀ v, pt.1 - ν v * pt.2 ≠ 0

variable {Γ : Type} [Fintype Γ] {k : ℕ}

def injDef_34 {ν : Fin k → ℤ} (hν : Function.Injective ν) (t : ℝ≥0) (R : ℕ) (z : Fin k → ConvexMeasureNs1988 w Γ)
    (X : towerBound → Γ) : ConvexMeasureNs2026.Data2 w.A.M k :=
  matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
    (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X)) R (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _)

def injDef_54 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) : w.A.M.F :=
  ((k : ℝ≥0) * t)⁻¹ • ((injDef_34 hν t R z X).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254

theorem matrix_linear_prop_of_inj_lem_6 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → ConvexMeasureNs1988 w Γ) : Eqv (injDef_54 hν pt t R z) := by
  intro g X hX
  have h : ∀ v, t • (z v).Y (convex_measure_eq_lem_1760 g X) = g • (t • (z v).Y X) := fun v => by
    rw [← (z v).eqv g X hX]
    exact (smul_comm g t _).symm
  simp only [injDef_54, injDef_34]
  rw [smul_comm g, ConvexMeasureNs2076.core_arithmetic_eq_of_matrix_det_lem_34]
  simp only [h]

theorem matrix_linear_eq_zero_of_inj_lem_8 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) : (injDef_54 hν pt t R z X).integrable_integral_eq_of_tendsto_lem = 0 := by
  simp only [injDef_54]
  rw [FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_2252 w.A), mul_zero]

theorem matrix_linear_prop_of_inj_lem_22 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) : ConvexMeasureConeNs2 X (injDef_54 hν pt t R z X) :=
  (matrix_linear_prop_of_inj_lem_6 hν pt t R z).polynomial_rings_exists_lem hX

def polynomial_rings_mem_of_has_deriv_deriv_lem {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → ConvexMeasureNs1988 w Γ) : ConvexMeasureNs1988 w Γ where
  Y := injDef_54 hν pt t R z
  eqv := matrix_linear_prop_of_inj_lem_6 hν pt t R z
  mean := matrix_linear_eq_zero_of_inj_lem_8 hν pt t R z
  fix := matrix_linear_prop_of_inj_lem_22 hν pt t R z

end CoreArithmeticNs2430

section h_step_hyp_10940

variable {Γ Θ witt_fld : Type} [Fintype Γ] [Fintype Θ] [Fintype witt_fld]

def ideal_exists_lem (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → witt_fld) (y : ConvexMeasureNs1988 w Γ) : ConvexMeasureNs1988 w Γ :=
  card_prop_lem_8 ρ (convex_measure_prop_lem_130 ρ ψ (convex_measure_prop_lem_130 ρ φ y))

end h_step_hyp_10940

section MatrixLinearNs726

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

theorem zmod_eq_lem_1184 :
    CoreArithmeticNs118 fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => IsZmodZmodEqPred20 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // IsZmodZmodEqPred20 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [IsZmodZmodEqPred20]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [IsZmodZmodEqPred20] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem zmod_eq_lem_8 :
    CoreArithmeticNs118 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodEqPred20 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // IsZmodZmodEqPred20 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [IsZmodZmodEqPred20]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [IsZmodZmodEqPred20] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem zmod_eq_lem_368 (θ : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    Eqv fun V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) =>
      y.Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2 := by
  intro g V hV
  have hu : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 := hV.comp zmod_eq_lem_1184
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [convex_measure_eq_lem_3814, smul_comm, convex_measure_eq_lem_5350 g hL, y.eqv g _ hu]
  rfl

theorem matrix_linear_eq_zero_of_zmod_lem_4 (θ : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : MatrixLinearNs1134 V) :
    (y.Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2).integrable_integral_eq_of_tendsto_lem = 0 := by
  have hu : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 := hV.comp zmod_eq_lem_1184
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, y.mean _ hu, convex_measure_eq_zero_lem_636 _ hL, mul_zero, add_zero]

theorem matrix_linear_eq_of_zmod_lem_30 (θ : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : MatrixLinearNs1134 V) :
    ConvexMeasureConeNs2 V (y.Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2) := by
  have hu : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 := hV.comp zmod_eq_lem_1184
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : ConvexMeasureConeNs2 V (y.Y fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : ConvexMeasureConeNs2 V (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2) :=
    (convex_measure_eq_lem_6708 hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [convex_measure_eq_lem_3814, smul_comm, h₁ g hg, h₂ g hg]

def IsZmodZmodPropPred26 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    ConvexMeasureNs1988 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  Y V := y.Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2
  eqv := zmod_eq_lem_368 θ y
  mean := matrix_linear_eq_zero_of_zmod_lem_4 θ y
  fix := matrix_linear_eq_of_zmod_lem_30 θ y

def IsZmodZmodPropPred38 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    ConvexMeasureNs1988 w (∀ α, ZMod (q α)) :=
  push (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' y))

theorem zmod_eq_lem_714 (ρ : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    Eqv fun V : towerBound → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) =>
      y.Y (fun o => IsZmodZmodEqPred20 (V o).2 (V o).1) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2 := by
  intro g V hV
  have hu : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (V o).2 (V o).1 := hV.comp zmod_eq_lem_8
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [convex_measure_eq_lem_3814, smul_comm, convex_measure_eq_lem_5350 g hL, y.eqv g _ hu]
  rfl

theorem matrix_linear_eq_zero_of_zmod_lem_8 (ρ : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (V : towerBound → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : MatrixLinearNs1134 V) :
    (y.Y (fun o => IsZmodZmodEqPred20 (V o).2 (V o).1) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2).integrable_integral_eq_of_tendsto_lem = 0 := by
  have hu : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (V o).2 (V o).1 := hV.comp zmod_eq_lem_8
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, y.mean _ hu, convex_measure_eq_zero_lem_636 _ hL, mul_zero, add_zero]

theorem matrix_linear_eq_of_zmod_lem_76 (ρ : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (V : towerBound → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : MatrixLinearNs1134 V) :
    ConvexMeasureConeNs2 V (y.Y (fun o => IsZmodZmodEqPred20 (V o).2 (V o).1) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2) := by
  have hu : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (V o).2 (V o).1 := hV.comp zmod_eq_lem_8
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : ConvexMeasureConeNs2 V (y.Y fun o => IsZmodZmodEqPred20 (V o).2 (V o).1) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : ConvexMeasureConeNs2 V (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2) :=
    (convex_measure_eq_lem_6708 hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [convex_measure_eq_lem_3814, smul_comm, h₁ g hg, h₂ g hg]

def IsZmodZmodPropPred32 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    ConvexMeasureNs1988 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y V := y.Y (fun o => IsZmodZmodEqPred20 (V o).2 (V o).1) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2
  eqv := zmod_eq_lem_714 ρ y
  mean := matrix_linear_eq_zero_of_zmod_lem_8 ρ y
  fix := matrix_linear_eq_of_zmod_lem_76 ρ y

def core_arithmetic_prop_of_inj_lem (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    ConvexMeasureNs1988 w (∀ α, ZMod (q' α)) :=
  push (IsZmodZmodPropPred32 ρ q' y)

end MatrixLinearNs726

section Relations

variable {Γ : Type} [Fintype Γ]

def MatrixLinearExpansionNs (y y' : ConvexMeasureNs1988 w Γ) (e : ℝ) : Prop := ∀ X : towerBound → Γ, MatrixLinearNs1134 X → dist (y.Y X) (y'.Y X) ≤ e

def WittSubspaceNs42 (y : ConvexMeasureNs1988 w Γ) (R D o : ℝ) : Prop := ∀ X : towerBound → Γ, MatrixLinearNs1134 X → w.ConvexMeasureNs14 (y.Y X) R D o

def WittSubspaceNs982 (y : ConvexMeasureNs1988 w Γ) (R o : ℝ) : Prop :=
  ∀ X : towerBound → Γ, MatrixLinearNs1134 X → ∃ u : w.A.M.F, ConvexMeasureExactNs u R ∧ dist u (y.Y X) ≤ o

def TensorLiouvilleNs16 (y : ConvexMeasureNs1988 w Γ) (S Λ e : ℝ) : Prop :=
  ∀ X X' : towerBound → Γ, MatrixLinearNs1134 X → MatrixLinearNs1134 X' → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → card_abs_prod_le_lem (fun o => X o ≠ X' o) ≤ τ →
    dist (y.Y X) (y.Y X') ≤ e + Λ * artinGaloisDef_72 τ S

end Relations


section Laws

variable {Γ Γ' Φ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ]

theorem convex_measure_eq_lem_4216 (e : Γ' ≃ Γ) : CoreArithmeticNs118 e := by
  intro c
  have h1 : Nat.card {a // e a = c} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨e.symm c, e.apply_symm_apply c⟩, fun x =>
      Subtype.ext ((e.symm_apply_apply x.1).symm.trans (congrArg e.symm x.2))⟩
  rw [h1, one_mul, Fintype.card_congr e]

theorem matrix_linear_eq_lem_9380 : CoreArithmeticNs118 (Prod.snd : Φ × Γ → Γ) := by
  intro c
  have e : {a : Φ × Γ // a.2 = c} ≃ Φ :=
    { toFun := fun a => a.1.1
      invFun := fun x => ⟨(x, c), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem matrix_linear_eq_lem_9628 : CoreArithmeticNs118 (Prod.fst : Γ × Φ → Γ) := by
  intro c
  have e : {a : Γ × Φ // a.1 = c} ≃ Φ :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c, x), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem matrix_linear_eq_lem_12342 (y : ConvexMeasureNs1988 w (Γ × Φ)) (X : towerBound → Γ) (U : towerBound → Φ) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U)) :
    (push y).Y X = absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 X U)) :=
  convex_measure_eq_lem_3938 y X U h

theorem matrix_linear_eq_lem_6050 (y : ConvexMeasureNs1988 w Γ) (X X' : towerBound → Γ) (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X') :
    norm_integral_eq_of_measurable_lem (y.Y X) = norm_integral_eq_of_measurable_lem (y.Y X') := by
  obtain ⟨g, hg⟩ := ConvexMeasureNs1308.deriv_norm_le_lem_12 hX hX'
  rw [← hg, ← y.eqv g X hX]
  have hip : tensorLiouvilleDef_126 (g • y.Y X) (g • y.Y X) = tensorLiouvilleDef_126 (y.Y X) (y.Y X) := convex_measure_eq_lem_3466 g _ _
  have hsq : ∀ x : w.A.M.F, tensorLiouvilleDef_126 x x = norm_integral_eq_of_measurable_lem x ^ 2 := fun x => by
    simp only [tensorLiouvilleDef_126, dist_self]; ring
  rw [hsq, hsq] at hip
  exact ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hip).symm

open Classical in
def coreArithmeticDef_414 (y : ConvexMeasureNs1988 w Γ) : ℝ := if h : ∃ X : towerBound → Γ, MatrixLinearNs1134 X then norm_integral_eq_of_measurable_lem (y.Y h.choose) else 0

theorem matrix_linear_exists_lem_1344 (y : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) : coreArithmeticDef_414 y = norm_integral_eq_of_measurable_lem (y.Y X) := by
  have hex : ∃ X : towerBound → Γ, MatrixLinearNs1134 X := ⟨X, hX⟩
  rw [coreArithmeticDef_414, dif_pos hex]
  exact matrix_linear_eq_lem_6050 y _ _ hex.choose_spec hX

end Laws

end PolynomialRingsNs52

end ArtinDedekindLSeries
