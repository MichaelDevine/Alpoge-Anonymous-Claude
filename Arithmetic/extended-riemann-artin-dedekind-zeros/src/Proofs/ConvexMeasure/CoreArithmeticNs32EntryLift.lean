module

public import Proofs.ConvexMeasure.FilterAbsLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodZmodEq
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.CoreArithmetic.AnalyticZeroFreeArithArtinGaloisEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

section WittSubspaceNs1054

variable {σ : Type}

def lift {q : σ → ℕ} (Z : ∀ α, ZMod (q α)) : σ → ℤ := fun α => ((Z α).val : ℤ)

def IsZmodZmodEqPred2 {q : σ → ℕ} (A : ∀ α, ZMod (q α)) (x : σ → ℤ) : ∀ α, ZMod (q α) :=
  fun α => A α + ((x α : ℤ) : ZMod (q α))

variable {Φ : Type} {r : ℕ}

def polynomial_rings_eq_lem_6924 (v : Node2) (x : Φ × Fin (r + 1) → ℤ) : Φ × Fin (r + 1) → ℤ :=
  fun p => IsAbsLePred v (fun l => x (p.1, l)) p.2

def IsZmodZmodLePred6 {q : Φ × Fin (r + 1) → ℕ} (i : ℕ) (A : ∀ α, ZMod (q α)) :
    ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, ZMod (q (p.1, p.2.1)) :=
  fun p => A (p.1, p.2.1)

def IsZmodLePred20 (i : ℕ) (x : Φ × Fin (r + 1) → ℤ) : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => x (p.1, p.2.1)

end WittSubspaceNs1054

section Entry

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def zmodDef_268 (v : Node2) (ρ₀ : ℝ≥0) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (X : towerBound → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : w.A.M.F :=
  Y.Y (fun o => IsZmodZmodEqPred2 (X o).2 (polynomial_rings_eq_lem_6924 v (lift (X o).1))) ⊞₂
    (core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2) ⊞₂
      ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (X o).2)

theorem zmod_eq_lem_946 (v : Node2) :
    CoreArithmeticNs118 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodEqPred2 a.2 (polynomial_rings_eq_lem_6924 v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // IsZmodZmodEqPred2 a.2 (polynomial_rings_eq_lem_6924 v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((polynomial_rings_eq_lem_6924 v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [IsZmodZmodEqPred2]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [IsZmodZmodEqPred2] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem convex_measure_prop_of_zmod_lem_100 (v : Node2) (ρ₀ : ℝ≥0) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    Eqv (zmodDef_268 (q' := q') v ρ₀ Y) := by
  intro g X hX
  have hu : MatrixLinearNs1134 fun o => IsZmodZmodEqPred2 (X o).2 (polynomial_rings_eq_lem_6924 v (lift (X o).1)) := hX.comp (zmod_eq_lem_946 v)
  have hL : ∀ i, Loc fun o => IsZmodZmodLePred6 i (X o).2 := fun i => hX.1.comp fun x => IsZmodZmodLePred6 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have hB : g • core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2) =
      core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (convex_measure_eq_lem_1760 g X o).2) := by
    rw [abs_eq_lem_178]
    exact convex_measure_eq_lem_5068 fun i _ => convex_measure_eq_lem_5350 g (hL i)
  simp only [zmodDef_268]
  rw [convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, hB, smul_comm, convex_measure_eq_lem_5350 g hL2, Y.eqv g _ hu]
  rfl

theorem convex_measure_eq_zero_of_zmod_lem_2 (v : Node2) (ρ₀ : ℝ≥0) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (X : towerBound → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : MatrixLinearNs1134 X) :
    (zmodDef_268 v ρ₀ Y X).integrable_integral_eq_of_tendsto_lem = 0 := by
  have hu : MatrixLinearNs1134 fun o => IsZmodZmodEqPred2 (X o).2 (polynomial_rings_eq_lem_6924 v (lift (X o).1)) := hX.comp (zmod_eq_lem_946 v)
  have hL : ∀ i, Loc fun o => IsZmodZmodLePred6 i (X o).2 := fun i => hX.1.comp fun x => IsZmodZmodLePred6 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  simp only [zmodDef_268]
  rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, Y.mean _ hu, AnalyticZeroFree.artin_galois_eq_zero_lem_582, (convex_measure_eq_lem_3042 hL2).integrable_integral_eq_of_tendsto_lem,
    Finset.sum_eq_zero fun i _ => (convex_measure_eq_lem_3042 (hL i)).integrable_integral_eq_of_tendsto_lem]
  simp

theorem convex_measure_prop_of_zmod_lem_30 (v : Node2) (ρ₀ : ℝ≥0) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (X : towerBound → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : MatrixLinearNs1134 X) :
    ConvexMeasureConeNs2 X (zmodDef_268 v ρ₀ Y X) := by
  have hu : MatrixLinearNs1134 fun o => IsZmodZmodEqPred2 (X o).2 (polynomial_rings_eq_lem_6924 v (lift (X o).1)) := hX.comp (zmod_eq_lem_946 v)
  have hL : ∀ i, Loc fun o => IsZmodZmodLePred6 i (X o).2 := fun i => hX.1.comp fun x => IsZmodZmodLePred6 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have h₁ : ConvexMeasureConeNs2 X (Y.Y fun o => IsZmodZmodEqPred2 (X o).2 (polynomial_rings_eq_lem_6924 v (lift (X o).1))) :=
    (Y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : ConvexMeasureConeNs2 X (core_arithmetic_prop_lem_1546 (Finset.range r) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2) := by
    intro g hg
    rw [abs_eq_lem_178]
    exact convex_measure_eq_lem_5068 fun i _ => ((convex_measure_eq_lem_6708 (hL i)).mono fun ω ω' h => by simp only [h]) g hg
  have h₃ : ConvexMeasureConeNs2 X (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (X o).2) :=
    (convex_measure_eq_lem_6708 hL2).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  simp only [zmodDef_268]
  rw [convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, smul_comm, h₁ g hg, h₂ g hg, h₃ g hg]

def IsZmodZmodPropPred44 (v : Node2) (ρ₀ : ℝ≥0) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    ConvexMeasureNs1988 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y := zmodDef_268 v ρ₀ Y
  eqv := convex_measure_prop_of_zmod_lem_100 v ρ₀ Y
  mean := convex_measure_eq_zero_of_zmod_lem_2 v ρ₀ Y
  fix := convex_measure_prop_of_zmod_lem_30 v ρ₀ Y

variable (q') in
def wittSubspaceDef_20 (v : Node2) (ρ₀ : ℝ≥0) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) : ConvexMeasureNs1988 w (∀ α, ZMod (q' α)) :=
  PolynomialRingsNs52.push (IsZmodZmodPropPred44 v ρ₀ Y)

end Entry

section h_step_hyp_20316

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def convexMeasureDef_784 (v : Node2) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : towerBound → Γ) : w.A.M.F :=
  (convexMeasureDef_10 (w := w) m v T).Y X ⊞₂ ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => T (X o)

theorem convex_measure_prop_lem_1388 (v : Node2) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    Eqv (convexMeasureDef_784 (w := w) v ρ₀ T) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [convexMeasureDef_784]
  rw [convex_measure_eq_lem_3814, smul_comm, convex_measure_eq_lem_5350 g hL, (convexMeasureDef_10 (w := w) m v T).eqv g X hX]
  rfl

theorem convex_measure_prop_lem_1504 (v : Node2) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    (convexMeasureDef_784 (w := w) v ρ₀ T X).integrable_integral_eq_of_tendsto_lem = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [convexMeasureDef_784]
  rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, (convexMeasureDef_10 (w := w) m v T).mean X hX, (convex_measure_eq_lem_3042 hL).integrable_integral_eq_of_tendsto_lem, mul_zero, add_zero]

theorem convex_measure_prop_lem_1476 (v : Node2) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    ConvexMeasureConeNs2 X (convexMeasureDef_784 (w := w) v ρ₀ T X) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h₁ := (convexMeasureDef_10 (w := w) m v T).fix X hX
  have h₂ : ConvexMeasureConeNs2 X (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => T (X o)) := (convex_measure_eq_lem_6708 hL).mono fun ω ω' h => congrArg T h
  intro g hg
  simp only [convexMeasureDef_784]
  rw [convex_measure_eq_lem_3814, smul_comm, h₁ g hg, h₂ g hg]

variable (m) in
def convexMeasureDef_520 (v : Node2) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) : ConvexMeasureNs1988 w Γ where
  Y := convexMeasureDef_784 v ρ₀ T
  eqv := convex_measure_prop_lem_1388 v ρ₀ T
  mean := convex_measure_prop_lem_1504 v ρ₀ T
  fix := convex_measure_prop_lem_1476 v ρ₀ T

def convexMeasureDef_808 {r : ℕ} (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ) : Γ → Φ × Fin (m + 1) → ℤ :=
  fun γ p => T γ (p.1, Fin.castLE (Nat.succ_le_succ hm) p.2)

end h_step_hyp_20316

section h_step_hyp_12704

variable {Γ Θ : Type} [Fintype Γ]

theorem convex_measure_eq_lem_1038 (c : ℝ≥0) (T : Γ → Θ) : Eqv fun X : towerBound → Γ => c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => T (X o) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [smul_comm, convex_measure_eq_lem_5350 g hL]
  rfl

theorem convex_measure_eq_zero_lem_928 (c : ℝ≥0) (T : Γ → Θ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    (c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => T (X o)).integrable_integral_eq_of_tendsto_lem = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [FilteredRingGrading.integral_le_lem_12, (convex_measure_eq_lem_3042 hL).integrable_integral_eq_of_tendsto_lem, mul_zero]

theorem convex_measure_eq_lem_442 (c : ℝ≥0) (T : Γ → Θ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    ConvexMeasureConeNs2 X (c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => T (X o)) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h : ConvexMeasureConeNs2 X (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => T (X o)) := (convex_measure_eq_lem_6708 hL).mono fun ω ω' h => congrArg T h
  intro g hg
  rw [smul_comm, h g hg]

def convexMeasureDef_880 (c : ℝ≥0) (T : Γ → Θ) : ConvexMeasureNs1988 w Γ where
  Y X := c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => T (X o)
  eqv := convex_measure_eq_lem_1038 c T
  mean := convex_measure_eq_zero_lem_928 c T
  fix := convex_measure_eq_lem_442 c T

end h_step_hyp_12704

end ArtinDedekindLSeries.CoreArithmeticNs32
