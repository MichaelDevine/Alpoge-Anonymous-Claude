module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.CoreArithmetic.AnalyticZeroFreeArithArtinGaloisEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable (w : AnalyticZeroFree.CombinatoricsGraphNs232)

structure ConvexMeasureNs1988 (Γ : Type) [Fintype Γ] where
  Y : (towerBound → Γ) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, MatrixLinearNs1134 X → (Y X).integrable_integral_eq_of_tendsto_lem = 0
  fix : ∀ X, MatrixLinearNs1134 X → ConvexMeasureConeNs2 X (Y X)

namespace ConvexMeasureNs1988

variable {w}

section Aux

theorem convex_measure_eq_lem_1104 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (α : σ) : CoreArithmeticNs118 (fun a : (∀ β, Γ β) => a α) := by
  intro c
  have e1 : {a : ∀ β, Γ β // a α = c} ≃ {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} :=
    (Equiv.piSplitAt α Γ).subtypeEquiv fun a => Iff.rfl
  have e2 : {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} ≃
      {x : Γ α // x = c} × (∀ β : {β // β ≠ α}, Γ β) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Γ α => x = c)
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piSplitAt α Γ), Fintype.card_prod, mul_comm]

theorem convex_measure_eq_lem_6298 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : towerBound → Γ × Δ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    MatrixLinearNs1134 fun o => (Z o).1 :=
  MatrixLinearNs1134.computable_eq_lem_10 (E := fun o => (Z o).1) (E' := fun o => (Z o).2) IsConvexMeasureExistsPred82

theorem convex_measure_eq_lem_7358 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : towerBound → Γ × Δ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    MatrixLinearNs1134 fun o => (Z o).2 :=
  MatrixLinearNs1134.snd (E := fun o => (Z o).1) (E' := fun o => (Z o).2) IsConvexMeasureExistsPred82

theorem convex_measure_prop_lem_1756 {Δ : Type} {Z : towerBound → Δ} {x y : w.A.M.F} (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z y) :
    ConvexMeasureConeNs2 Z (x ⊞₂ y) := by
  intro g hg
  rw [convex_measure_eq_lem_3814, hx g hg, hy g hg]

theorem convex_measure_mem_lem_122 {Δ : Type} {Z : towerBound → Δ} {x : w.A.M.F} (hx : ConvexMeasureConeNs2 Z x) (c : ℝ≥0) : ConvexMeasureConeNs2 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem convex_measure_prop_lem_524 {Δ τ : Type} {Z : towerBound → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, ConvexMeasureConeNs2 Z (u i)) : ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := by
  intro g hg
  rw [abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun i hi => hu i hi g hg

end Aux

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

def IsConvexMeasureEqPred134 (F : ∀ α, ConvexMeasureNs1988 w (Γ α)) (X : towerBound → ∀ α, Γ α) : w.A.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o α

theorem convex_measure_eq_zero_lem_204 (F : ∀ α, ConvexMeasureNs1988 w (Γ α)) : Eqv (IsConvexMeasureEqPred134 F) := by
  intro g X hX
  simp only [IsConvexMeasureEqPred134]
  rw [abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun α _ => (F α).eqv g _ (hX.comp (convex_measure_eq_lem_1104 α))

theorem convex_measure_eq_zero_lem_110 (F : ∀ α, ConvexMeasureNs1988 w (Γ α)) (X : towerBound → ∀ α, Γ α) (hX : MatrixLinearNs1134 X) : (IsConvexMeasureEqPred134 F X).integrable_integral_eq_of_tendsto_lem = 0 := by
  simp only [IsConvexMeasureEqPred134]
  rw [AnalyticZeroFree.artin_galois_eq_zero_lem_582]
  exact Finset.sum_eq_zero fun α _ => (F α).mean _ (hX.comp (convex_measure_eq_lem_1104 α))

theorem convex_measure_eq_lem_1602 (F : ∀ α, ConvexMeasureNs1988 w (Γ α)) (X : towerBound → ∀ α, Γ α) (hX : MatrixLinearNs1134 X) : ConvexMeasureConeNs2 X (IsConvexMeasureEqPred134 F X) := by
  simp only [IsConvexMeasureEqPred134]
  exact convex_measure_prop_lem_524 _ fun α _ =>
    ((F α).fix _ (hX.comp (convex_measure_eq_lem_1104 α))).mono fun ω ω' h => congrFun h α

def coreArithmeticDef_34 (F : ∀ α, ConvexMeasureNs1988 w (Γ α)) : ConvexMeasureNs1988 w (∀ α, Γ α) where
  Y := IsConvexMeasureEqPred134 F
  eqv := convex_measure_eq_zero_lem_204 F
  mean := convex_measure_eq_zero_lem_110 F
  fix := convex_measure_eq_lem_1602 F

end Pi

section Box

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def convexMeasureDef_108 (ξ : ConvexMeasureNs1988 w Γ) (y : ConvexMeasureNs1988 w Δ) (Z : towerBound → Γ × Δ) : w.A.M.F :=
  ξ.Y (fun o => (Z o).1) ⊞₂ y.Y (fun o => (Z o).2)

theorem convex_measure_eq_zero_lem_966 (ξ : ConvexMeasureNs1988 w Γ) (y : ConvexMeasureNs1988 w Δ) : Eqv (convexMeasureDef_108 ξ y) := by
  intro g Z IsConvexMeasureExistsPred82
  simp only [convexMeasureDef_108]
  rw [convex_measure_eq_lem_3814, ξ.eqv g _ (convex_measure_eq_lem_6298 IsConvexMeasureExistsPred82), y.eqv g _ (convex_measure_eq_lem_7358 IsConvexMeasureExistsPred82)]
  rfl

theorem convex_measure_eq_zero_lem_146 (ξ : ConvexMeasureNs1988 w Γ) (y : ConvexMeasureNs1988 w Δ) (Z : towerBound → Γ × Δ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    (convexMeasureDef_108 ξ y Z).integrable_integral_eq_of_tendsto_lem = 0 := by
  simp only [convexMeasureDef_108]
  rw [FilteredRingGrading.convex_measure_eq_lem_1062, ξ.mean _ (convex_measure_eq_lem_6298 IsConvexMeasureExistsPred82), y.mean _ (convex_measure_eq_lem_7358 IsConvexMeasureExistsPred82), add_zero]

theorem convex_measure_eq_lem_3878 (ξ : ConvexMeasureNs1988 w Γ) (y : ConvexMeasureNs1988 w Δ) (Z : towerBound → Γ × Δ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) : ConvexMeasureConeNs2 Z (convexMeasureDef_108 ξ y Z) := by
  simp only [convexMeasureDef_108]
  exact convex_measure_prop_lem_1756 ((ξ.fix _ (convex_measure_eq_lem_6298 IsConvexMeasureExistsPred82)).mono fun ω ω' h => congrArg Prod.fst h)
    ((y.fix _ (convex_measure_eq_lem_7358 IsConvexMeasureExistsPred82)).mono fun ω ω' h => congrArg Prod.snd h)

def box (ξ : ConvexMeasureNs1988 w Γ) (y : ConvexMeasureNs1988 w Δ) : ConvexMeasureNs1988 w (Γ × Δ) where
  Y := convexMeasureDef_108 ξ y
  eqv := convex_measure_eq_zero_lem_966 ξ y
  mean := convex_measure_eq_zero_lem_146 ξ y
  fix := convex_measure_eq_lem_3878 ξ y

end Box

section h_step_hyp_32026

variable {Γ : Type} [Fintype Γ]

theorem convex_measure_eq_zero_lem_136 (c : ℝ≥0) (ξ : ConvexMeasureNs1988 w Γ) : Eqv fun X => c • ξ.Y X := by
  intro g X hX
  rw [smul_comm, ξ.eqv g X hX]

theorem convex_measure_eq_zero_lem_804 (c : ℝ≥0) (ξ : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) : (c • ξ.Y X).integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [FilteredRingGrading.integral_le_lem_12, ξ.mean X hX, mul_zero]

theorem convex_measure_eq_lem_5854 (c : ℝ≥0) (ξ : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) : ConvexMeasureConeNs2 X (c • ξ.Y X) := by
  exact convex_measure_mem_lem_122 (ξ.fix X hX) c

def smul (c : ℝ≥0) (ξ : ConvexMeasureNs1988 w Γ) : ConvexMeasureNs1988 w Γ where
  Y X := c • ξ.Y X
  eqv := convex_measure_eq_zero_lem_136 c ξ
  mean := convex_measure_eq_zero_lem_804 c ξ
  fix := convex_measure_eq_lem_5854 c ξ

theorem convex_measure_eq_zero_lem_274 (c : ℝ≥0) : Eqv fun X : towerBound → Γ => c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X := by
  intro g X hX
  rw [smul_comm, convex_measure_eq_lem_5350 g hX.1]

theorem convex_measure_eq_zero_lem_238 (c : ℝ≥0) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) : (c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X).integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [FilteredRingGrading.integral_le_lem_12, (convex_measure_eq_lem_3042 hX.1).integrable_integral_eq_of_tendsto_lem, mul_zero]

theorem convex_measure_eq_lem_5764 (c : ℝ≥0) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) : ConvexMeasureConeNs2 X (c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := by
  exact convex_measure_mem_lem_122 (convex_measure_eq_lem_6708 hX.1) c

def coreArithmeticDef_2316 (c : ℝ≥0) : ConvexMeasureNs1988 w Γ where
  Y X := c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X
  eqv := convex_measure_eq_zero_lem_274 c
  mean := convex_measure_eq_zero_lem_238 c
  fix := convex_measure_eq_lem_5764 c

end h_step_hyp_32026

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem convex_measure_eq_lem_6332 (ξ : ConvexMeasureNs1988 w Γ) (f : Γ' → Γ) (hf : ∀ X : towerBound → Γ', MatrixLinearNs1134 X → MatrixLinearNs1134 fun o => f (X o)) :
    Eqv fun X : towerBound → Γ' => ξ.Y fun o => f (X o) := by
  intro g X hX
  exact ξ.eqv g _ (hf X hX)

theorem convex_measure_eq_zero_lem_42 (ξ : ConvexMeasureNs1988 w Γ) (f : Γ' → Γ) (hf : ∀ X : towerBound → Γ', MatrixLinearNs1134 X → MatrixLinearNs1134 fun o => f (X o))
    (X : towerBound → Γ') (hX : MatrixLinearNs1134 X) : (ξ.Y fun o => f (X o)).integrable_integral_eq_of_tendsto_lem = 0 :=
  ξ.mean _ (hf X hX)

theorem convex_measure_eq_lem_3616 (ξ : ConvexMeasureNs1988 w Γ) (f : Γ' → Γ) (hf : ∀ X : towerBound → Γ', MatrixLinearNs1134 X → MatrixLinearNs1134 fun o => f (X o))
    (X : towerBound → Γ') (hX : MatrixLinearNs1134 X) : ConvexMeasureConeNs2 X (ξ.Y fun o => f (X o)) := by
  exact (ξ.fix _ (hf X hX)).mono fun ω ω' h => congrArg f h

def tensorLiouvilleDef_10 (ξ : ConvexMeasureNs1988 w Γ) (f : Γ' → Γ) (hf : ∀ X : towerBound → Γ', MatrixLinearNs1134 X → MatrixLinearNs1134 fun o => f (X o)) :
    ConvexMeasureNs1988 w Γ' where
  Y X := ξ.Y fun o => f (X o)
  eqv := convex_measure_eq_lem_6332 ξ f hf
  mean := convex_measure_eq_zero_lem_42 ξ f hf
  fix := convex_measure_eq_lem_3616 ξ f hf

end Comap

section h_step_hyp_15866

variable {Γ : Type} [Fintype Γ]

theorem convex_measure_eq_zero_lem_82 (ξ y : ConvexMeasureNs1988 w Γ) : Eqv fun X => ξ.Y X ⊞₂ y.Y X := by
  intro g X hX
  rw [convex_measure_eq_lem_3814, ξ.eqv g X hX, y.eqv g X hX]

theorem convex_measure_eq_zero_lem_396 (ξ y : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) : (ξ.Y X ⊞₂ y.Y X).integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [FilteredRingGrading.convex_measure_eq_lem_1062, ξ.mean X hX, y.mean X hX, add_zero]

theorem convex_measure_eq_lem_6326 (ξ y : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) : ConvexMeasureConeNs2 X (ξ.Y X ⊞₂ y.Y X) := by
  exact convex_measure_prop_lem_1756 (ξ.fix X hX) (y.fix X hX)

def convexMeasureDef_800 (ξ y : ConvexMeasureNs1988 w Γ) : ConvexMeasureNs1988 w Γ where
  Y X := ξ.Y X ⊞₂ y.Y X
  eqv := convex_measure_eq_zero_lem_82 ξ y
  mean := convex_measure_eq_zero_lem_396 ξ y
  fix := convex_measure_eq_lem_6326 ξ y

end h_step_hyp_15866

end ConvexMeasureNs1988

def _root_.AnalyticZeroFree.CombinatoricsGraphNs232.ArtinGaloisNs814.toConvexMeasureNs1988 {ω : ConvexMeasureNs10} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (J : w.ArtinGaloisNs814 ω q n a R B e τ ε) : ConvexMeasureNs1988 w (ZMod q) where
  Y := J.Y
  eqv := J.eqv
  mean := J.mean
  fix := J.fix

end ArtinDedekindLSeries
