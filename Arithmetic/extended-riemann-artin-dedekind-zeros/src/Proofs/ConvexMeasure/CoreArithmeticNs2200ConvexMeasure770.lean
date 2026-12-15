module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

open Classical

def o₁ (sc : CoreArithmeticNs3364) : ℝ := ConvexMeasureNs1482.tendstoDef sc 5

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def convexMeasureDef_770 (h η : ℝ) (P : σ → AbelianHeightsNs136) : σ → ℕ → ℝ → ℝ≥0 := fun α => (P α).convex_measure_eq_lem_2594 h η

def convexMeasureDef_176 (θ : ℝ≥0) (P : σ → AbelianHeightsNs136) : σ → AbelianHeightsNs136 := fun α j k => P α j k - θ

def convexMeasureDef_368 (θ : ℝ≥0) (P : σ → AbelianHeightsNs136) : σ → AbelianHeightsNs136 := fun α j k => min (P α j k) θ

def convexMeasureDef_692 (c : ℝ≥0) (P : σ → AbelianHeightsNs136) : σ → AbelianHeightsNs136 := fun α j k => c * P α j k

def MatrixLinearNs134 (P : σ → AbelianHeightsNs136) (α : σ) : Prop := ∀ j k, P α j k = 0

def convexMeasureDef_510 (P : σ → AbelianHeightsNs136) (q q₂ : σ → ℕ) : σ → ℕ := fun α => if MatrixLinearNs134 P α then q₂ α else q α

def zmodDef_210 (P : σ → AbelianHeightsNs136) {q q₂ : σ → ℕ} (V : Box (convexMeasureDef_510 P q q₂) × Box q) : Box q := fun α =>
  if MatrixLinearNs134 P α then V.2 α else ((V.1 α).val : ZMod (q α))

namespace CoreArithmeticNs3612

theorem matrix_linear_prop_lem_1360 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (e : A ≃ B) {f : B → C}
    (hf : CoreArithmeticNs118 f) : CoreArithmeticNs118 fun a => f (e a) := by
  intro c
  rw [Nat.card_congr (e.subtypeEquiv (p := fun a => f (e a) = c) (q := fun b => f b = c) fun _ => Iff.rfl),
    Fintype.card_congr e]
  exact hf c

theorem convex_measure_eq_of_bij_lem_12 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} {h : B → C}
    (hh : Function.Bijective h) (hf : CoreArithmeticNs118 f) : CoreArithmeticNs118 fun a => h (f a) := by
  intro c
  obtain ⟨b, rfl⟩ := hh.2 c
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun a => hh.1.eq_iff), ← Fintype.card_of_bijective hh]
  exact hf b

def IsZmodEqPred20 (P : σ → AbelianHeightsNs136) (q q₂ : σ → ℕ) (α : σ) : ZMod (convexMeasureDef_510 P q q₂ α) × ZMod (q α) → ZMod (q α) :=
  fun matrixLinearDef_184 => if MatrixLinearNs134 P α then matrixLinearDef_184.2 else ((matrixLinearDef_184.1.val : ℕ) : ZMod (q α))

theorem convex_measure_prop_lem_1584 (P : σ → AbelianHeightsNs136) (q q₂ : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (convexMeasureDef_510 P q q₂ α)] (α : σ) : CoreArithmeticNs118 (IsZmodEqPred20 P q q₂ α) := by
  by_cases h : MatrixLinearNs134 P α
  · have e : IsZmodEqPred20 P q q₂ α = Prod.snd := by
      funext matrixLinearDef_184
      simp only [IsZmodEqPred20, if_pos h]
    rw [e]
    exact PolynomialRingsNs52.matrix_linear_eq_lem_9380
  · have hq : convexMeasureDef_510 P q q₂ α = q α := if_neg h
    have e : IsZmodEqPred20 P q q₂ α = fun matrixLinearDef_184 => ((matrixLinearDef_184.1.val : ℕ) : ZMod (q α)) := by
      funext matrixLinearDef_184
      simp only [IsZmodEqPred20, if_neg h]
    have hb : Function.Bijective fun a : ZMod (convexMeasureDef_510 P q q₂ α) => ((a.val : ℕ) : ZMod (q α)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab => ?_, by simp only [ZMod.card, hq]⟩
      apply ZMod.val_injective
      have := congrArg ZMod.val hab
      simp only at this
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt a).trans_eq hq),
        Nat.mod_eq_of_lt ((ZMod.val_lt b).trans_eq hq)] at this
    rw [e]
    exact convex_measure_eq_of_bij_lem_12 (f := Prod.fst) hb PolynomialRingsNs52.matrix_linear_eq_lem_9628

end CoreArithmeticNs3612

theorem convex_measure_prop_lem_1026 (P : σ → AbelianHeightsNs136) {q q₂ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (convexMeasureDef_510 P q q₂ α)] : CoreArithmeticNs118 (zmodDef_210 (q := q) (q₂ := q₂) P) :=
  CoreArithmeticNs3612.matrix_linear_prop_lem_1360
    (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (convexMeasureDef_510 P q q₂ α)) fun α => ZMod (q α)).symm
    (convex_measure_eq_lem_1394 (f := fun α => CoreArithmeticNs3612.IsZmodEqPred20 P q q₂ α) fun α => CoreArithmeticNs3612.convex_measure_prop_lem_1584 P q q₂ α)

def convexMeasureDef_526 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (P : σ → AbelianHeightsNs136) {q : σ → ℕ} (q₂ : σ → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (convexMeasureDef_510 P q q₂ α)] (y : ConvexMeasureNs1988 w (Box q)) :
    ConvexMeasureNs1988 w (Box (convexMeasureDef_510 P q q₂)) :=
  push (tensorLiouvilleDef_10 (zmodDef_210 P) (convex_measure_prop_lem_1026 P) y)

def convexMeasureDef_778 {σ' σ'' : Type} (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ}
    (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b)))) : Box q :=
  fun α =>
    match d.symm α with
    | Sum.inl a => ((V.1 a).val : ZMod (q α))
    | Sum.inr b => ((V.2 b).val : ZMod (q α))

theorem convex_measure_prop_lem_436 {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] : CoreArithmeticNs118 (convexMeasureDef_778 d (q := q)) := by
  have hi : Function.Injective (convexMeasureDef_778 d (q := q)) := by
    intro V V' h
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · have := congrFun h (d (Sum.inl a))
      simp only [convexMeasureDef_778, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
    · have := congrFun h (d (Sum.inr b))
      simp only [convexMeasureDef_778, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
  have hs : Function.Surjective (convexMeasureDef_778 d (q := q)) := by
    intro Z
    refine ⟨(fun a => Z (d (Sum.inl a)), fun b => Z (d (Sum.inr b))), funext fun α => ?_⟩
    obtain ⟨s, rfl⟩ := d.surjective α
    cases s with
    | inl a => simp only [convexMeasureDef_778, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
    | inr b => simp only [convexMeasureDef_778, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
  exact PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.ofBijective _ ⟨hi, hs⟩)

def IsZmodZmodPropPred18 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : ConvexMeasureNs1988 w (Box q)) :
    ConvexMeasureNs1988 w (Box fun a : σ' => q (d (Sum.inl a))) :=
  push (tensorLiouvilleDef_10 (convexMeasureDef_778 d) (convex_measure_prop_lem_436 d) y)

def matrixLinearDef_244 (N : ℕ) {q : σ → ℕ} (X : Box fun p : Fin N × σ => q p.2) : Fin N → Box q :=
  fun i α => X (i, α)

theorem inj_eq_lem_28 (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] : CoreArithmeticNs118 (matrixLinearDef_244 N (q := q)) := by
  have hi : Function.Injective (matrixLinearDef_244 N (q := q)) := fun X X' h => funext fun p => congrFun (congrFun h p.1) p.2
  have hs : Function.Surjective (matrixLinearDef_244 N (q := q)) := fun Y => ⟨fun p => Y p.1 p.2, rfl⟩
  exact PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.ofBijective _ ⟨hi, hs⟩)

def convexMeasureDef_450 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : ConvexMeasureNs1988 w (Box q)) :
    ConvexMeasureNs1988 w (Box fun p : Fin N × σ => q p.2) :=
  tensorLiouvilleDef_10 (matrixLinearDef_244 N) (inj_eq_lem_28 N) (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => y)

end ArtinDedekindLSeries.CoreArithmeticNs2200
