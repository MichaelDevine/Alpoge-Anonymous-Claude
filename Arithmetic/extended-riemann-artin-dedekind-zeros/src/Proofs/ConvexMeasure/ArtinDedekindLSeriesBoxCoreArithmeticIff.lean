module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBoxCompactAbsLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodZmodEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs194ConvexMeasure146

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def IsCoreArithmeticIffPred66 {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (Q k)) (d : Δ) : ∀ k, ZMod (Q k) :=
  fun k => X k + ((t d k : ℤ) : ZMod (Q k))

def IsZmodZmodPropPred22 {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) : ∀ k, ZMod (Q k) :=
  fun k => if k.1 ∈ ch then B k else B k + ((X k).val : ZMod (Q k))

namespace ConvexMeasureBoxNs2

open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

section MatrixLinearNs726

theorem zmod_eq_lem_1056 {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) (z : ℤ) :
    (((x + (z : ZMod m)).val : ℕ) : ZMod n) = ((x.val : ℕ) : ZMod n) + (z : ZMod n) := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem zmod_eq_lem_884 {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) :
    (((x.val : ℕ) : ZMod n)).val = x.val := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem zmod_eq_of_bij_lem_6 {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (d : Δ) : Function.Bijective fun X : (∀ k, ZMod (Q k)) => IsCoreArithmeticIffPred66 t X d := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun X k => X k - ((t d k : ℤ) : ZMod (Q k)), fun X => ?_, fun X => ?_⟩ <;>
  · funext k
    simp [IsCoreArithmeticIffPred66]

theorem zmod_eq_of_bij_lem {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (P k)) : Function.Bijective fun B : (∀ k, ZMod (Q k)) => IsZmodZmodPropPred22 ch B X := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun B k => if k.1 ∈ ch then B k else B k - ((X k).val : ZMod (Q k)), fun B => ?_, fun B => ?_⟩ <;>
  · funext k
    by_cases hk : k.1 ∈ ch <;> simp [IsZmodZmodPropPred22, hk]

end MatrixLinearNs726

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' CoreArithmeticNs3504 : σ → ℕ)

def zmodZmodDef_178 (p : (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) × ZmodStruct32 N ch q CoreArithmeticNs3504) :
    ∀ k : σ × Fin N, ZMod (q k.1) :=
  IsZmodMemPred N ch q q' CoreArithmeticNs3504 (p.2, IsInjZmodZmodEqPred N ch q q' p.1)

def IsZmodZmodPropPred2 {Δ : Type} (t : Δ → σ × Fin N → ℤ)
    (p : (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) × ZmodStruct32 N ch q CoreArithmeticNs3504) (d : Δ) :
    (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) × ZmodStruct32 N ch q CoreArithmeticNs3504 :=
  (IsCoreArithmeticIffPred66 t p.1 d, p.2)

theorem convex_measure_eq_of_zmod_lem_74 {Δ : Type} (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0)
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (p : (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) × ZmodStruct32 N ch q CoreArithmeticNs3504) (d : Δ) :
    zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 (IsZmodZmodPropPred2 N ch q q' CoreArithmeticNs3504 t p d) = IsCoreArithmeticIffPred66 t (zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 p) d := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [zmodZmodDef_178, IsZmodZmodPropPred2, IsZmodMemPred, IsInjZmodZmodEqPred, IsCoreArithmeticIffPred66, hk, ht d k hk]
  · simp only [zmodZmodDef_178, IsZmodZmodPropPred2, IsZmodMemPred, IsInjZmodZmodEqPred, IsCoreArithmeticIffPred66, dif_neg hk]
    exact zmod_eq_lem_1056 (by simp [IsCompactAbsLePred, hk]) _ _

theorem convex_measure_eq_of_zmod_lem_102 [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ × Fin N → ℕ}
    (a : ∀ k, ZMod (Q k)) (p : (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) × ZmodStruct32 N ch q CoreArithmeticNs3504) :
    IsZmodZmodPropPred22 ch a (zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 p) = IsZmodZmodPropPred22 ch a p.1 := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [IsZmodZmodPropPred22, hk]
  · simp only [IsZmodZmodPropPred22, hk, if_false, zmodZmodDef_178, IsZmodMemPred, dif_neg hk, IsInjZmodZmodEqPred]
    rw [zmod_eq_lem_884 (by simp [IsCompactAbsLePred, hk]) (p.1 k)]

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (CoreArithmeticNs3504 α)]

theorem convex_measure_eq_of_zmod_lem_92 (X : towerBound → (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) × ZmodStruct32 N ch q CoreArithmeticNs3504)
    (hX : MatrixLinearNs1134 X) : MatrixLinearNs1134 fun o => zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 (X o) := by
  have hX' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (X o).1) (fun o => (X o).2)) := hX
  obtain ⟨h1, h2, h3⟩ := convex_measure_iff_lem_102.mp hX'
  have hi : Indep (fun o => (X o).2) (fun o => IsInjZmodZmodEqPred N ch q q' (X o).1) :=
    h3.symm.mono (core_arithmetic_eq_lem_17244 _) (fun a b hab => congrArg (IsInjZmodZmodEqPred N ch q q') hab)
  have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (X o).2) (fun o => IsInjZmodZmodEqPred N ch q q' (X o).1)) :=
    convex_measure_iff_lem_102.mpr ⟨h2, convex_measure_eq_of_zmod_lem_314 N ch q q' _ h1, hi⟩
  exact convex_measure_eq_lem_4982 N ch q q' CoreArithmeticNs3504 _ hp

def IsZmodZmodPropPred {w : CombinatoricsGraphNs232} (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    ConvexMeasureNs1988 w ((∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) × ZmodStruct32 N ch q CoreArithmeticNs3504) :=
  PolynomialRingsNs52.add (y.tensorLiouvilleDef_10 (zmodZmodDef_178 N ch q q' CoreArithmeticNs3504) (convex_measure_eq_of_zmod_lem_92 N ch q q' CoreArithmeticNs3504))
    (PolynomialRingsNs52.convex_measure_prop_lem_130 ρ Prod.snd PolynomialRingsNs52.mvpoly_poly_eq_lem_20)

theorem convex_measure_eq_of_zmod_lem_164 {w : CombinatoricsGraphNs232} (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (Z : towerBound → ∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    (PolynomialRingsNs52.push (IsZmodZmodPropPred N ch q q' CoreArithmeticNs3504 y ρ)).Y Z = (IsZmodZmodPropPred46 N ch q q' CoreArithmeticNs3504 y ρ).Y Z := by
  obtain ⟨U, hU, h_card_le_hyp_42⟩ := sum_eq_zero_of_submodule_card_lem (ZmodStruct32 N ch q CoreArithmeticNs3504) (show Loc Z ∧ _ from IsConvexMeasureExistsPred82).1
  have hex : ∃ U : towerBound → ZmodStruct32 N ch q CoreArithmeticNs3504, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z U) :=
    ⟨U, convex_measure_iff_lem_102.mpr ⟨IsConvexMeasureExistsPred82, hU, h_card_le_hyp_42.symm⟩⟩
  have hs : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 hex.choose Z) := by
    obtain ⟨h1, h2, h3⟩ := convex_measure_iff_lem_102.mp hex.choose_spec
    exact convex_measure_iff_lem_102.mpr ⟨h2, h1, h3.symm⟩
  rw [convex_measure_eq_of_zmod_lem_324 N ch q q' CoreArithmeticNs3504 y ρ hex.choose Z hs]
  show PolynomialRingsNs52.IsConvexMeasureExistsPred14 (IsZmodZmodPropPred N ch q q' CoreArithmeticNs3504 y ρ) Z = _
  unfold PolynomialRingsNs52.IsConvexMeasureExistsPred14
  rw [dif_pos hex]
  show absDef_484 Z (y.Y (fun o => zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 (Z o, hex.choose o)) ⊞₂
    ((0 : w.A.M.F) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => hex.choose o)) = _
  rw [convex_measure_eq_lem_2438]
  rfl

theorem convex_measure_prop_of_zmod_lem_318 {w : CombinatoricsGraphNs232} (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.push (IsZmodZmodPropPred N ch q q' CoreArithmeticNs3504 y ρ)) (IsZmodZmodPropPred46 N ch q q' CoreArithmeticNs3504 y ρ) 0 := by
  intro Z IsConvexMeasureExistsPred82
  rw [convex_measure_eq_of_zmod_lem_164 N ch q q' CoreArithmeticNs3504 y ρ Z IsConvexMeasureExistsPred82, dist_self]

end Box

end ConvexMeasureBoxNs2

theorem convex_measure_prop_of_zmod_lem_224 {w : CombinatoricsGraphNs232} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' CoreArithmeticNs3504 : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (CoreArithmeticNs3504 α)]
    (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Δ : Type} [Fintype Δ] (η : ConvexMeasureNs1988 w Δ)
    (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0) (δ : ℝ)
    (h : Le (IsCoreArithmeticIffPred66 t) y η δ) : Le (IsCoreArithmeticIffPred66 t) (IsZmodZmodPropPred46 N ch q q' CoreArithmeticNs3504 y ρ) η δ := by
  have hb : ∀ d : Δ, Function.Bijective fun a => ConvexMeasureBoxNs2.IsZmodZmodPropPred2 N ch q q' CoreArithmeticNs3504 t a d :=
    fun d => (ConvexMeasureBoxNs2.zmod_eq_of_bij_lem_6 t d).prodMap Function.bijective_id
  have hF : Le (ConvexMeasureBoxNs2.IsZmodZmodPropPred2 N ch q q' CoreArithmeticNs3504 t)
      (y.tensorLiouvilleDef_10 (ConvexMeasureBoxNs2.zmodZmodDef_178 N ch q q' CoreArithmeticNs3504) (ConvexMeasureBoxNs2.convex_measure_eq_of_zmod_lem_92 N ch q q' CoreArithmeticNs3504)) η δ := by
    refine ⟨hb, fun A X h_log_hyp_334 => ?_⟩
    obtain ⟨hA, hX, hi⟩ := convex_measure_iff_lem_102.mp h_log_hyp_334
    have hgA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => ConvexMeasureBoxNs2.zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 (A o)) X) :=
      convex_measure_iff_lem_102.mpr ⟨ConvexMeasureBoxNs2.convex_measure_eq_of_zmod_lem_92 N ch q q' CoreArithmeticNs3504 A hA, hX,
        hi.mono (fun a b hab => congrArg (ConvexMeasureBoxNs2.zmodZmodDef_178 N ch q q' CoreArithmeticNs3504) hab)
          (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X)⟩
    have h_eq_hyp_9734 : (fun o => ConvexMeasureBoxNs2.zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 (ConvexMeasureBoxNs2.IsZmodZmodPropPred2 N ch q q' CoreArithmeticNs3504 t (A o) (X o))) =
        fun o => IsCoreArithmeticIffPred66 t (ConvexMeasureBoxNs2.zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 (A o)) (X o) :=
      funext fun o => ConvexMeasureBoxNs2.convex_measure_eq_of_zmod_lem_74 N ch q q' CoreArithmeticNs3504 t ht (A o) (X o)
    have hy := h.2 _ X hgA
    show dist (y.Y (fun o => ConvexMeasureBoxNs2.zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 (A o)) ⊞₂ η.Y X)
      (y.Y (fun o => ConvexMeasureBoxNs2.zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 (ConvexMeasureBoxNs2.IsZmodZmodPropPred2 N ch q q' CoreArithmeticNs3504 t (A o) (X o))) ⊞₂
        η.Y X) ≤ δ
    rw [h_eq_hyp_9734]
    exact hy
  have hP : Le (ConvexMeasureBoxNs2.IsZmodZmodPropPred2 N ch q q' CoreArithmeticNs3504 t)
      (PolynomialRingsNs52.convex_measure_prop_lem_130 ρ Prod.snd (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w ((∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) ×
        ZmodStruct32 N ch q CoreArithmeticNs3504))) (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ) 0 :=
    PolynomialRingsNs52.ConvexMeasureNs194.convex_measure_prop_of_bij_lem_2 hb ρ Prod.snd (fun _ _ => rfl)
  have hn : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.add η PolynomialRingsNs52.mvpoly_poly_eq_lem_20) η 0 := by
    intro X _
    show dist (η.Y X ⊞₂ (0 : w.A.M.F)) (η.Y X) ≤ 0
    rw [convex_measure_eq_lem_2852, dist_self]
  have hH := PolynomialRingsNs52.convex_measure_prop_lem_1752 (PolynomialRingsNs52.core_arithmetic_le_lem_86 hF hP) hn
  have h_step_hyp_31246 := PolynomialRingsNs52.convex_measure_prop_of_bij_lem_10 (h_step_hyp_41042 := IsCoreArithmeticIffPred66 t) (fun d => ConvexMeasureBoxNs2.zmod_eq_of_bij_lem_6 t d)
    (fun _ _ => rfl) hH
  exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_prop_lem_472 h_step_hyp_31246 (ConvexMeasureBoxNs2.convex_measure_prop_of_zmod_lem_318 N ch q q' CoreArithmeticNs3504 y ρ)) (by norm_num)

theorem convex_measure_prop_of_zmod_lem_268 {w : CombinatoricsGraphNs232} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' CoreArithmeticNs3504 : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (CoreArithmeticNs3504 α)]
    (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Q : σ × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (ξ : ConvexMeasureNs1988 w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le (IsZmodZmodPropPred22 ch) ξ y δ) :
    Le (IsZmodZmodPropPred22 ch) ξ (IsZmodZmodPropPred46 N ch q q' CoreArithmeticNs3504 y ρ) δ := by
  have hb : ∀ p : (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) × ZmodStruct32 N ch q CoreArithmeticNs3504,
      Function.Bijective fun a : (∀ k, ZMod (Q k)) => IsZmodZmodPropPred22 ch a p.1 :=
    fun p => ConvexMeasureBoxNs2.zmod_eq_of_bij_lem ch p.1
  have hF : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) × ZmodStruct32 N ch q CoreArithmeticNs3504) => IsZmodZmodPropPred22 ch a p.1) ξ
      (y.tensorLiouvilleDef_10 (ConvexMeasureBoxNs2.zmodZmodDef_178 N ch q q' CoreArithmeticNs3504) (ConvexMeasureBoxNs2.convex_measure_eq_of_zmod_lem_92 N ch q q' CoreArithmeticNs3504)) δ := by
    refine ⟨hb, fun A X h_log_hyp_334 => ?_⟩
    obtain ⟨hA, hX, hi⟩ := convex_measure_iff_lem_102.mp h_log_hyp_334
    have h_le_hyp_11190 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A fun o => ConvexMeasureBoxNs2.zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 (X o)) :=
      convex_measure_iff_lem_102.mpr ⟨hA, ConvexMeasureBoxNs2.convex_measure_eq_of_zmod_lem_92 N ch q q' CoreArithmeticNs3504 X hX,
        hi.mono (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 A)
          (fun a b hab => congrArg (ConvexMeasureBoxNs2.zmodZmodDef_178 N ch q q' CoreArithmeticNs3504) hab)⟩
    have h_eq_hyp_9734 : (fun o => IsZmodZmodPropPred22 ch (A o) (X o).1) =
        fun o => IsZmodZmodPropPred22 ch (A o) (ConvexMeasureBoxNs2.zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 (X o)) :=
      funext fun o => (ConvexMeasureBoxNs2.convex_measure_eq_of_zmod_lem_102 N ch q q' CoreArithmeticNs3504 (A o) (X o)).symm
    have hy := h.2 A _ h_le_hyp_11190
    show dist (ξ.Y A ⊞₂ y.Y (fun o => ConvexMeasureBoxNs2.zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 (X o)))
      (ξ.Y (fun o => IsZmodZmodPropPred22 ch (A o) (X o).1) ⊞₂ y.Y (fun o => ConvexMeasureBoxNs2.zmodZmodDef_178 N ch q q' CoreArithmeticNs3504 (X o))) ≤ δ
    rw [h_eq_hyp_9734]
    exact hy
  have hP : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) × ZmodStruct32 N ch q CoreArithmeticNs3504) => IsZmodZmodPropPred22 ch a p.1)
      (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (∀ k, ZMod (Q k)))
      (PolynomialRingsNs52.convex_measure_prop_lem_130 ρ Prod.snd (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w ((∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) ×
        ZmodStruct32 N ch q CoreArithmeticNs3504))) 0 :=
    ⟨hb, fun _ _ _ => le_of_eq (dist_self _)⟩
  have hn : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.add ξ PolynomialRingsNs52.mvpoly_poly_eq_lem_20) ξ 0 := by
    intro X _
    show dist (ξ.Y X ⊞₂ (0 : w.A.M.F)) (ξ.Y X) ≤ 0
    rw [convex_measure_eq_lem_2852, dist_self]
  have hH := PolynomialRingsNs52.convex_measure_prop_lem_472 (PolynomialRingsNs52.core_arithmetic_le_lem_86 hF hP) hn
  have h_step_hyp_31246 := PolynomialRingsNs52.convex_measure_prop_lem_1648 (h_step_hyp_41042 := IsZmodZmodPropPred22 ch) (fun _ _ => rfl) hH
  exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_prop_lem_1752 h_step_hyp_31246 (ConvexMeasureBoxNs2.convex_measure_prop_of_zmod_lem_318 N ch q q' CoreArithmeticNs3504 y ρ)) (by norm_num)

end ArtinDedekindLSeries
