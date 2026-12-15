module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.CoreArithmetic.CoreArithmeticNs746CoreArithmeticEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1952ConvexMeasureEqPart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3578

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs130

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def coreArithmeticDef_1704 (σ₀ : Type) (N r : ℕ) : (σ₀ × Fin N) × Fin (r + 1) ≃ (σ₀ × Fin (r + 1)) × Fin N where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun y := ((y.1.1, y.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def zmodDef_162 {σ σ' : Type} (d : σ' ≃ σ) (q : ℕ) : (Box fun _ : σ' => q) ≃ (Box fun _ : σ => q) :=
  Equiv.piCongrLeft' (fun _ : σ' => ZMod q) d

theorem core_arithmetic_eq_lem_17076 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' ≃ Γ) (X : towerBound → Γ') :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X := by
  have hk : Setoid.ker (fun o => f (X o)) = Setoid.ker X :=
    Setoid.ext fun a b => by
      show f (X a) = f (X b) ↔ X a = X b
      exact f.injective.eq_iff
  unfold IsMvpolyPolyIdealEqZeroPred12
  rw [hk]

theorem core_arithmetic_prop_lem_678 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} (f : Γ' ≃ Γ) (g : Δ' ≃ Δ)
    (hc : ∀ a d, f (act' a d) = act (f a) (g d)) {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) :
    Le act' (tensorLiouvilleDef_10 f (PolynomialRingsNs52.convex_measure_eq_lem_4216 f) ξ) (tensorLiouvilleDef_10 g (PolynomialRingsNs52.convex_measure_eq_lem_4216 g) y) δ := by
  refine ⟨fun d => ?_, fun A X h_log_hyp_334 => ?_⟩
  · have hb := h.1 (g d)
    have heq : (fun a => act' a d) = f.symm ∘ (fun b => act b (g d)) ∘ f := by
      funext a
      simp only [Function.comp_apply, ← hc, Equiv.symm_apply_apply]
    rw [heq]
    exact f.symm.bijective.comp (hb.comp f.bijective)
  · have hU : MatrixLinearNs1134 (fun o => (f (A o), g (X o))) := by
      have := convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (f.prodCongr g)) _ h_log_hyp_334
      simpa using this
    have h2 := h.2 (fun o => f (A o)) (fun o => g (X o)) hU
    show dist (ξ.Y (fun o => f (A o)) ⊞₂ y.Y (fun o => g (X o)))
      (ξ.Y (fun o => f (act' (A o) (X o))) ⊞₂ y.Y (fun o => g (X o))) ≤ δ
    simp only [hc]
    exact h2

theorem core_arithmetic_prop_lem_1800 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ val_fld_48 : ConvexMeasureNs1988 w Γ}
    {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (hξ : ∀ A : towerBound → Γ, MatrixLinearNs1134 A → ξ.Y A = val_fld_48.Y A) (h : Le act ξ y δ) :
    Le act val_fld_48 y δ := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  have hA : MatrixLinearNs1134 A := convex_measure_eq_lem_5558 matrix_linear_eq_lem_9628 _ h_log_hyp_334
  have hA' : MatrixLinearNs1134 (fun o => act (A o) (X o)) := convex_measure_eq_lem_5558 (CoreArithmeticNs32.ConvexMeasureNs1952.convex_measure_eq_of_bij_lem_18 h.1) _ h_log_hyp_334
  rw [← hξ A hA, ← hξ _ hA']
  exact h.2 A X h_log_hyp_334

theorem core_arithmetic_eq_lem_2206 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ}
    {y y' : ConvexMeasureNs1988 w Δ} {δ : ℝ} (hy : ∀ X : towerBound → Δ, MatrixLinearNs1134 X → y.Y X = y'.Y X) (h : Le act ξ y δ) :
    Le act ξ y' δ := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  have hX : MatrixLinearNs1134 X := convex_measure_eq_lem_5558 matrix_linear_eq_lem_9380 _ h_log_hyp_334
  rw [← hy X hX]
  exact h.2 A X h_log_hyp_334

theorem core_arithmetic_eq_lem_1128 {σ : Type} {sc : CoreArithmeticNs3364} {h η : ℝ} {a : σ → AbelianHeightsNs136} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (J : w.ConvexMeasureNs1206 sc Q ((a t').convex_measure_eq_lem_2594 h η)) :
    (cast (congrArg (fun u => w.ConvexMeasureNs1206 sc Q ((a u).convex_measure_eq_lem_2594 h η)) ht) J).toArtinGaloisNs814.toConvexMeasureNs1988 = J.toArtinGaloisNs814.toConvexMeasureNs1988 := by
  subst ht
  rfl

theorem core_arithmetic_eq_lem_22066 {σ : Type} {sc : CoreArithmeticNs3364} {h η : ℝ} {a : σ → AbelianHeightsNs136} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : ZmodLogZmodStruct w sc Q ((a t').convex_measure_eq_lem_2594 h η)) :
    (cast (congrArg (fun u => ZmodLogZmodStruct w sc Q ((a u).convex_measure_eq_lem_2594 h η)) ht) ζ).toConvexMeasureNs1988 = ζ.toConvexMeasureNs1988 := by
  subst ht
  rfl

theorem core_arithmetic_eq_lem_23414 {σ : Type} {sc : CoreArithmeticNs3364} {h η : ℝ} {a : σ → AbelianHeightsNs136} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : ZmodLogZmodStruct w sc Q ((a t').convex_measure_eq_lem_2594 h η)) (hζ : ConvexMeasureNs1482.AbsZmodStruct2 ζ) :
    ConvexMeasureNs1482.AbsZmodStruct2 (cast (congrArg (fun u => ZmodLogZmodStruct w sc Q ((a u).convex_measure_eq_lem_2594 h η)) ht) ζ) := by
  subst ht
  exact hζ

theorem core_arithmetic_eq_lem_16098 {sc : CoreArithmeticNs3364} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] {q q₁ : ℕ} [NeZero q] [NeZero q₁] {a b : σ → AbelianHeightsNs136} {θ c : ℝ≥0}
    {D R o ν e lo U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ} (d : σ' ≃ σ)
    (s : CoreArithmeticStruct356 w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em) :
    Nonempty (CoreArithmeticStruct356 w sc h η σ' q q₁ (fun α => a (d α)) (fun α => b (d α)) θ c D R o ν e lo U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048
      em) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr d]
  have hb : CoreArithmeticNs118 (zmodDef_162 d q) := PolynomialRingsNs52.convex_measure_eq_lem_4216 _
  refine ⟨⟨tensorLiouvilleDef_10 (zmodDef_162 d q) hb s.y, convex_measure_prop_lem_496 hb s.rat, ?_, ?_, ?_, ?_, convex_measure_prop_lem_1650 hb s.mod⟩⟩
  · have h0 : 0 ≤ coreArithmeticDef_414 s.y := by
      unfold coreArithmeticDef_414
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold coreArithmeticDef_414
    split_ifs with hx
    · exact (matrix_linear_exists_lem_1344 s.y _ (convex_measure_eq_lem_5558 hb _ hx.choose_spec)).symm.le.trans s.abs_le_lem_2132
    · exact h0.trans s.abs_le_lem_2132
  · obtain ⟨ζ, hG, hN⟩ := s.sum_ne_zero_of_abs_lem
    refine ⟨fun α => ζ (d α), fun α => hG (d α), fun X hX => ?_⟩
    have h_eq_hyp_9734 : (fun k : σ => (ζ (d (d.symm k))).toConvexMeasureNs1988) = fun k => (ζ k).toConvexMeasureNs1988 := by
      funext k
      rw [d.apply_symm_apply]
    have h2 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ => (ζ (d (d.symm k))).toConvexMeasureNs1988).Y (fun o => zmodDef_162 d q (X o)) =
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun i : σ' => (ζ (d i)).toConvexMeasureNs1988).Y X :=
      CoreArithmeticNs746.core_arithmetic_eq_lem_1460 d (fun i => (ζ (d i)).toConvexMeasureNs1988) X hX
    rw [h_eq_hyp_9734] at h2
    have h1 := hN (fun o => zmodDef_162 d q (X o)) (convex_measure_eq_lem_5558 hb _ hX)
    rw [hcard]
    calc _ = dist (s.y.Y fun o => zmodDef_162 d q (X o))
          ((ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ => (ζ k).toConvexMeasureNs1988).Y fun o => zmodDef_162 d q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ diff_on_diff_exists_lem_8 J'
    let J : ∀ k : σ, w.ConvexMeasureNs1206 sc (Q' (d.symm k)) ((a k).convex_measure_eq_lem_2594 h η) := fun k =>
      cast (congrArg (fun u => w.ConvexMeasureNs1206 sc (Q' (d.symm k)) ((a u).convex_measure_eq_lem_2594 h η)) (d.apply_symm_apply k))
        (J' (d.symm k))
    have hL := s.abv (fun k => Q' (d.symm k)) (fun k => hQ (d.symm k)) (fun k => diff_on_diff_exists_lem_8 (d.symm k)) J
    have hL2 := core_arithmetic_prop_lem_678 (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d) (zmodDef_162 d q)
      (act' := IsZmodZmodEqPred20) (fun _ _ => rfl) hL
    rw [hcard]
    refine core_arithmetic_prop_lem_1800 (fun A hA => ?_) hL2
    have h_eq_hyp_9734 : (fun k : σ => (J k).toArtinGaloisNs814.toConvexMeasureNs1988) = fun k => (J' (d.symm k)).toArtinGaloisNs814.toConvexMeasureNs1988 := by
      funext k
      exact core_arithmetic_eq_lem_1128 (a := a) (d.apply_symm_apply k) (J' (d.symm k))
    show (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ => (J k).toArtinGaloisNs814.toConvexMeasureNs1988).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d (A o)) = _
    rw [h_eq_hyp_9734]
    exact CoreArithmeticNs746.core_arithmetic_eq_lem_1460 d (fun i => (J' i).toArtinGaloisNs814.toConvexMeasureNs1988) A hA
  · intro h_step_hyp_50276 hG'
    let ζ₁ : ∀ k : σ, ZmodLogZmodStruct w sc q₁ ((b k).convex_measure_eq_lem_2594 h η) := fun k =>
      cast (congrArg (fun u => ZmodLogZmodStruct w sc q₁ ((b u).convex_measure_eq_lem_2594 h η)) (d.apply_symm_apply k)) (h_step_hyp_50276 (d.symm k))
    have hG : ∀ k, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₁ k) := fun k =>
      core_arithmetic_eq_lem_23414 (a := b) (d.apply_symm_apply k) (h_step_hyp_50276 (d.symm k)) (hG' (d.symm k))
    have hU := s.upper ζ₁ hG
    have polynomial_rings_le_lem_644 := core_arithmetic_prop_lem_678 (zmodDef_162 d q) (zmodDef_162 d q₁) (act' := IsZmodZmodEqPred20) (fun _ _ => rfl) hU
    rw [hcard]
    refine core_arithmetic_eq_lem_2206 (fun X hX => ?_) polynomial_rings_le_lem_644
    have h_eq_hyp_9734 : (fun k : σ => (ζ₁ k).toConvexMeasureNs1988) = fun k => (h_step_hyp_50276 (d.symm k)).toConvexMeasureNs1988 := by
      funext k
      exact core_arithmetic_eq_lem_22066 (a := b) (d.apply_symm_apply k) (h_step_hyp_50276 (d.symm k))
    have h2 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ => (h_step_hyp_50276 (d.symm k)).toConvexMeasureNs1988).Y (fun o => zmodDef_162 d q₁ (X o)) =
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun i : σ' => (h_step_hyp_50276 i).toConvexMeasureNs1988).Y X :=
      CoreArithmeticNs746.core_arithmetic_eq_lem_1460 d (fun i => (h_step_hyp_50276 i).toConvexMeasureNs1988) X hX
    show θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => zmodDef_162 d q₁ (X o)) ⊞₂
        c • (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ => (ζ₁ k).toConvexMeasureNs1988).Y (fun o => zmodDef_162 d q₁ (X o)) =
      θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X ⊞₂ c • (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : σ' => (h_step_hyp_50276 α).toConvexMeasureNs1988).Y X
    rw [h_eq_hyp_9734, h2, core_arithmetic_eq_lem_17076]

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3578
