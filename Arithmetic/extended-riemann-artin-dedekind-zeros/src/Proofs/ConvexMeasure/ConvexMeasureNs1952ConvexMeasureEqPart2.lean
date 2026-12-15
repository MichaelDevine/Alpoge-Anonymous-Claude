module

public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1952

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_eq_of_bij_lem_18 {Γ₀ h_step_hyp_61374 : Type} [Fintype Γ₀] [Fintype h_step_hyp_61374] {f : Γ₀ → h_step_hyp_61374 → Γ₀}
    (hf : ∀ d, Function.Bijective fun a => f a d) : CoreArithmeticNs118 (fun p : Γ₀ × h_step_hyp_61374 => f p.1 p.2) := by
  intro c
  have e : {p : Γ₀ × h_step_hyp_61374 // f p.1 p.2 = c} ≃ h_step_hyp_61374 :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hf d).2 c).choose, d), ((hf d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        apply Subtype.ext
        exact Prod.ext ((hf d).1 (((hf d).2 c).choose_spec.trans hp.symm)) rfl
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem convex_measure_prop_of_bij_lem {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ S Λ e τ : ℝ}
    (h : Le act ξ y δ) (hξ : TensorLiouvilleNs16 ξ S Λ e) (h_le_hyp_8702 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (g₁ : Γ' → Γ) (hg₁ : CoreArithmeticNs118 g₁) (g₂ : Δ' → Δ) (hg₂ : CoreArithmeticNs118 g₂)
    (h_step_hyp_40870 : ∀ d, Function.Bijective fun a => act' a d)
    (hU : ∀ (P : towerBound → Γ') (R : towerBound → Δ'), MatrixLinearNs1134 (fun o => (P o, R o)) →
      MatrixLinearNs1134 (fun o => (g₁ (P o), g₂ (R o))))
    (hw : ∀ (P : towerBound → Γ') (R : towerBound → Δ'), MatrixLinearNs1134 (fun o => (P o, R o)) →
      card_abs_prod_le_lem (fun o => g₁ (act' (P o) (R o)) ≠ act (g₁ (P o)) (g₂ (R o))) ≤ τ) :
    Le act' (tensorLiouvilleDef_10 g₁ hg₁ ξ) (tensorLiouvilleDef_10 g₂ hg₂ y) (δ + e + Λ * artinGaloisDef_72 τ S) := by
  refine ⟨h_step_hyp_40870, fun P R hPR => ?_⟩
  have h_log_hyp_334 := hU P R hPR
  have h1 := h.2 (fun o => g₁ (P o)) (fun o => g₂ (R o)) h_log_hyp_334
  have hX1 : MatrixLinearNs1134 fun o => act (g₁ (P o)) (g₂ (R o)) :=
    convex_measure_eq_lem_5558 (convex_measure_eq_of_bij_lem_18 h.1) (fun o => (g₁ (P o), g₂ (R o))) h_log_hyp_334
  have hX2 : MatrixLinearNs1134 fun o => g₁ (act' (P o) (R o)) :=
    convex_measure_eq_lem_5558 hg₁ _ (convex_measure_eq_lem_5558 (convex_measure_eq_of_bij_lem_18 h_step_hyp_40870) (fun o => (P o, R o)) hPR)
  have hm := hξ _ _ hX2 hX1 τ h_le_hyp_8702 hτ1 (hw P R hPR)
  show dist (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))) ≤ δ + e + Λ * artinGaloisDef_72 τ S
  have h3 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o)))) (y.Y (fun o => g₂ (R o)))
  rw [dist_self, add_zero] at h3
  linarith [dist_triangle (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o))) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))),
    dist_comm (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (ξ.Y (fun o => g₁ (act' (P o) (R o))))]

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1952
