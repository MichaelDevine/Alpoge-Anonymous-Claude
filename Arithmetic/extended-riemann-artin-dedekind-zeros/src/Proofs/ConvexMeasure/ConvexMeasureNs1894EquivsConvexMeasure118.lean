module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
public import Proofs.ConvexMeasure.ConeConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1894

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

section Equivs

variable {R : Type*} [AddCommGroup R] {σ : Type*} [DecidableEq σ]

def convexMeasureDef_118 (s : Finset σ) : (σ → R) × (σ → R) ≃ (σ ⊕ σ → R) where
  toFun q := Sum.elim (fun α => q.1 α + if α ∈ s then q.2 α else 0) q.2
  invFun f := (fun α => f (Sum.inl α) - if α ∈ s then f (Sum.inr α) else 0, fun α => f (Sum.inr α))
  left_inv q := by
    ext α <;> simp
  right_inv f := by
    ext (α | α) <;> simp

end Equivs

def zmodZmodDef_234 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun x := sumDef_528 s x
  invFun x := sumDef_528 (-s) x
  left_inv x := by
    simp only [sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, neg_add_cancel, matrix_ne_lem_16, Matrix.one_mulVec]
  right_inv x := by
    simp only [sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, add_neg_cancel, matrix_ne_lem_16, Matrix.one_mulVec]

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

section IsClosedSchemeExistsPred

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_eq_of_zmod_lem_316 {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (A α))
    (hB : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (B α)) (hle : ∀ α j, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α j μ ≤ B α j μ)
    {X Y : towerBound → σ → ZMod (p ^ n)} (hXY : MatrixLinearNs1134 fun ω => (X ω, Y ω)) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A X ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n B Y =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun ω => X ω + Y ω) ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n B Y := by
  have hC : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (Sum.elim A B α) := fun α => by
    cases α with
    | inl α => exact hA α
    | inr α => exact hB α
  have hU : ∀ s : Finset σ, MatrixLinearNs1134 fun ω => convexMeasureDef_118 s (X ω, Y ω) := fun s =>
    hXY.comp (convex_measure_eq_lem_4216 (convexMeasureDef_118 s))
  have key : ∀ s : Finset σ,
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (Sum.elim A B) (fun ω => convexMeasureDef_118 s (X ω, Y ω)) =
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (Sum.elim A B) (fun ω => convexMeasureDef_118 ∅ (X ω, Y ω)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s convex_measure_prop_lem_1812 ih =>
      rw [← ih]
      have h_coeff_eq_hyp_48 := AnalyticZeroFree.Cone.zmod_eq_lem_790 S hC (α := Sum.inl a) (γ := Sum.inr a) Sum.inl_ne_inr 0
        (fun j μ hμ => by simpa using hle a j μ hμ) 1 1 (hU s)
      rw [← h_coeff_eq_hyp_48]
      congr 1
      funext ω
      ext (b | b)
      · by_cases hb : b = a
        · subst hb
          simp [convexMeasureDef_118, convex_measure_prop_lem_1812]
        · simp [convexMeasureDef_118, Function.update_apply, hb]
      · simp [convexMeasureDef_118, Function.update_apply]
  have e0 := AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_238 S hC (hU ∅)
  have e1 := AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_238 S hC (hU Finset.univ)
  have linear_recurrence_eq_lem_96 : (fun ω α => convexMeasureDef_118 (∅ : Finset σ) (X ω, Y ω) (Sum.inl α)) = X := by
    funext ω α
    simp [convexMeasureDef_118]
  have f1 : (fun ω α => convexMeasureDef_118 (Finset.univ : Finset σ) (X ω, Y ω) (Sum.inl α)) =
      fun ω => X ω + Y ω := by
    funext ω α
    simp [convexMeasureDef_118]
  rw [linear_recurrence_eq_lem_96] at e0
  rw [f1] at e1
  rw [key] at e1
  exact e0.symm.trans e1

end IsClosedSchemeExistsPred

theorem convex_measure_eq_of_zmod_lem_480 {t m : AbsAbsStruct r} (ht : IsConvexMeasureEqPred56 n t) (hm : IsConvexMeasureEqPred56 n m)
    (hle : ∀ i j, ∀ μ ∈ matrix_linear_eq_lem_80 p, t i j μ ≤ m i j μ) {Z₁ : towerBound → Fin (r + 1) → ZMod (p ^ n)}
    (h_step_hyp_56712 : MatrixLinearNs1134 fun ω => (Z ω, Z₁ ω)) (u : Node2) :
    IsAbsZmodPropPred8 S n t Z u ⊞₂ IsAbsZmodPropPred8 S n m Z₁ u = IsAbsZmodPropPred8 S n t (fun ω => Z ω + Z₁ ω) u ⊞₂ IsAbsZmodPropPred8 S n m Z₁ u := by
  cases u with
  | none =>
    simp only [IsAbsZmodPropPred8, zmodDef_228]
    exact convex_measure_eq_of_zmod_lem_316 S (A := t ∘ Fin.rev) (B := m ∘ Fin.rev) (fun i => ht (Fin.rev i))
      (fun i => hm (Fin.rev i)) (fun i j μ hμ => hle (Fin.rev i) j μ hμ) h_step_hyp_56712
  | some v =>
    have hT : MatrixLinearNs1134 fun ω => (sumDef_528 (v : ZMod (p ^ n)) (Z ω), sumDef_528 (v : ZMod (p ^ n)) (Z₁ ω)) :=
      h_step_hyp_56712.comp (convex_measure_eq_lem_4216 ((zmodZmodDef_234 r (v : ZMod (p ^ n))).prodCongr (zmodZmodDef_234 r (v : ZMod (p ^ n)))))
    have matrix_linear_le_lem_250 : (fun ω => sumDef_528 (v : ZMod (p ^ n)) (Z ω + Z₁ ω)) =
        fun ω => sumDef_528 (v : ZMod (p ^ n)) (Z ω) + sumDef_528 (v : ZMod (p ^ n)) (Z₁ ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    simp only [IsAbsZmodPropPred8, zmodZmodDef_46]
    rw [matrix_linear_le_lem_250]
    exact convex_measure_eq_of_zmod_lem_316 S ht hm hle hT

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1894
