module

public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.CoreArithmetic.FieldConvexMeasureBij

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.CoreArithmeticNs1300
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 AnalyticZeroFree

def matrixDef_10 {κ T : Type} [DecidableEq κ] {m : ℕ} (k : κ) (X : towerBound → κ × T → ZMod m) : towerBound → κ × T → ZMod m :=
  fun ω α => if α.1 = k then X ω α else X ω α - X ω (k, α.2)

def zmodZmodDef_74 {κ T : Type} [DecidableEq κ] [DecidableEq T] {m : ℕ} (k : κ) (s : Finset (κ × T))
    (X : towerBound → κ × T → ZMod m) : towerBound → κ × T → ZMod m :=
  fun ω α => if α ∈ s then X ω α - X ω (k, α.2) else X ω α

theorem zmod_eq_of_bij_lem_16 {σ : Type} [DecidableEq σ] {m : ℕ} {α γ : σ} (h : γ ≠ α) :
    Function.Bijective fun v : σ → ZMod m => Function.update v α (v α - v γ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun v => Function.update v α (v α + v γ), fun v => ?_, fun v => ?_⟩
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

theorem core_arithmetic_eq_of_zmod_lem_220 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : towerBound → κ × T → ZMod (p ^ n)} (hX : MatrixLinearNs1134 X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hle : ∀ i τ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, A (i, τ) m μ ≤ A (k, τ) m μ)
    (s : Finset (κ × T)) (hs : ∀ α ∈ s, α.1 ≠ k) :
    MatrixLinearNs1134 (zmodZmodDef_74 k s X) ∧ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A (zmodZmodDef_74 k s X) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A X := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : zmodZmodDef_74 k (∅ : Finset (κ × T)) X = X := by
      funext ω α
      simp [zmodZmodDef_74]
    rw [h0]
    exact ⟨hX, rfl⟩
  | insert α s h_step_hyp_48000 ih =>
    have h_ne_hyp_12 : α.1 ≠ k := hs α (Finset.mem_insert_self α s)
    obtain ⟨hU, hM⟩ := ih fun β hβ => hs β (Finset.mem_insert_of_mem hβ)
    have h_ne_hyp_318 : ((k, α.2) : κ × T) ≠ α := fun h => h_ne_hyp_12 (by rw [← h])
    have hγs : ((k, α.2) : κ × T) ∉ s := fun h => hs _ (Finset.mem_insert_of_mem h) rfl
    have h_det_eq_hyp_6 : zmodZmodDef_74 k (insert α s) X = fun ω => Function.update (zmodZmodDef_74 k s X ω) α
        ((((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * zmodZmodDef_74 k s X ω α +
          (p : ZMod (p ^ n)) ^ (((0 : Fin 2) : ℕ)) * (-1) * zmodZmodDef_74 k s X ω (k, α.2)) := by
      funext ω β
      by_cases hβ : β = α
      · subst hβ
        simp [zmodZmodDef_74, h_step_hyp_48000, hγs, sub_eq_add_neg]
      · rw [Function.update_of_ne hβ]
        simp [zmodZmodDef_74, Finset.mem_insert, hβ]
    have hcomp : zmodZmodDef_74 k (insert α s) X =
        (fun v : κ × T → ZMod (p ^ n) => Function.update v α (v α - v (k, α.2))) ∘ zmodZmodDef_74 k s X := by
      rw [h_det_eq_hyp_6]
      funext ω β
      simp [sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rw [hcomp]
      exact AnalyticZeroFree.Field.CoreArithmeticDigitsNs2.convex_measure_prop_of_bij_lem_12 hU (zmod_eq_of_bij_lem_16 h_ne_hyp_318)
    · rw [h_det_eq_hyp_6, AnalyticZeroFree.Cone.zmod_eq_lem_790 S hA h_ne_hyp_318.symm 0 (fun m μ hμ => by simpa using hle α.1 α.2 m μ hμ) 1 (-1) hU]
      exact hM

theorem core_arithmetic_eq_of_zmod_lem_256 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : towerBound → κ × T → ZMod (p ^ n)} (hX : MatrixLinearNs1134 X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hle : ∀ i τ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, A (i, τ) m μ ≤ A (k, τ) m μ) :
    MatrixLinearNs1134 (matrixDef_10 k X) ∧ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A (matrixDef_10 k X) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A X := by
  have h : matrixDef_10 k X = zmodZmodDef_74 k (Finset.univ.filter fun α : κ × T => α.1 ≠ k) X := by
    funext ω α
    by_cases hα : α.1 = k <;> simp [matrixDef_10, zmodZmodDef_74, hα]
  rw [h]
  exact core_arithmetic_eq_of_zmod_lem_220 S k hX hA hle _ fun α hα => (Finset.mem_filter.1 hα).2

end ArtinDedekindLSeries.ArtinGaloisNs36.CoreArithmeticNs1300
