module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLawsConvexMeasureEq

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1274
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem matrix_exists_lem_104 (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : ConvexMeasureNs826.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun k => (a k).elim ⊤ (convexMeasureDef_148 y)) =
        matrixDef_148 v' fun k => (a' k).elim ⊤ (convexMeasureDef_148 fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := submodule_le_lem_186.{u} v
  refine ⟨fun j k => if ∃ p ∈ a k, Z p.1 ∧ 0 < p.2 then 0 else w j k,
    fun k => (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2), fun P y hy => ?_⟩
  rw [hw, ← convex_measure_eq_of_matrix_lem_132]
  refine iSup_congr fun k => ?_
  beta_reduce
  rcases a k with _ | ⟨x, b⟩
  · simp
  by_cases hx : Z x
  · rcases le_or_gt b 0 with hb | hb
    · simp [hx, hb, hb.not_gt, convexMeasureDef_148, hy x hx, FilteredRingGrading.convex_measure_ne_zero_lem_168]
    · simp only [hx, hb, hb.not_ge, convexMeasureDef_148, hy x hx, FilteredRingGrading.convex_measure_ne_zero_lem_168, Option.elim_some, Option.mem_def,
        Option.some.injEq, exists_eq_left', and_self, ite_true, ite_false, Int.cast_zero, CoreArithmeticNs170.Sub.suppSumDef,
        CoreArithmeticNs170.Sub.matrix_eq_lem_58]
      exact (CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54 _).symm
  · simp [hx, convexMeasureDef_148]

theorem convex_measure_prop_of_matrix_tendsto_lem {I : Type*} (l : Filter I) (M : I → ConvexMeasureNs826.{u} ℚ) (hM : ∀ i, (M i).mass_2 = 1)
    (y : ∀ i, A → (M i).F) (N : ConvexMeasureNs826.{u} ℚ) (hN : N.mass_2 = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (sum_le_lem_288 : ∀ a, ¬Z a → ∀ b, (z a).schemes_curves_eq_lem_2 {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      IsMatrixMatrixExistsPred18 v → Tendsto (fun i => diff_matrix_det_eq_lem v (fun k => y i (a k)) β) l (𝓝 (diff_matrix_det_eq_lem v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => ConvexMeasureNs826.matrixLinearDef_900 (M := M i) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun k => (a k).elim ⊤ (convexMeasureDef_148 (y i)))) l
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (M := N) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun k => (a k).elim ⊤ (convexMeasureDef_148 z)))) := by
  obtain ⟨v', a', e⟩ := matrix_exists_lem_104.{u} Z v a
  rw [e N z hz]
  refine (convex_measure_prop_of_matrix_tendsto_lem_2 (A := {a // ¬Z a}) l M hM (fun i a => y i a.1) N hN (fun a => z a.1)
    (fun a => sum_le_lem_288 a.1 a.2) (fun w c β hw => ?_) v' a').congr fun i => by rw [e (M i) (y i) (hy i)]
  have read : ∀ {P : ConvexMeasureNs826.{u} ℚ} (x : A → P.F), x a₀ = 0 →
      (fun k => (c k).elim 0 fun a => x a.1) = fun k => x ((c k).elim a₀ Subtype.val) := fun x hx =>
    funext fun k => by cases c k <;> simp [hx]
  rw [read z (hz a₀ h₀)]
  exact (h w _ β hw).congr fun i => by rw [read (y i) (hy i a₀ h₀)]

theorem convex_measure_eq_of_matrix_lem_82 {K : Type} [Field K] {M N : ConvexMeasureNs826.{u} K} {φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v (fun k => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (y k)) β = diff_matrix_det_eq_lem v y β := by
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [IsMatrixCardMatrixLtPred, convex_measure_eq_of_matrix_lem_132, CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem, ConvexMeasureNs826.convex_measure_eq_lem_6416, ← φ.matrix_linear_mem_lem_858, ← φ.matrix_linear_eq_lem_10190, hφ ρ]

end PlacedTensorLiouville.ConvexMeasureNs1274
