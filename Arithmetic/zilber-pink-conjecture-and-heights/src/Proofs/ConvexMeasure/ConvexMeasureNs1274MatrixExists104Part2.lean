module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLawsConvexMeasureEqPart2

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
  let a' : κ → Option ({a // ¬Z a} × ℝ) := fun k =>
    (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2)
  refine ⟨Matrix.of fun j k => if (a k).elim False fun p => Z p.1 ∧ 0 < p.2 then 0 else w j k,
    a', fun P y hy => ?_⟩
  rw [hw, convex_measure_eq_of_matrix_lem_132]
  unfold CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem
  refine Finset.sup_congr rfl fun k _ => ?_
  rcases hk : a k with _ | ⟨b, t⟩
  · simp [a', hk, matrixMatrixDef_262]
  rcases le_or_gt t 0 with ht | ht <;> by_cases hb : Z b <;>
    simp [a', hk, hb, ht, not_lt.2, not_le.2, convexMeasureDef_148, hy b, FilteredRingGrading.convex_measure_ne_zero_lem_168, CoreArithmeticNs170.Sub.suppSumDef, matrixMatrixDef_262,
      show Matrix.of (fun (_ : ρ) (_ : Unit) => (0 : ℚ)) = 0 from rfl]

theorem convex_measure_prop_of_matrix_tendsto_lem {I : Type*} (l : Filter I) (M : I → ConvexMeasureNs826.{u} ℚ) (hM : ∀ i, (M i).mass_2 = 1)
    (y : ∀ i, A → (M i).F) (N : ConvexMeasureNs826.{u} ℚ) (hN : N.mass_2 = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (sum_le_lem_288 : ∀ a, ¬Z a → ∀ b, (z a).schemes_curves_eq_lem_2 {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      IsMatrixMatrixExistsPred18 v → Tendsto (fun i => diff_matrix_det_eq_lem v (fun k => y i (a k)) β) l (𝓝 (diff_matrix_det_eq_lem v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => ConvexMeasureNs826.matrixLinearDef_900 (M := M i) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun k => (a k).elim ⊤ (convexMeasureDef_148 (y i)))) l
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (M := N) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun k => (a k).elim ⊤ (convexMeasureDef_148 z)))) := by
  obtain ⟨v', a', hs⟩ := matrix_exists_lem_104.{u} Z v a
  let y' : ∀ i, {a // ¬Z a} → (M i).F := fun i b => y i b.1
  let z' : {a // ¬Z a} → N.F := fun b => z b.1
  have key : Tendsto (fun i => ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v' fun k => (a' k).elim ⊤ (convexMeasureDef_148 (y' i)))) l
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v' fun k => (a' k).elim ⊤ (convexMeasureDef_148 z')))) := by
    refine convex_measure_prop_of_matrix_tendsto_lem_2 l M hM y' N hN z' (fun b => sum_le_lem_288 b.1 b.2) ?_ v' a'
    intro ρ' κ' _ _ _ w c β hw
    convert h w (fun k => (c k).elim a₀ Subtype.val) β hw using 3 <;>
      funext k <;> cases c k <;> simp [y', z', hy, hz, h₀]
  rw [hs N z hz]
  exact key.congr fun i => by rw [hs (M i) (y i) (hy i)]

theorem convex_measure_eq_of_matrix_lem_82 {K : Type} [Field K] {M N : ConvexMeasureNs826.{u} K} {φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v (fun k => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (y k)) β = diff_matrix_det_eq_lem v y β := by
  have e : ∀ U : κ → M.Sub Unit, matrixDef_148 v (fun k => φ.app Unit (U k)) = φ.app ρ (matrixDef_148 v U) := fun U => by
    simp only [matrixDef_148, hφ.matrix_linear_eq_lem_13568, CoreArithmeticNs170.Hom.matrix_linear_mem_lem_858]
  simp only [diff_matrix_det_eq_lem, IsMatrixCardMatrixLtPred, ConvexMeasureNs826.convex_measure_eq_lem_6416, e, hφ ρ]

end PlacedTensorLiouville.ConvexMeasureNs1274
