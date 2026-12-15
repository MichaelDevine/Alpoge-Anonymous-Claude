import Proofs.CombinatoricsGraph.XConvexMeasureEq
import Proofs.CoreArithmetic.XSumEq1508

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1454.X
open Matrix Filter Topology
theorem core_arithmetic_eq_lem_17920 {A : Type} [NormedCommRing A] {κ : Type} [DecidableEq κ] {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) {X Y Z : Matrix κ κ A} (x : MatrixLinearNs1586 r (X - 1))
    (y : MatrixLinearNs1586 r Y) (z : MatrixLinearNs1586 r (Z - 1)) : MatrixLinearNs1586 r (fromBlocks X Y 0 Z - 1) := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  · exact x i j
  · simpa using y i j
  · simpa using abelianHeightsDef_526
  · exact z i j
theorem convex_measure_le_lem_46 : IsComplexAnalyticEqPred76 := by
  intro HE ConvexMeasureNs2026 p _ S ζ A c T κ _ _ ρ N hN Θ ε hc hm hS e
  have q0 := combinatorics_graph_lt_lem (p := p)
  obtain ⟨cont_eq_lem_28, ha, ha'⟩ := hc ((p : ℝ)⁻¹ ^ 20) (by positivity)
  obtain ⟨M, hM, MvpolyPolyCardStruct14⟩ := (T.matrix_linear_prop_lem_2132 N hN).2.2.1 cont_eq_lem_28 ha
  obtain ⟨C, hC⟩ := HE p S ζ A c T M hM
  have m0 : 0 < max C 1 := one_pos.trans_le (le_max_right _ _)
  obtain ⟨d, d0, d1⟩ := NormedField.exists_norm_lt ℚ_[p] (r := min 1 (ε / max C 1)) (by positivity)
  have deriv_norm_integral_le_lem_2 : d ≠ 0 := norm_pos_iff.1 d0
  have d2 : ‖d‖ ≤ 1 := d1.le.trans (min_le_left _ _)
  refine ⟨‖d‖ * (p : ℝ)⁻¹ ^ 20, by positivity, fun ρ' witt_fld hc' hm' hS' h => ?_⟩
  have key : ∀ (g : S.G) (r : ℝ), 0 ≤ r → MatrixLinearNs1586 r (ρ g - 1) → MatrixLinearNs1586 (‖d‖ * r) (ρ' g - ρ g) →
      MatrixLinearNs1586 r (fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g) - 1) := fun g r abelianHeightsDef_526 a b => by
    refine core_arithmetic_eq_lem_17920 abelianHeightsDef_526 a (mono (convex_measure_eq_zero_lem_20 (norm_inv d).le b) (le_of_eq (by field_simp))) ?_
    simpa using add (mono b (mul_le_of_le_one_left abelianHeightsDef_526 d2)) a
  obtain ⟨h_step_hyp_59700, s2, polynomial_rings_not_lem_24⟩ := hC (κ ⊕ κ) (fun g => fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g)) (fun η val_fld_3528 => by
      obtain ⟨N₁, h1, a1⟩ := hc (‖d‖ * η) (by positivity)
      obtain ⟨N₂, h2, a2⟩ := hc' (‖d‖ * η) (by positivity)
      obtain ⟨N₃, h3, core_arithmetic_le_lem_1308⟩ := (T.matrix_linear_prop_lem_2132 N₁ h1).2.2.1 N₂ h2
      refine ⟨N₃, h3, fun g hg => key g η val_fld_3528.le (mono (a1 g (core_arithmetic_le_lem_1308 hg).1) (mul_le_of_le_one_left val_fld_3528.le d2)) ?_⟩
      simpa using core_arithmetic_prop_lem_12 (a2 g (core_arithmetic_le_lem_1308 hg).2) (a1 g (core_arithmetic_le_lem_1308 hg).1))
    ⟨by simp [hm.1, hm'.1], fun g hg k hk => by
      simp only [fromBlocks_multiply, hm.2 g (MvpolyPolyCardStruct14 hg).1 k (MvpolyPolyCardStruct14 hk).1, hm'.2 g (MvpolyPolyCardStruct14 hg).1 k (MvpolyPolyCardStruct14 hk).1, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_sub, Matrix.sub_mul,
        sub_self, smul_zero, sub_add_sub_cancel']⟩
    fun g hg => key g _ (by positivity) (ha' g (MvpolyPolyCardStruct14 hg).2) (h g (MvpolyPolyCardStruct14 hg).1)
  have x := ConvexMeasureNs2026 p S ζ A c T κ ρ (κ ⊕ κ) _ (fromRows 1 0) Θ h_step_hyp_59700 hS s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul]⟩
  have y := ConvexMeasureNs2026 p S ζ A c T κ ρ' (κ ⊕ κ) _ (fromRows 1 (d • 1)) witt_fld h_step_hyp_59700 hS' s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul, smul_smul, deriv_norm_integral_le_lem_2]⟩
  intro i j
  have x' := congrFun (congrFun x (.inl i)) j
  have y' := congrFun (congrFun y (.inl i)) j
  simp [ConvexMeasureNs860.up, Matrix.mul_apply, Matrix.one_apply, apply_ite (algebraMap ℚ_[p] S.Λ)] at x' y'
  rw [Matrix.sub_apply, x', y', add_sub_cancel_left]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_algebraMap', mul_comm]
  exact (mul_le_mul_of_nonneg_left ((polynomial_rings_not_lem_24 _ _).trans (le_max_left C 1)) d0.le).trans
    ((le_div_iff₀ m0).1 (d1.le.trans (min_le_right _ _)))
end PureShimura.MatrixLinearNs1454.X
