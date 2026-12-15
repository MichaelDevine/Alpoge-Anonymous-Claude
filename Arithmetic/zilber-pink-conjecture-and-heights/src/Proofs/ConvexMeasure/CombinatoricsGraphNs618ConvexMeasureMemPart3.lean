module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart53
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticExists
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : towerBound → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem convex_measure_mem_lem_420 {Γ : Type} {Z : towerBound → Γ} {x y : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z y) : ConvexMeasureConeNs2 Z (x ⊞₂ y) := by
  intro g hg
  rw [convex_measure_eq_lem_3814, hx g hg, hy g hg]

theorem convex_measure_eq_lem_894 {Γ : Type} [Fintype Γ] {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {ι : Type} (u : ι → W.M.F) (l : List ι)
    (hl : ∀ i ∈ l, ConvexMeasureConeNs2 Z (u i)) :
    ConvexMeasureConeNs2 Z ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (u i)).sum := by
  induction l with
  | nil => exact ⟨fun g _ => convex_measure_eq_zero_lem_972 g, by simp⟩
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self ..)
    obtain ⟨h₁, h₂⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine ⟨convex_measure_mem_lem_420 hi h₁, ?_⟩
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [convex_measure_eq_lem_2624 IsConvexMeasureExistsPred82 hi h₁, h₂]

theorem sum_le_lem_228 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hF : MatrixLinearNs1134 F) (B : WittSubspaceNs122) :
    -(∑ α, mass_2 p n (A α)) ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A F) (B.mvpoly_poly_eq_lem_14 W) := by
  classical
  have h_coeff_ne_zero_hyp_24 : ∀ α, MatrixLinearNs1134 fun ω => F ω α := fun α => ((convex_measure_iff_lem_316 (E := fun α ω => F ω α)).1 hF).1 α
  obtain ⟨K, hK⟩ := hF.1.convex_measure_eq_lem_1760 B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := ConvexMeasureNs878.convex_measure_prop_of_disjoint_lem_22 B.g hd
  have hneg : B.mvpoly_poly_eq_lem_14 W = (⟨B.g, K \ B.I⟩ : WittSubspaceNs122).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).mvpoly_poly_eq_lem_14 W :=
    (hsplit.coreArithmeticDef_324 (W := W)).2.2
  have step₁ : tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A F) ((⟨B.g, K \ B.I⟩ : WittSubspaceNs122).top W) +
      tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).mvpoly_poly_eq_lem_14 W) ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A F) (B.mvpoly_poly_eq_lem_14 W) := by
    rw [hneg]
    exact convex_measure_le_lem_3684 _ _ _
  have hloc : Loc (convex_measure_eq_lem_1760 B.g (IsPrimeLePred116 (K \ B.I))) := (convex_measure_eq_lem_7544 _).convex_measure_eq_lem_1760 B.g
  have h_step_hyp_15458 : ConvexMeasureNs956 ((⟨B.g, K \ B.I⟩ : WittSubspaceNs122).top W) := by
    rw [WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem, convex_measure_eq_lem_5350 B.g (convex_measure_eq_lem_7544 _)]
    exact (convex_measure_eq_lem_6708 hloc).convex_measure_eq_lem_7594 hloc
  have step₂ : 0 ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A F) ((⟨B.g, K \ B.I⟩ : WittSubspaceNs122).top W) := by
    rw [convex_measure_eq_lem_500]
    refine le_trans ?_ (abs_sum_le_lem_160 _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [convex_measure_eq_lem_500]
    exact core_arithmetic_lt_lem_72 S (hA α) (h_coeff_ne_zero_hyp_24 α) h_step_hyp_15458
  have hIs : (⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).Is (convex_measure_eq_lem_1760 B.g (IsPrimeLePred116 (B.I ∪ (K \ B.I)))) := by
    have h₀ : (WittSubspaceNs122.core_arithmetic_le_lem_6 (B.I ∪ (K \ B.I))).Is (IsPrimeLePred116 (B.I ∪ (K \ B.I))) :=
      CombinatoricsGraphNs104.convex_measure_iff_lem_158.2 (convex_measure_iff_lem_304 _)
    simpa [WittSubspaceNs122.move, WittSubspaceNs122.core_arithmetic_le_lem_6] using CombinatoricsGraphNs104.convex_measure_eq_lem_5722 h₀ B.g
  have hKL : K ⊆ B.I ∪ (K \ B.I) := fun k hk => by
    by_cases h : k ∈ B.I
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h⟩)
  have key : ∀ ν ν' : towerBound, IsPrimeLePred116 (B.I ∪ (K \ B.I)) ν = IsPrimeLePred116 (B.I ∪ (K \ B.I)) ν' →
      convex_measure_eq_lem_1760 B.g⁻¹ F ν = convex_measure_eq_lem_1760 B.g⁻¹ F ν' := by
    intro ν ν' hν
    have h_step_hyp_22290 : IsPrimeLePred116 K ν = IsPrimeLePred116 K ν' := funext fun k => congrFun hν ⟨k.1, hKL k.2⟩
    rw [← convex_measure_eq_lem_7540 hK ν, ← convex_measure_eq_lem_7540 hK ν', h_step_hyp_22290]
  have h_step_hyp_56540 : IsConvexMeasureEqPred184 F (convex_measure_eq_lem_1760 B.g (IsPrimeLePred116 (B.I ∪ (K \ B.I)))) := by
    intro ω ω' hω
    calc F ω = convex_measure_eq_lem_1760 B.g (convex_measure_eq_lem_1760 B.g⁻¹ F) ω := by rw [convex_measure_eq_lem_930]
      _ = convex_measure_eq_lem_1760 B.g⁻¹ F (B.g.1.symm ω) := rfl
      _ = convex_measure_eq_lem_1760 B.g⁻¹ F (B.g.1.symm ω') := key _    _ hω
      _ = convex_measure_eq_lem_1760 B.g (convex_measure_eq_lem_1760 B.g⁻¹ F) ω' := rfl
      _ = F ω' := by rw [convex_measure_eq_lem_930]
  have h_mem_hyp_1824 : (⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).ArtinGaloisNs2186 (ideal_mem_of_mvpoly_poly_lem S n A F) :=
    ((convex_measure_eq_lem_2588 S hA hF).mono h_step_hyp_56540).on hIs.ge
  have h_le_hyp_6930 : tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).top W) +
      tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).mvpoly_poly_eq_lem_14 W) = 0 :=
    ((WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := W) _).polynomial_rings_iff_lem_330 _).1 (WittSubspaceNs122.convex_measure_eq_lem_4804 h_mem_hyp_1824)
  have h_le_hyp_776 : MatrixLinearNs1134 (convex_measure_eq_lem_1760 B.g (IsPrimeLePred116 (B.I ∪ (K \ B.I)))) := (discr_measurable_eq_lem _).convex_measure_eq_lem_1760 B.g
  have h_step_hyp_46074 : ∀ α, IsConvexMeasureEqPred184 (fun ω => F ω α) (convex_measure_eq_lem_1760 B.g (IsPrimeLePred116 (B.I ∪ (K \ B.I)))) :=
    fun α ω ω' h => congrFun (h_step_hyp_56540 ω ω' h) α
  have h_sum_hyp_258 : ∀ α, tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 B.g (IsPrimeLePred116 (B.I ∪ (K \ B.I))))) (primeZmodDef_20 S n (A α) fun ω => F ω α) =
      mass_2 p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := core_arithmetic_exists_lem_244 h_le_hyp_776 (h_coeff_ne_zero_hyp_24 α) (h_step_hyp_46074 α)
    rw [convex_measure_eq_lem_5488 h₂ h₁]
    exact convex_measure_eq_lem_1614 S (hA α) (h_coeff_ne_zero_hyp_24 α) hind
  have h_step_hyp_49956 : tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).top W) = ∑ α, mass_2 p n (A α) := by
    rw [hIs.top, convex_measure_eq_lem_500]
    have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, ConvexMeasureConeNs2 (convex_measure_eq_lem_1760 B.g (IsPrimeLePred116 (B.I ∪ (K \ B.I))))
        (primeZmodDef_20 S n (A α) fun ω => F ω α) :=
      fun α _ => ((convex_measure_eq_lem_180 S (hA α)).eqv.polynomial_rings_exists_lem (h_coeff_ne_zero_hyp_24 α)).mono (h_step_hyp_46074 α)
    have h := (convex_measure_eq_lem_894 h_le_hyp_776 (fun α => primeZmodDef_20 S n (A α) fun ω => F ω α) _ hfix).2
    show tensorLiouvilleDef_126 _ (core_arithmetic_prop_lem_1546 Finset.univ fun α => primeZmodDef_20 S n (A α) fun ω => F ω α) = _
    rw [core_arithmetic_prop_lem_1546, h, Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun α _ => h_sum_hyp_258 α
  linarith

end AnalyticZeroFree.Cone
