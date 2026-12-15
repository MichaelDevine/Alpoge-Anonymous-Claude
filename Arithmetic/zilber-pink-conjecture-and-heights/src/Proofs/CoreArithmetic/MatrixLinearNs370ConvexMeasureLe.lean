module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906Part2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs10Part2
import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticNs32Part2
import Proofs.CombinatoricsGraph.MatrixLinearNs370CardLe286Part2
import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmetic68Part2
import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart4

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}

omit [Infinite K] in
theorem CoreArithmeticNs3906.convex_measure_le_lem_848 (S : CoreArithmeticNs3906 M) : ∃ S' : ConvexMeasureNs906 M, S'.toCoreArithmeticNs3906 = S := by
  obtain ⟨ρ, hu, core_arithmetic_eq_lem_15176, hd⟩ := S.core_arithmetic_exists_of_abs_lem
  exact ⟨⟨S, ρ, fun α => congrArg Units.val (hu α), fun β => congrArg Units.val (core_arithmetic_eq_lem_15176 β),
    fun t => congrArg Units.val (hd t)⟩, rfl⟩

theorem CoreArithmeticNs3906.convex_measure_exists_lem_116 (S : CoreArithmeticNs3906 M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ),
    S.CoreArithmeticNs50 O ∧ ConvexMeasureNs826.matrixLinearDef_900 O ≤ ε ∧ S.toCoreArithmeticNs506.suppSumProdDef n ≤ O ∧ S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.combinatorics_graph_exists_lem_54 hε
  exact ⟨S.computable_eq_lem_18 N, N, S.combinatorics_graph_le_lem_2362 N, hN, S.combinatorics_graph_le_lem_390 N, S.combinatorics_graph_le_lem_1110 N⟩

namespace ConvexMeasureNs906
variable (S : ConvexMeasureNs906 M)
omit [Infinite K]

private theorem core_arithmetic_eq_lem_19684 (α : K) : S.ρ (detDef_2 α) = S.sumDef_606 α := Units.ext (S.sum_mem_fld_6 α)
private theorem core_arithmetic_eq_lem_10412 (β : K) : S.ρ (detDef_8 β) = S.polynomial_rings_eq_lem_2610 β := Units.ext (S.sum_mem_fld_2 β)
private theorem core_arithmetic_eq_lem_17880 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} (h : u • S.toCoreArithmeticNs506.w₀ = S.toCoreArithmeticNs506.w₀) :
    convexMeasureDef_570 u S.toCoreArithmeticNs506.convexMeasureDef_8 = S.toCoreArithmeticNs506.convexMeasureDef_8 := convex_measure_eq_lem_4248 fun a => (congrFun h ⌈a - 1 / 2⌉).le

theorem convex_measure_mem_lem_422 {T : M.Sub Unit} (h : S.CoreArithmeticNs50 T) (g : SpecialLinearGroup (Fin 2) K) :
    Stab (S.ρ g).1 T := by
  refine (Subgroup.closure_induction (p := fun x _ => Stab (S.ρ x).1 T ∧ Stab (S.ρ x⁻¹).1 T)
    ?_ (by simp [Stab.mvpoly_poly_eq_lem]) (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_)
    (convex_measure_prop_lem_494 (A := K) ▸ Subgroup.mem_top g)).1
  · rintro _ (⟨α, rfl⟩ | ⟨α, rfl⟩) <;>
      simp only [map_inv, core_arithmetic_eq_lem_19684, core_arithmetic_eq_lem_10412, CoreArithmeticNs3906.sumDef_606, CoreArithmeticNs3906.polynomial_rings_eq_lem_2610, ← CombinatoricsGraphNs576.combinatorics_graph_eq_lem_2856]
    exacts [⟨h.core_arithmetic_eq_lem_13484 α, h.core_arithmetic_eq_lem_13484 (-α)⟩, ⟨h.core_arithmetic_eq_lem_5218 α, h.core_arithmetic_eq_lem_5218 (-α)⟩]
  · simpa only [_root_.mul_inv_rev, map_mul] using ⟨hx.1.mul hy.1, hy.2.mul hx.2⟩
  · simpa only [inv_inv] using hx.symm

theorem convex_measure_eq_lem_1784 : S.mvpoly_poly_weighted_homog_le_lem_2 (0 : K) = S.toCoreArithmeticNs506.convexMeasureDef_8 :=
  (congrArg (convexMeasureDef_570 · _) (S.core_arithmetic_eq_lem_19684 0)).trans (S.core_arithmetic_eq_lem_17880 (S.core_arithmetic_eq_lem_19538 _))

theorem convex_measure_eq_lem_4658 : S.mvpoly_poly_weighted_homog_le_lem_2 OnePoint.infty = S.toCoreArithmeticNs506.w' := FilteredRingGrading.ext (funext fun a => by
  rw [mvpoly_poly_weighted_homog_le_lem_2, convex_measure_eq_lem_3418, matrix_eq_zero_lem_8]
  simp only [convexMeasureDef_324, map_mul, core_arithmetic_eq_lem_19684, core_arithmetic_eq_lem_10412]
  exact congrFun (S.core_arithmetic_ne_zero_lem_620 one_ne_zero) _)

theorem convex_measure_eq_lem_6986 (a : ℝ) : (S.mvpoly_poly_weighted_homog_le_lem_2 (1 : K)).step a = (S.toCoreArithmeticNs506.suppSumProdDef ⌈a - 1 / 2⌉).matrixLinearDef_58 (S.u 1) := by
  rw [mvpoly_poly_weighted_homog_le_lem_2, convex_measure_eq_lem_3418]; exact congrArg (CoreArithmeticNs170.Sub.matrixLinearDef_58 · _) (S.sum_mem_fld_6 1)

theorem convex_measure_eq_lem_2406 (g : SpecialLinearGroup (Fin 2) K) :
    convexMeasureDef_570 (S.ρ g) S.toCoreArithmeticNs506.convexMeasureDef_8 = S.mvpoly_poly_weighted_homog_le_lem_2 (artin_galois_eq_lem_56 (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, hb⟩ := convex_measure_exists_lem_400 _ (matrix_exists_lem_72 g)
  have hd : S.ρ (detDef_24 t) = S.toCoreArithmeticNs506.tor (fun i => -2 * i - 1) t := Units.ext (S.sum_mem_fld t)
  conv_lhs => rw [← mul_inv_cancel_left (detDef_18 (artin_galois_eq_lem_56 (g 0 0) (g 1 0))) g, map_mul, convex_measure_eq_lem_4206]
  rw [S.core_arithmetic_eq_lem_17880 (by rw [hb, map_mul, mul_smul, core_arithmetic_eq_lem_10412, S.core_arithmetic_ne_zero_lem_760, hd, CoreArithmeticNs506.core_arithmetic_eq_lem_23572]), mvpoly_poly_weighted_homog_le_lem_2]

private theorem core_arithmetic_le_lem_1182 {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.mvpoly_poly_weighted_homog_le_lem_2 s = convexMeasureDef_570 (S.ρ g) S.toCoreArithmeticNs506.convexMeasureDef_8 ∧ S.mvpoly_poly_weighted_homog_le_lem_2 s' = convexMeasureDef_570 (S.ρ g) S.toCoreArithmeticNs506.w' := by
  obtain ⟨g, hs, hs'⟩ := core_arithmetic_eq_lem_12270 h
  refine ⟨g, by rw [convex_measure_eq_lem_2406, hs], ?_⟩
  let g' : SpecialLinearGroup (Fin 2) K := g * detDef_18 OnePoint.infty
  have e : artin_galois_eq_lem_56 (g' 0 0) (g' 1 0) = s' := by
    rw [← hs']; congr 1 <;> simp [g', core_arithmetic_eq_lem_9638, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← e, ← convex_measure_eq_lem_2406, map_mul, convex_measure_eq_lem_4206]; exact congrArg _ S.convex_measure_eq_lem_4658

theorem convex_measure_eq_lem_6580 {s s' : OnePoint K} (h : s ≠ s') : FilteredRingGrading.ConvexMeasureShiftNs (S.mvpoly_poly_weighted_homog_le_lem_2 s) (S.mvpoly_poly_weighted_homog_le_lem_2 s') := by
  obtain ⟨g, hs, hs'⟩ := S.core_arithmetic_le_lem_1182 h
  rw [hs, hs']; exact core_arithmetic_eq_lem_17006 _ S.toCoreArithmeticNs506.convex_measure_ne_lem_58

theorem convex_measure_prop_lem_718 {T : M.Sub Unit} (hT : S.CoreArithmeticNs50 T) {s s' : OnePoint K} (h : s ≠ s') :
    FilteredRingGrading.ConvexMeasureShiftNs2 (S.mvpoly_poly_weighted_homog_le_lem_2 s) (S.mvpoly_poly_weighted_homog_le_lem_2 s') T := by
  obtain ⟨g, hs, hs'⟩ := S.core_arithmetic_le_lem_1182 h
  rw [hs, hs']; exact core_arithmetic_prop_lem_2748 (S.convex_measure_mem_lem_422 hT g) ((S.toCoreArithmeticNs506.convex_measure_iff_lem_22 T).2 hT.1)

theorem convex_measure_eq_lem_2444 {O : M.Sub Unit} (hO : S.CoreArithmeticNs50 O) {n : ℕ} (h₁ : S.toCoreArithmeticNs506.suppSumProdDef n ≤ O)
    (h₂ : S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-n) ≤ O) :
    ∃ S' : ConvexMeasureNs906 (cont_measurable_norm_eq_lem ⊤ O le_top), S'.toCoreArithmeticNs506.ConvexMeasureCalculusNs n ∧ (∀ s, S'.mvpoly_poly_weighted_homog_le_lem_2 s = poly_coeff_mem_lem_8 ⊤ O le_top (S.mvpoly_poly_weighted_homog_le_lem_2 s)) ∧
      ∀ T, S.CoreArithmeticNs50 T → S'.CoreArithmeticNs50 (tensor_liouville_le_lem_2 ⊤ O le_top Unit T) :=
  ⟨S.coreArithmeticDef_68 hO (S.convex_measure_mem_lem_422 hO), S.toCoreArithmeticNs506.abs_eq_lem_424 hO.1 h₁ h₂, S.core_arithmetic_eq_lem_7484 hO (S.convex_measure_mem_lem_422 hO),
    fun _ hT => CoreArithmeticNs3906.CoreArithmeticNs50.coreArithmeticDef_68 hO hT⟩

end ConvexMeasureNs906
end PlacedTensorLiouville.MatrixLinearNs370
