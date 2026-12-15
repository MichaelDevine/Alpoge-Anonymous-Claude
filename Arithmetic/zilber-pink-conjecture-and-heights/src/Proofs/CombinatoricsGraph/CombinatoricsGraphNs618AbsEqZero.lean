module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic3990
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGaloisLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.CombinatoricsGraphNs616
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

section

variable {K : Type} [Field K] (W : ConvexMeasureNs210 K) {ι : Type} [Fintype ι] {Γ : ι → Type}

theorem abs_eq_zero_lem_470 : ConvexMeasureConeNs22 {x : W.M.F | x.integrable_integral_eq_of_tendsto_lem = 0} where
  zero := FilteredRingGrading.convex_measure_eq_zero_lem_854
  smul c x hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [FilteredRingGrading.integral_le_lem_12, hx, mul_zero]
  box x hx y hy := by
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx, hy, add_zero]

theorem card_le_lem_434 {Δ : ι → Type} (Z : ∀ j, towerBound → Γ j) (Z' : ∀ j, towerBound → Δ j) {φ : ℝ}
    (hφ : ∀ j, dist (IsMvpolyPolyIdealEqZeroPred12 W (Z j)) (IsMvpolyPolyIdealEqZeroPred12 W (Z' j)) ≤ φ) (t : ι → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ j, t j ≤ s₀) :
    dist (coreArithmeticDef_1216 W Z t) (coreArithmeticDef_1216 W Z' t) ≤ Fintype.card ι * s₀ * φ := by
  unfold coreArithmeticDef_1216
  refine (sum_le_lem_206 Finset.univ _ _).trans ?_
  have h_abs_hyp_36 : ∀ j, dist (t j • IsMvpolyPolyIdealEqZeroPred12 W (Z j)) (t j • IsMvpolyPolyIdealEqZeroPred12 W (Z' j)) ≤ s₀ * φ := by
    intro j
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have core_arithmetic_exists_lem_828 : 0 ≤ dist (IsMvpolyPolyIdealEqZeroPred12 W (Z j)) (IsMvpolyPolyIdealEqZeroPred12 W (Z' j)) := dist_nonneg
    have primeSpectrumIdealPrimeDef : (t j : ℝ) ≤ s₀ := by exact_mod_cast hs j
    have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t j := (t j).2
    nlinarith [hφ j]
  calc ∑ j ∈ Finset.univ, dist (t j • IsMvpolyPolyIdealEqZeroPred12 W (Z j)) (t j • IsMvpolyPolyIdealEqZeroPred12 W (Z' j))
      ≤ ∑ j ∈ Finset.univ, ((s₀ : ℝ) * φ) := Finset.sum_le_sum fun j _ => h_abs_hyp_36 j
    _ = Fintype.card ι * s₀ * φ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem artin_galois_eq_lem_10226 {A : MatrixLinearNs110} {Δ : ι → Type} (Z : ∀ j, towerBound → Γ j) (Z' : ∀ j, towerBound → Δ j)
    (hP : CombinatoricsGraphNs454 fun j => mvpoly_poly_eq_lem_28 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) (t : ι → ℝ≥0) :
    coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun j => mvpoly_poly_eq_lem_28 (Z j) (Z' j)) t = coreArithmeticDef_1216 A.toConvexMeasureNs210 Z t ⊞₂ coreArithmeticDef_1216 A.toConvexMeasureNs210 Z' t := by
  classical
  let x : ∀ y : ι ⊕ ι, A.M.F := fun y => Sum.rec (motive := fun _ => A.M.F)
    (fun j => t j • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (Z j)) (fun j => t j • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (Z' j)) y
  have hx : ∀ y, ConvexMeasureConeNs14 (x y) ∧ ConvexMeasureConeNs2 (Sum.rec (motive := fun x => towerBound → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      refine ⟨convex_measure_eq_lem_3976 ?_, (closed_abs_eq_lem_2 _).1.smul _ _ (convex_measure_eq_lem_6708 (hi j).1)⟩
      rw [FilteredRingGrading.integral_le_lem_12, show FilteredRingGrading.integrable_integral_eq_of_tendsto_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (Z j)) = 0 from
        (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (hi j).1)).1, mul_zero]
    | inr j =>
      refine ⟨convex_measure_eq_lem_3976 ?_, (closed_abs_eq_lem_2 _).1.smul _ _ (convex_measure_eq_lem_6708 (hi j).2.1)⟩
      rw [FilteredRingGrading.integral_le_lem_12, show FilteredRingGrading.integrable_integral_eq_of_tendsto_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (Z' j)) = 0 from
        (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (hi j).2.1)).1, mul_zero]
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (core_arithmetic_eq_lem_24282 hP hi) hx
  unfold coreArithmeticDef_1216
  have hb := h_step_hyp_13302.convex_measure_eq_lem_5844 (s := Finset.univ) (fun j _ => hmem (Sum.inl j)) (fun j _ => hmem (Sum.inr j))
  refine Eq.trans ?_ hb
  refine convex_measure_eq_lem_5068 fun j _ => ?_
  show t j • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (Z j) (Z' j)) =
    t j • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (Z j) ⊞₂ t j • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (Z' j)
  rw [(convex_measure_eq_zero_lem_1022 (hi j)).1, convex_measure_eq_lem_5054]

theorem artin_galois_prop_lem_1130 {A : MatrixLinearNs110} (Z : ∀ j, towerBound → Γ j) (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (t : ι → ℝ≥0) :
    CoreArithmeticNs3832 A (coreArithmeticDef_1216 A.toConvexMeasureNs210 Z t) := by
  classical
  obtain ⟨g, I, hI, h_lin_indep_not_hyp⟩ := IsConvexMeasureExistsPred82.disjoint_exists_lem_48
  have matrix_linear_mem_of_ideal_lem_42 : g • coreArithmeticDef_1216 A.toConvexMeasureNs210 Z t = coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun j => convex_measure_eq_lem_1760 g (Z j)) t := by
    unfold coreArithmeticDef_1216
    rw [abs_eq_lem_178]
    refine convex_measure_eq_lem_5068 fun j _ => ?_
    rw [convex_measure_eq_lem_360, convex_measure_eq_lem_5350 g (IsConvexMeasureExistsPred82.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : ConvexMeasureNs406 CombinatoricsGraphNs16) (J : Finset CombinatoricsGraphNs16), p.ConvexMeasureNs1992 J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      A.F p = (l.map fun j => t j • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ∅, ConvexMeasureNs406.combinatorics_graph_prop_lem_654, fun _ _ => Finset.disjoint_empty_left _, A.toConvexMeasureNs210.integral_ne_zero_lem_4⟩
    | cons a l ih =>
      intro hnd
      obtain ⟨p, J, hp, matrix_eq_zero_lem_168, h_step_hyp_43114⟩ := ih (List.nodup_cons.1 hnd).2
      have ha : a ∉ l := (List.nodup_cons.1 hnd).1
      have hJ' : ∀ j, j ∉ a :: l → Disjoint J (I j) := fun j hj => matrix_eq_zero_lem_168 j fun h => hj (List.mem_cons_of_mem _ h)
      by_cases h0 : t a = 0
      · refine ⟨p, J, hp, hJ', ?_⟩
        rw [List.map_cons, List.foldr_cons, h0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2438, h_step_hyp_43114]
      · have hon : (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g (Z a)))).ConvexMeasureNs1992 (I a) :=
          ConvexMeasureNs406.convex_measure_eq_lem_6660 ((convex_measure_iff_lem_274).1 (h_lin_indep_not_hyp a))
        have h_lt_hyp_462 : (0 : ℝ) < t a := lt_of_le_of_ne (t a).2 (fun h => h0 (NNReal.coe_eq_zero.1 h.symm))
        have mvpoly_poly_supp_mem_lem_114 := hon.tensorLiouvilleDef_6 h_lt_hyp_462
        have hd : Disjoint (I a) J := (matrix_eq_zero_lem_168 a ha).symm
        refine ⟨((ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g (Z a)))).tensorLiouvilleDef_6 (t a)).add p, I a ∪ J, mvpoly_poly_supp_mem_lem_114.add hp hd, ?_, ?_⟩
        · intro j hj
          have h_ne_hyp_46 : a ≠ j := fun h => hj (h ▸ List.mem_cons_self)
          exact Finset.disjoint_union_left.2 ⟨hI h_ne_hyp_46, hJ' j hj⟩
        · rw [A.toConvexMeasureNs210.add _ _ _ _ mvpoly_poly_supp_mem_lem_114 hp hd, A.toConvexMeasureNs210.scale _ _ h0 ⟨I a, hon⟩, h_step_hyp_43114,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, h_step_hyp_43114⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have matrix_linear_eq_lem_8968 : p.CombinatoricsGraphNs34 := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, matrix_linear_eq_lem_8968.move (g⁻¹).2, ?_⟩
  rw [← convex_measure_eq_lem_3964 (W := A.toConvexMeasureNs210) g⁻¹ matrix_linear_eq_lem_8968, h_step_hyp_43114]
  have : coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun j => convex_measure_eq_lem_1760 g (Z j)) t =
      (Finset.univ.toList.map fun j => t j • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← matrix_linear_mem_of_ideal_lem_42, inv_smul_smul]

end

variable {A : MatrixLinearNs110}

end AnalyticZeroFree.CombinatoricsGraphNs616
