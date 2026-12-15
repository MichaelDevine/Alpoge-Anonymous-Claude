module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsEqZero
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart52

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section

variable {ι : Type} [Fintype ι] {Γ : ι → Type}

theorem artin_galois_eq_lem_10226 {h : ConvexMeasureReductionNs L} {Δ : ι → Type} (Z : ∀ j, towerBound → Γ j) (Z' : ∀ j, towerBound → Δ j)
    (hP : CombinatoricsGraphNs454 fun j => mvpoly_poly_eq_lem_28 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) (t : ι → ℝ≥0) :
    coreArithmeticDef_1216 h.W (fun j => mvpoly_poly_eq_lem_28 (Z j) (Z' j)) t = coreArithmeticDef_1216 h.W Z t ⊞₂ coreArithmeticDef_1216 h.W Z' t := by
  classical
  haveI := h.toExt.artin_galois_eq_lem_1964
  have hc := Ext.convex_measure_prop_lem_88 h.toExt
  let x : ∀ y : ι ⊕ ι, h.W.M.F := fun y => Sum.rec (motive := fun _ => h.W.M.F)
    (fun j => t j • IsMvpolyPolyIdealEqZeroPred12 h.W (Z j)) (fun j => t j • IsMvpolyPolyIdealEqZeroPred12 h.W (Z' j)) y
  have hx : ∀ y, ConvexMeasureConeNs14 (x y) ∧ ConvexMeasureConeNs2 (Sum.rec (motive := fun x => towerBound → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      exact ⟨hc.2.2 _ _ (convex_measure_eq_lem_858 (convex_measure_eq_lem_3392 (hi j).1)), (closed_abs_eq_lem_2 _).1.smul _ _ (convex_measure_eq_lem_6708 (hi j).1)⟩
    | inr j =>
      exact ⟨hc.2.2 _ _ (convex_measure_eq_lem_858 (convex_measure_eq_lem_3392 (hi j).2.1)), (closed_abs_eq_lem_2 _).1.smul _ _ (convex_measure_eq_lem_6708 (hi j).2.1)⟩
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (core_arithmetic_eq_lem_24282 hP hi) hx
  unfold coreArithmeticDef_1216
  have hb := h_step_hyp_13302.convex_measure_eq_lem_5844 (s := Finset.univ) (fun j _ => hmem (Sum.inl j)) (fun j _ => hmem (Sum.inr j))
  refine Eq.trans ?_ hb
  refine convex_measure_eq_lem_5068 fun j _ => ?_
  show t j • IsMvpolyPolyIdealEqZeroPred12 h.W (mvpoly_poly_eq_lem_28 (Z j) (Z' j)) = t j • IsMvpolyPolyIdealEqZeroPred12 h.W (Z j) ⊞₂ t j • IsMvpolyPolyIdealEqZeroPred12 h.W (Z' j)
  rw [(convex_measure_eq_zero_lem_1022 (hi j)).1, convex_measure_eq_lem_5054]

theorem artin_galois_prop_lem_1130 {h : ConvexMeasureReductionNs L} (Z : ∀ j, towerBound → Γ j) (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (t : ι → ℝ≥0) :
    CoreArithmeticNs3832 h (coreArithmeticDef_1216 h.W Z t) := by
  classical
  obtain ⟨g, I, hI, h_lin_indep_not_hyp⟩ := IsConvexMeasureExistsPred82.disjoint_exists_lem_48
  have matrix_linear_mem_of_ideal_lem_42 : g • coreArithmeticDef_1216 h.W Z t = coreArithmeticDef_1216 h.W (fun j => convex_measure_eq_lem_1760 g (Z j)) t := by
    unfold coreArithmeticDef_1216
    rw [abs_eq_lem_178]
    refine convex_measure_eq_lem_5068 fun j _ => ?_
    rw [convex_measure_eq_lem_360, convex_measure_eq_lem_5350 g (IsConvexMeasureExistsPred82.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : ConvexMeasureNs406 CombinatoricsGraphNs16) (J : Finset CombinatoricsGraphNs16), p.ConvexMeasureNs1992 J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      h.W.F p = (l.map fun j => t j • IsMvpolyPolyIdealEqZeroPred12 h.W (convex_measure_eq_lem_1760 g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ∅, ConvexMeasureNs406.combinatorics_graph_prop_lem_654, fun _ _ => Finset.disjoint_empty_left _, h.W.integral_ne_zero_lem_4⟩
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
        · rw [h.W.add _ _ _ _ mvpoly_poly_supp_mem_lem_114 hp hd, h.W.scale _ _ h0 ⟨I a, hon⟩, h_step_hyp_43114,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, h_step_hyp_43114⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have matrix_linear_eq_lem_8968 : p.CombinatoricsGraphNs34 := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, matrix_linear_eq_lem_8968.move (g⁻¹).2, ?_⟩
  rw [← convex_measure_eq_lem_3964 (W := h.W) g⁻¹ matrix_linear_eq_lem_8968, h_step_hyp_43114]
  have : coreArithmeticDef_1216 h.W (fun j => convex_measure_eq_lem_1760 g (Z j)) t =
      (Finset.univ.toList.map fun j => t j • IsMvpolyPolyIdealEqZeroPred12 h.W (convex_measure_eq_lem_1760 g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← matrix_linear_mem_of_ideal_lem_42, inv_smul_smul]

end

variable {h : ConvexMeasureReductionNs L}

end AnalyticZeroFree.Field.Quantitative
