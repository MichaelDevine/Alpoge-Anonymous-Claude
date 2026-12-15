module

public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs864
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 MatrixLinearNs370.ConvexMeasureNs878
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l η' l' : ℝ} {D : ConvexMeasureNs90 W} {G : ConvexMeasureNs1340 W j}
variable {h_step_hyp_14298 h_step_hyp_30060 : ℝ → ℝ≥0} {S : Set ℝ}

theorem convex_measure_eq_lem_1990 (hb : ConvexMeasureNs684 p η' l' h_step_hyp_14298 h_step_hyp_30060) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l')
    (hA : coreArithmeticDef_804 η' l' ⊆ S) (i : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    IsConvexMeasureEqZeroPred18 η l j (primeCardDef p l') (S.indicator h_step_hyp_14298) i μ - matrixLinearDef_20 η' l' =
        IsConvexMeasureEqZeroPred18 η l j (PolynomialRingsNs1156 η' l') (IsSuppAbsLePred η' l') i μ ∧
      IsConvexMeasureEqZeroPred18 η l j (primeCardDef p l') (S.indicator h_step_hyp_30060) i μ - matrixLinearDef_20 η' l' =
        IsConvexMeasureEqZeroPred18 η l j (PolynomialRingsNs1156 η' l') 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have hθ : S.indicator h_step_hyp_14298 μ - matrixLinearDef_20 η' l' = IsSuppAbsLePred η' l' μ := by
    by_cases hw : μ ∈ coreArithmeticDef_804 η' l'
    · rw [Set.indicator_of_mem (hA hw), hp]
    · have z : IsSuppAbsLePred η' l' μ = 0 := by simpa [hw] using (h'.convex_measure_le_lem_36 μ).2
      rw [z] at hp ⊢
      exact tsub_eq_zero_of_le ((Set.indicator_le_self S h_step_hyp_14298 μ).trans (tsub_eq_zero_iff_le.1 hp))
  have h_step_hyp_27092 : S.indicator h_step_hyp_30060 μ - matrixLinearDef_20 η' l' = 0 :=
    tsub_eq_zero_of_le ((Set.indicator_le_self S h_step_hyp_30060 μ).trans hm)
  rw [prime_eq_lem_186 h']
  by_cases hw : μ ∈ coreArithmeticDef_804 η l <;> rcases lt_or_ge i j with lt | lt <;> by_cases mvpolyPolyAbsDef_78 : i = j <;>
    by_cases i0 : i = 0 <;> simp_all [IsConvexMeasureEqZeroPred18, convexMeasureDef_566, ite_apply, lt.not_gt]
variable [W.IsDense]
variable (D) in
theorem zmod_eq_of_measurable_lem_4 (hb : ConvexMeasureNs684 p η' l' h_step_hyp_14298 h_step_hyp_30060) (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) :
    c • zmodZmodDef_196 D η l j X Y ⊞₂
        zmodDef_230 D η l j (S.indicator fun _ => l'.toNNReal) (zmodDef_28 p) X Y (6 : ZMod p) =
      matrix_linear_le_lem_12 D η l j c (S.indicator h_step_hyp_14298) (mvpoly_poly_coeff_ne_zero_lem 1 6 X Y) ⊞₂ matrix_linear_le_lem_12 D η l j c (S.indicator h_step_hyp_30060) (mvpoly_poly_coeff_ne_zero_lem 1 2 X Y) := by
  have hw : MeasurableSet (coreArithmeticDef_804 η l) := measurableSet_Ioo
  have h_eq_hyp_2792 := convex_measure_prop_of_zmod_lem_168 one_ne_zero 6 hE
  have h_step_hyp_25924 : mvpoly_poly_coeff_ne_zero_lem (-4) 1 Y (mvpoly_poly_coeff_ne_zero_lem 1 6 X Y) = mvpoly_poly_coeff_ne_zero_lem 1 2 X Y := funext fun ω => by
    simp only [mvpoly_poly_coeff_ne_zero_lem, Equiv.apply_symm_apply]
    congr 1
    module
  have h_step_hyp_62322 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_coeff_ne_zero_lem 1 6 X Y) (mvpoly_poly_coeff_ne_zero_lem 1 2 X Y)) :=
    core_arithmetic_eq_lem_4472 (h_step_hyp_25924 ▸ convex_measure_prop_of_zmod_lem_168 (neg_ne_zero.2 (zmod_ne_zero_lem_140 h)) 1 (core_arithmetic_eq_lem_4472 h_eq_hyp_2792))
  obtain ⟨core_arithmetic_mem_lem_1174, h_eq_hyp_9048, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_62322
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then convexMeasureDef_566 η l else 0
  have hω : ∀ i, ConvexMeasureNs1140 p (ω i) := fun i => by
    show ConvexMeasureNs1140 p (ite _ _ _)
    split_ifs
    exacts [convex_measure_eq_lem_6614 η l, ConvexMeasureNs1140.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, ConvexMeasureNs1140 p a → ∀ i, ConvexMeasureNs1140 p (if i = m then a else 0) :=
    fun ha i => by split_ifs; exacts [ha, ConvexMeasureNs1140.const 0]
  have V : zmodZmodDef_196 D η l j X Y =
      convexMeasureDef_818 D (j + 1) ω (mvpoly_poly_coeff_ne_zero_lem 1 6 X Y) ⊞₂ convexMeasureDef_818 D (j + 1) ω (mvpoly_poly_coeff_ne_zero_lem 1 2 X Y) := by
    obtain ⟨h_step_hyp_17554, h_step_hyp_18576, -⟩ := convex_measure_iff_lem_102.1 hE
    rw [zmodZmodDef_196, convexMeasureDef_670, convex_measure_lt_of_zmod_lem_18 j.le_succ (fun _ => convex_measure_eq_lem_6614 η l) h_step_hyp_17554,
      convex_measure_lt_of_zmod_lem_18 j.le_succ (fun _ => convex_measure_eq_lem_6614 η l) h_step_hyp_18576]
    refine (convex_measure_eq_of_zmod_lem_396 D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6).symm.trans ?_
    rw [convex_measure_eq_lem_5090, ← convex_measure_eq_of_zmod_lem_396 D hω hω (fun _ _ _ => le_rfl) (core_arithmetic_eq_lem_4472 h_eq_hyp_2792)
      (neg_ne_zero.2 (zmod_ne_zero_lem_140 h)) 1, h_step_hyp_25924, convex_measure_eq_lem_5090]
  have convex_measure_ne_zero_lem_166 : ∀ γ : ℝ → ℝ≥0, IsConvexMeasureEqZeroPred18 η l j c (S.indicator γ) = c • ω +
      ((fun i => if i = 0 then (S \ coreArithmeticDef_804 η l).indicator γ else 0) +
        fun i => if i = j then (S ∩ coreArithmeticDef_804 η l).indicator γ else 0) := fun γ => by
    funext i
    rw [IsConvexMeasureEqZeroPred18, add_assoc, (convex_measure_eq_lem_7542 S γ).1, (convex_measure_eq_lem_7542 S γ).2]
    simp [ω]
  have q₁ := hb.hp.convex_measure_prop_of_measurable_lem_4 (hS.diff hw)
  have q₂ := hb.hm.convex_measure_prop_of_measurable_lem_4 (hS.diff hw)
  have q₃ := hb.hp.convex_measure_prop_of_measurable_lem_4 (hS.inter hw)
  have h_step_hyp_62198 := hb.hm.convex_measure_prop_of_measurable_lem_4 (hS.inter hw)
  have hc : ∀ i, ConvexMeasureNs1140 p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, ConvexMeasureNs1140 p (γ i)) → (∀ i, ConvexMeasureNs1140 p (δ i)) →
      ∀ i, ConvexMeasureNs1140 p ((γ + δ) i) := fun hγ hδ i => (hγ i).add (hδ i)
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, convex_measure_ne_zero_lem_166, convex_measure_ne_zero_lem_166,
    (convex_measure_eq_lem_4204 D hc hc (add (one q₁) (one q₃)) (add (one q₂) (one h_step_hyp_62198)) h_step_hyp_62322).1,
    (convex_measure_eq_lem_4204 D (one q₁) (one q₂) (one q₃) (one h_step_hyp_62198) h_step_hyp_62322).1, (sum_integral_mem_of_zmod_lem_6 hω hω c core_arithmetic_mem_lem_1174).2.1,
    (sum_integral_mem_of_zmod_lem_6 hω hω c h_eq_hyp_9048).2.1, ← convex_measure_eq_lem_5054, ← V, convex_measure_eq_lem_2018 D j.succ_pos _ core_arithmetic_mem_lem_1174,
    convex_measure_eq_lem_2018 D j.succ_pos _ h_eq_hyp_9048, convex_measure_eq_lem_2018 D j.lt_succ_self _ core_arithmetic_mem_lem_1174,
    convex_measure_eq_lem_2018 D j.lt_succ_self _ h_eq_hyp_9048, zmodDef_230, (convex_measure_eq_lem_7542 _ _).1,
    (convex_measure_eq_lem_7542 _ _).2, hb.zmod_eq_of_measurable_lem_2 D (hS.diff hw) (combinatorics_graph_subset_lem_4 hE j.succ_pos),
    hb.zmod_eq_of_measurable_lem_2 D (hS.inter hw) (combinatorics_graph_subset_lem_4 hE j.lt_succ_self), convex_measure_eq_of_zmod_lem_366 _ _ _ _ j.succ_pos,
    convex_measure_eq_of_zmod_lem_366 _ _ _ _ j.succ_pos, convex_measure_eq_of_zmod_lem_366 _ _ _ _ j.lt_succ_self, convex_measure_eq_of_zmod_lem_366 _ _ _ _ j.lt_succ_self]
  rfl
variable {O : ConvexMeasureNs1798 D η l G} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem polynomial_rings_mem_of_has_deriv_deriv_lem (hb : ConvexMeasureNs684 p η' l' h_step_hyp_14298 h_step_hyp_30060) (hS : MeasurableSet S) {x : ConvexMeasureNs1340 W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : MatrixLinearNs806 p j} (hg : Base g) :
    CoreArithmeticNs2430 O (primeCardDef p l') (S.indicator h_step_hyp_14298) (S.indicator h_step_hyp_30060) (zmodDef_6 p (zmodDef_28 p)
      (convexMeasureDef_462 x (fun E => l'.toNNReal • G.up (j + 1) E) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)))
        (6 : ZMod p)) := by
  have hE := matrix_linear_eq_lem_14012 g zero_ne_one
  have ny := core_arithmetic_eq_lem_6528 (O.convex_measure_prop_lem_1486 h hG).convex_measure_eq_lem_1910 l'.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)))
      (convexMeasureDef_462 x (fun E => l'.toNNReal • G.up (j + 1) E) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) v) := fun v =>
    (convex_measure_prop_lem_528 hx.convex_measure_eq_lem_1910.eqv ny.eqv (matrix_linear_prop_of_zmod_lem_22 hE v).1).mono (matrix_linear_prop_of_zmod_lem_22 hE v).2.1
  refine ⟨((card_abs_zmod_mem_lem _).fib _ _ _ fun v _ => fix v).mono hg.convex_measure_eq_lem_7476, matrix_linear_mem_lem_2004 h hG hg.sp ?_, ?_, ?_,
    ?_⟩
  · convert MatrixLinearNs606.convex_measure_eq_lem_120 h hG (zmodDef_28 p) (fun v _ => (hx.convex_measure_eq_lem_2030 h hG g v).1) (6 : ZMod p) using 1
    rw [matrix_linear_eq_lem_12558 zero_ne_one, primeCardDef, Finset.sum_const, smul_add, Finsupp.smul_single,
      Finsupp.smul_single]
    simp
  · rw [hx.card_eq_of_zmod_lem_22 h hG, hb.polynomial_rings_mem_of_has_deriv_deriv_lem _ _ _ _ (lin_indep_zmod_eq_lem_8 g zero_ne_one) S hS, hg.zmod_eq_lem_452, hg.zmod_eq_lem_1008,
      measurable_eq_lem_178 O h hG g zero_ne_one, matrix_linear_eq_of_submodule_zmod_lem h hG g 1 _ _ hg.sp, ← measurable_eq_lem_178 O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.convex_measure_eq_of_card_lem_6 h hG hE (zmodDef_28 p) (card_zmod_ne_lem_8 h).ge (zmod_ne_zero_lem_44 h)).1
    have n₂ := schemes_curves_eq_lem_1104 D (by linarith [h.val_fld_5902]) hE (matrix_det_eq_lem_96 h)
      (convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := primeCardDef p l') (hb.hp.convex_measure_prop_of_measurable_lem_4 hS))
      (convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := primeCardDef p l') (hb.hm.convex_measure_prop_of_measurable_lem_4 hS))
    have e := (convex_measure_eq_of_matrix_zmod_lem_4 (W := W) (convex_measure_eq_lem_430 hE) _ (matrix_det_eq_lem_96 h)).1
    rw [zmodDef_30, zmodDef_30, convex_measure_eq_lem_4176, convex_measure_eq_lem_4176, hg.schemes_curves_eq_zero_of_submodule_lem, hg.polynomial_rings_eq_lem_2424] at e
    rw [zmod_eq_of_measurable_lem_4 D hb h hS _ hE, zmodDef_30, convex_measure_eq_lem_4176] at n₁
    rw [hg.schemes_curves_eq_zero_of_submodule_lem, hg.polynomial_rings_eq_lem_2424] at n₂
    simp only [matrixZmodPrimeDef_2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zmod_eq_lem_246, zmod_eq_lem_748] at n₂
    rw [convexMeasureDef_122, e]
    exact convex_measure_eq_lem_3854 n₁ (convex_measure_eq_lem_5956 n₂)
  · obtain ⟨-, core_arithmetic_mem_lem_1174, iA⟩ := convex_measure_iff_lem_102.1 (matrix_linear_ne_lem_4 (p := p) (j := j))
    have i := iA.mono hg.convex_measure_eq_lem_7476 fun _ _ e => e
    obtain ⟨h_step_hyp_17554, -, iX⟩ := convex_measure_iff_lem_102.1 ((convex_measure_iff_lem_102.2 ⟨hE, core_arithmetic_mem_lem_1174, i⟩).comp
      (convex_measure_eq_lem_4216 (Equiv.prodAssoc _ _ _)) :
        MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) (zmodDef_278 p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := combinatorics_graph_eq_lem_4516 h_step_hyp_17554 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, artinGaloisDef_1418 (matrix_linear_exists_lem g 0) (τ.1.symm ω) = artinGaloisDef_1418 (matrix_linear_exists_lem g 0) ω + zmodDef_278 p j 2 ω := congrFun t₁
    have artinGaloisDef_682 : ∀ ω, artinGaloisDef_1418 (matrix_linear_exists_lem g 1) (τ.1.symm ω) = artinGaloisDef_1418 (matrix_linear_exists_lem g 1) ω := fun ω =>
      congrArg Prod.fst (congrFun t₂ ω)
    have artinGaloisDef_970 : convex_measure_eq_lem_1760 τ (zmodDef_278 p j 2) = zmodDef_278 p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, artinGaloisDef_970, ?_⟩
    · rw [hg.zmod_eq_lem_146]; funext ω; simp only [Function.comp_apply, tX, artinGaloisDef_682]; ring
    · rw [hg.zmod_eq_lem_1090]; funext ω; simp only [Function.comp_apply, tX, artinGaloisDef_682]; ring
    rw [convex_measure_eq_lem_5090, primeCardDef, ← card_eq_of_zmod_lem_28 core_arithmetic_mem_lem_1174 i.symm _ _ fun v _ => fix v]
    refine (abs_mem_lem_334 {τ}).fib _ _ _ (fun v core_arithmetic_eq_lem_15176 _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    obtain ⟨h_step_hyp_62058, fL, -⟩ := matrix_linear_prop_of_zmod_lem_22 hE (s : OnePoint (ZMod p))
    obtain ⟨h_step_hyp_2334, h_step_hyp_19500, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_62058
    have h_step_hyp_60490 : convex_measure_eq_lem_1760 τ (absZmodDef_14 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) (s : OnePoint (ZMod p))) =
        fun ω => absZmodDef_14 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) (s : OnePoint (ZMod p)) ω + zmodDef_278 p j 2 ω := by
      funext ω; simp only [absZmodDef_14, Function.comp_apply, tX, artinGaloisDef_682]; ring
    rw [e, Function.Embedding.coeFn_mk, convexMeasureDef_462, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, hx.convex_measure_eq_lem_1910.eqv τ _ h_step_hyp_2334, ny.eqv τ _ h_step_hyp_19500,
      smul_comm, convex_measure_eq_lem_5350 τ core_arithmetic_mem_lem_1174.1, artinGaloisDef_970, h_step_hyp_60490,
      show convex_measure_eq_lem_1760 τ (absZmodDef_26 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) (s : OnePoint (ZMod p))) = _ from funext artinGaloisDef_682,
      convex_measure_eq_lem_5090 (x _), convex_measure_eq_lem_5090 (x _)]
    exact matrix_linear_eq_lem_2750 hx.convex_measure_eq_lem_1910.eqv hx.le (convex_measure_iff_lem_102.2 ⟨h_step_hyp_62058, core_arithmetic_mem_lem_1174, i.mono fL fun _ _ e => e⟩)
      (ny.coreArithmeticDef_824 _ h_step_hyp_19500) (ny.eqv.polynomial_rings_exists_lem h_step_hyp_19500)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs864
