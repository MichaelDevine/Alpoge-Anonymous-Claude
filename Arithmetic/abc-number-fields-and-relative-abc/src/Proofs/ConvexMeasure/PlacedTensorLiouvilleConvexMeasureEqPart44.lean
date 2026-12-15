module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart43
import Proofs.ConvexMeasure.ConvexMeasureNs1274IntegrableAbsIntegral
import Proofs.ConvexMeasure.ConvexMeasureNs1274MatrixExists104
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart25
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableIntegralEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N]

namespace CoreArithmeticNs42
variable {Q : ConvexMeasureNs406 N → Prop} {J : MatrixStruct66 N} {Δ : ℕ → MatrixStruct66 N} {M : ConvexMeasureNs826.{0} ℚ} {F : ConvexMeasureNs406 N → M.F}
  (r : CoreArithmeticNs42 Q J M F) (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ)

omit [DecidableEq N] in
private theorem convex_measure_eq_lem_7456 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ).CoreArithmeticModelNs Q :=
  ⟨fun b => by cases b <;> assumption, fun _ => ⟨true, fun _ => rfl⟩⟩

include r in
private theorem convex_measure_eq_of_matrix_lem_110 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v)
    {x : κ → ConvexMeasureNs406 N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) : diff_matrix_det_eq_lem v (fun i => F (x i)) β = J ⟨v, x, β⟩ :=
  (convex_measure_eq_lem_5310 F ⟨v, x, β⟩).symm.trans (r.deg _ ⟨hx, core_arithmetic_eq_lem_15176⟩)

include r h in
private theorem convex_measure_eq_zero_lem_854 {x : ConvexMeasureNs406 N} (hx : Q x) : (F x).integrable_integral_eq_of_tendsto_lem = 0 := by
  have deg := r.convex_measure_eq_of_matrix_lem_110 (v := (1 : Matrix Unit Unit ℤ)) (fun j => ⟨j, fun _ => rfl⟩) (x := fun _ => x) (fun _ => hx) 0
  have diag := h.witt_subspace_eq_of_mvpoly_poly_lem_350.diag (fun _ : Unit => x) 0 fun _ => hx
  rw [matrix_sum_eq_lem_192 r.mass] at deg
  simpa using deg.trans diag

include r hQ h
theorem convex_measure_eq_of_prime_lem_54 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂FilteredRingGrading.complex_analytic_eq_lem_698 (F x) (F x') := by
  have snd := FilteredRingGrading.integrable_eq_lem_126 (F x) (F x')
  have IsMatrixLinearLtPred32 : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (FilteredRingGrading.complex_analytic_eq_lem_698 (F x) (F x')) := snd.add (integrable_const ϑ)
  have matrixLinearDef_792 : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (FilteredRingGrading.complex_analytic_eq_lem_698 (F x) (F x')) :=
    ConvexMeasureNs1162.integrable_measurable_integral_eq_lem ((FilteredRingGrading.integrable_eq_lem_210 (F x) (F x')).sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  have deg : J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ∫ p, max p.1 (p.2 + ϑ) ∂FilteredRingGrading.complex_analytic_eq_lem_698 (F x) (F x') := by
    rw [← r.deg _ (convex_measure_eq_lem_7456 hx hx' ϑ), convex_measure_eq_lem_5310, ← integral_eq_lem_304 r.mass]
    simp only [WittSubspaceNs1120.mvpoly_poly_eq_lem_28, apply_ite F]
  simp only [deg, split]
  rw [integral_add IsMatrixLinearLtPred32 matrixLinearDef_792, integral_add snd (integrable_const ϑ), ← FilteredRingGrading.integrable_integral_eq_lem_28, r.convex_measure_eq_zero_lem_854 h hx',
    integral_const, FilteredRingGrading.measurable_eq_lem_174, ConvexMeasureNs826.sum_mem_lem_2074, r.mass, one_smul, zero_add]

private theorem convex_measure_eq_lem_7112 {x : ConvexMeasureNs406 N} (hx : Q x) :
    (F x).schemes_curves_eq_lem_2 = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine ConvexMeasureNs1274.convex_measure_eq_of_integral_lem_4 fun ϑ => add_left_cancel (a := ϑ) ?_
  rw [← ConvexMeasureNs1274.integral_eq_lem_426, ← r.zero, ← r.convex_measure_eq_of_prime_lem_54 hQ h hx hQ.zero, h.pair I _ _ ϑ hx hQ.zero hI.combinatorics_graph_eq_lem_4736,
    hI.sqrt_disjoint_sum_le_lem]

theorem convex_measure_eq_lem_6322 {x : ConvexMeasureNs406 N} (hx : Q x) (b : ℝ) : ConvexMeasureNs826.matrixLinearDef_900 ((F x).step b) = IsAbsLePred54 x.norm b := by
  rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← FilteredRingGrading.convex_measure_eq_lem_1800, r.convex_measure_eq_lem_7112 hQ h hx, ConvexMeasureNs1274.convex_measure_ne_zero_lem_102]
theorem convex_measure_eq_zero_lem_506 {x : ConvexMeasureNs406 N} (hx : Q x) (h0 : x ≠ ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (b : ℝ) : (F x).schemes_curves_eq_lem_2 {b} = 0 := by
  rw [r.convex_measure_eq_lem_7112 hQ h hx, ConvexMeasureNs1274.convex_measure_eq_zero_lem_1060 (mt (hQ.plus hx).inf_place_abs_iff_lem.1 h0)]

private theorem abelian_heights_eq_lem_1338 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (val_fld_2606 : 0 ≤ ϑ) :
    J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ = FilteredRingGrading.coeffAbsSumDef (F x) (F x') ϑ := by
  rw [r.convex_measure_eq_of_prime_lem_54 hQ h hx hx', FilteredRingGrading.convex_measure_eq_lem_6880 _ _ _ val_fld_2606, add_sub_cancel_left]

theorem abs_le_lem_16 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ) + (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ) + (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => FilteredRingGrading.coeffAbsSumDef (F x) (F x') ϑ + FilteredRingGrading.coeffAbsSumDef (F x') (F x) ϑ)
      (fun ϑ => (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ) + (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x ϑ) - ϑ)) (Set.Ioi 0) := fun ϑ val_fld_2606 => by
    simp only [r.abelian_heights_eq_lem_1338 hQ h hx hx' (le_of_lt val_fld_2606), r.abelian_heights_eq_lem_1338 hQ h hx' hx (le_of_lt val_fld_2606)]
  refine ⟨((FilteredRingGrading.integrable_eq_lem_38 _ _).add (FilteredRingGrading.integrable_eq_lem_38 _ _)).congr_fun e measurableSet_Ioi, ?_⟩
  have pos : ∀ (y y' : M.F) ϑ, 0 ≤ FilteredRingGrading.coeffAbsSumDef y y' ϑ := fun _ _ _ => integral_nonneg fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _
  rw [← setIntegral_congr_fun measurableSet_Ioi e, FilteredRingGrading.integral_eq_lem_128,
    Real.sq_sqrt (mul_nonneg two_pos.le (integral_nonneg fun _ => add_nonneg (pos ..) (pos ..)))]
theorem core_arithmetic_le_lem_5320 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') : J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' 0) ≤ dist (F x) (F x') := by
  have e := r.abelian_heights_eq_lem_1338 hQ h hx hx' le_rfl
  simp only [sub_zero, FilteredRingGrading.coeffAbsSumDef] at e
  exact e.trans_le (FilteredRingGrading.integral_le_lem_114 (L := M.Sub Unit) r.mass _ _)
theorem convex_measure_eq_lem_724 {I : Finset N} {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    dist (F x) (F x') = ConvexMeasureNs406.integralDef_16 I x x' := by
  have comm : ConvexMeasureNs406.integralDef_16 I x' x = ConvexMeasureNs406.integralDef_16 I x x' := by
    simp only [ConvexMeasureNs406.integralDef_16, sub_sq_comm (x.artinGaloisDef_40 I _)]
  have sq := (r.abs_le_lem_16 hQ h hx hx').2
  simp only [h.pair I _ _ _ hx hx' hc, h.pair I _ _ _ hx' hx hc.symm, add_sub_cancel_left, comm,
    ConvexMeasureNs1274.integral_eq_lem_470] at sq
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 sq
theorem integral_eq_lem_234 {x : ConvexMeasureNs406 N} (hx : Q x) : (F x).integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨r.convex_measure_eq_zero_lem_854 h hx, by rw [norm_integral_eq_of_measurable_lem, ← r.zero, r.convex_measure_eq_lem_724 hQ h hx hQ.zero hI.combinatorics_graph_eq_lem_4736, hI.sqrt_disjoint_sum_le_lem]⟩
theorem convex_measure_eq_lem_3224 {x : ConvexMeasureNs406 N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.tensorLiouvilleDef_6 ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.combinatorics_graph_prop_lem_1300 pos one_pos
  have IsMatrixLePred24 := hI.abs_eq_lem_1332 pos one_pos
  rw [ConvexMeasureNs406.convex_measure_eq_lem_7410] at chain IsMatrixLePred24
  refine ConvexMeasureNs1274.convex_measure_eq_of_abs_lem_14 ?_ ?_
  · rw [(r.integral_eq_lem_234 hQ h (hQ.scale hx pos)).2, (r.integral_eq_lem_234 hQ h hx).2, (hQ.plus hx).combinatorics_graph_eq_lem_6066 pos]
  · rw [r.convex_measure_eq_lem_724 hQ h (hQ.scale hx pos) hx chain, IsMatrixLePred24, (r.integral_eq_lem_234 hQ h hx).2]
theorem tendsto_eq_lem_80 {I : Type*} (l : Filter I) (Q' : ConvexMeasureNs406 N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
    (M' : I → ConvexMeasureNs826.{0} ℚ) (hM' : ∀ i, (M' i).mass_2 = 1) (F' : ∀ i, ConvexMeasureNs406 N → (M' i).F)
    (h0 : ∀ i, F' i ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ), s.CoreArithmeticModelNs Q' →
      Tendsto (fun i => convexMeasureDef_412 (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => ConvexMeasureNs826.matrixLinearDef_900 (M := M' i) (w.eval (convexMeasureDef_612 Q' (F' i)))) l
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (M := M) (w.eval (convexMeasureDef_612 Q' F)))) := by
  refine ConvexMeasureNs1716.tendsto_eq_lem_470 l M' _ M _ (fun v a => ?_) w
  refine ConvexMeasureNs1274.convex_measure_prop_of_matrix_tendsto_lem l M' hM' (fun i (x : {x // Q' x}) => F' i x.1) M r.mass (fun x => F x.1)
    (fun x => x.1 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (a₀ := ⟨_, z⟩) rfl (fun i x hx => by rw [hx, h0]) (fun x hx => by rw [hx, r.zero])
    (fun x hx => r.convex_measure_eq_zero_lem_506 hQ h (le _ x.2) hx) (fun v c β core_arithmetic_eq_lem_15176 => ?_) v a
  rw [r.convex_measure_eq_of_matrix_lem_110 core_arithmetic_eq_lem_15176 fun k => le _ (c k).2]
  simpa only [convex_measure_eq_lem_5310] using lim ⟨v, fun k => (c k).1, β⟩ ⟨fun k => (c k).2, core_arithmetic_eq_lem_15176⟩

private theorem convex_measure_prop_of_matrix_lem_28 {inf_place_fld_8 : Type} (x x' : inf_place_fld_8 → ConvexMeasureNs406 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    {a₀ : inf_place_fld_8} (z : x a₀ = ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (z' : ∀ a, x a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 → x' a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → inf_place_fld_8) (β : κ → ℝ),
      IsMatrixMatrixExistsPred18 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (inf_place_fld_8 × ℝ)) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => (a i).elim ⊤ (convexMeasureDef_148 fun c => F (x' c))) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => (a i).elim ⊤ (convexMeasureDef_148 fun c => F (x c))) := by
  refine tendsto_const_nhds_iff.1 (ConvexMeasureNs1274.convex_measure_prop_of_matrix_tendsto_lem (⊤ : Filter Unit) (fun _ => M) (fun _ => r.mass)
    (fun _ c => F (x' c)) M r.mass (fun c => F (x c)) (fun c => x c = ConvexMeasureNs406.mvpoly_poly_eq_lem_20) z
    (fun _ c hc => by rw [z' c hc, r.zero]) (fun c hc => by rw [hc, r.zero])
    (fun c hc => r.convex_measure_eq_zero_lem_506 hQ h (hx c) hc) (fun w c β hw => ?_) v a)
  rw [r.convex_measure_eq_of_matrix_lem_110 hw fun k => hx (c k), r.convex_measure_eq_of_matrix_lem_110 hw fun k => hx' (c k), e w c β hw]
  exact tendsto_const_nhds
theorem convex_measure_prop_of_matrix_lem_18 {inf_place_fld_8 : Type} (x x' : inf_place_fld_8 → ConvexMeasureNs406 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∧ x' a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (z' : ∀ a, x a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ↔ x' a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → inf_place_fld_8) (β : κ → ℝ),
      IsMatrixMatrixExistsPred18 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → inf_place_fld_8) (b : κ → ℝ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => (F (x' (a i))).step (b i)) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => (F (x (a i))).step (b i)) :=
  r.convex_measure_prop_of_matrix_lem_28 hQ h x x' hx hx' z.choose_spec.1 (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem prod_eq_zero_of_coeff_lem : ∃ (M' : ConvexMeasureNs826.{0} ℚ) (F' : ConvexMeasureNs406 N → M'.F), CoreArithmeticNs42 Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.ConvexMeasureGenNs (convex_measure_le_lem_1932 Q F') ι = Set.univ := by
  have polynomial_rings_prop_lem_2038 := ConvexMeasureNs826.convex_measure_mem_lem_338 (M := M) (𝒰 := convex_measure_le_lem_1932 Q F)
  have lift : ∀ x, ∃ y, Q x → ConvexMeasureNs826.matrix_linear_prop_lem_2170 (M.convexMeasureDef_748 (convex_measure_le_lem_1932 Q F)) (polynomial_rings_prop_lem_2038 Unit) y = F x := fun x => by
    by_cases hx : Q x
    · obtain ⟨y, hy⟩ := ConvexMeasureNs826.abs_mem_lem_402.ge fun a =>
        ConvexMeasureNs826.convex_measure_mem_lem_376 (𝒰 := convex_measure_le_lem_1932 Q F) (.gen ⟨x, a, hx, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hx' => (hx hx').elim⟩
  choose F' hF' using lift
  have step : ∀ x a, Q x → (M.convexMeasureDef_748 (convex_measure_le_lem_1932 Q F)).app Unit ((F' x).step a) = (F x).step a := fun x a hx => by
    rw [← hF' x hx, ConvexMeasureNs826.convex_measure_eq_lem_6416]
  refine ⟨M.gen (convex_measure_le_lem_1932 Q F), F', ⟨r.mass, (ConvexMeasureNs826.convex_measure_eq_lem_3730 _ (polynomial_rings_prop_lem_2038 Unit)).injective ?_, fun s hs => ?_⟩,
    fun ι _ => ?_⟩
  · rw [hF' _ hQ.zero, r.zero, ConvexMeasureNs826.convex_measure_eq_zero_lem_734]
  · rw [← r.deg s hs, convex_measure_eq_lem_5310, convex_measure_eq_lem_5310, ← ConvexMeasureNs1274.convex_measure_eq_of_matrix_lem_82 polynomial_rings_prop_lem_2038]
    simp only [fun i => hF' _ (hs.1 i)]
  · rw [← ConvexMeasureNs826.convex_measure_eq_lem_7020]
    congr 1
    ext U
    exact ⟨fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, e ▸ step x a hx⟩,
      fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, polynomial_rings_prop_lem_2038.inj_exists_lem (e.trans (step x a hx).symm)⟩⟩
theorem convex_measure_eq_lem_5202 (gen : ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs (convex_measure_le_lem_1932 Q F) ι = Set.univ) :
    ∃ a : CoreArithmeticNs170.ConvexMeasureNs1594 (SchemesCurvesNs400 N) M.toCoreArithmeticNs170,
      (∀ g ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((a.hom g).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S) ∧
      ∀ (g : SchemesCurvesNs400 N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (SchemesCurvesNs400 N) ({x // Q x} × ℝ) :=
    { smul g p := (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have range : Set.range (convexMeasureDef_612 Q F) = convex_measure_le_lem_1932 Q F :=
    Set.ext fun U => ⟨fun ⟨p, e⟩ => ⟨_, _, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨a, ha⟩ := M.convex_measure_eq_lem_5202 (G := SchemesCurvesNs400 N) (convexMeasureDef_612 Q F) (range ▸ gen) fun g _ _ _ _ c t => by
    rw [← ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_80, ← ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_80]
    exact (r.convex_measure_prop_of_matrix_lem_28 hQ h Subtype.val (fun x : {x // Q x} => x.1.move g.1) Subtype.property
      (fun x => hQ.move x.2 g.2) (a₀ := ⟨_, hQ.zero⟩) rfl (fun x hx => by rw [hx, ConvexMeasureNs406.combinatorics_graph_eq_lem_5764])
      (fun v c β core_arithmetic_eq_lem_15176 => h.witt_subspace_eq_of_mvpoly_poly_lem_350.move ⟨v, fun i => (c i).1, β⟩ g.1 ⟨fun i => (c i).2, core_arithmetic_eq_lem_15176⟩ g.2) t c).symm
  exact ⟨a.toConvexMeasureNs1594, a.matrixLinearDef_900, fun g x b hx => ha g (⟨x, hx⟩, b)⟩
end CoreArithmeticNs42

end PlacedTensorLiouville
