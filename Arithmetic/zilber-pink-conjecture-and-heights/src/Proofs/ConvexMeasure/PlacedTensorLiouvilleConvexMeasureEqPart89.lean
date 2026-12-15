module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart88
import Proofs.ConvexMeasure.ConvexMeasureNs1274IntegrableAbsIntegralPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1274MatrixExists104Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart56
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart3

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
private theorem convex_measure_eq_lem_7456 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ).CoreArithmeticModelNs Q :=
  ⟨fun b => by cases b <;> simpa [WittSubspaceNs1120.mvpoly_poly_eq_lem_28], fun _ => ⟨true, fun _ => by simp [WittSubspaceNs1120.mvpoly_poly_eq_lem_28]⟩⟩

include r in
private theorem convex_measure_eq_of_matrix_lem_110 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ}
    (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) {x : κ → ConvexMeasureNs406 N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v (fun i => F (x i)) β = J ⟨v, x, β⟩ := by
  rw [← r.deg (⟨v, x, β⟩ : WittSubspaceNs1120 N ρ κ) ⟨hx, core_arithmetic_eq_lem_15176⟩, convex_measure_eq_lem_5310]

include r h in
private theorem convex_measure_eq_zero_lem_854 {x : ConvexMeasureNs406 N} (hx : Q x) : (F x).integrable_integral_eq_of_tendsto_lem = 0 := by
  have core_arithmetic_eq_lem_15176 : (WittSubspaceNs1120.prod_eq_lem_8 (fun _ : Unit => x) fun _ => 0).CoreArithmeticModelNs Q :=
    ⟨fun _ => hx, fun j => ⟨j, fun j' => by simp [WittSubspaceNs1120.prod_eq_lem_8]⟩⟩
  have e := h.witt_subspace_eq_of_mvpoly_poly_lem_350.diag (fun _ : Unit => x) (fun _ => 0) fun _ => hx
  rw [← r.deg _ core_arithmetic_eq_lem_15176, convex_measure_eq_lem_5310] at e
  simpa [WittSubspaceNs1120.prod_eq_lem_8, matrix_sum_eq_lem_192 r.mass] using e

include r hQ h
theorem convex_measure_eq_of_prime_lem_54 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂FilteredRingGrading.complex_analytic_eq_lem_698 (F x) (F x') := by
  have hm : (FilteredRingGrading.complex_analytic_eq_lem_698 (F x) (F x')).real Set.univ = 1 := by rw [FilteredRingGrading.measurable_eq_lem_174]; exact r.mass
  have i₂ := FilteredRingGrading.integrable_eq_lem_126 (F x) (F x')
  calc J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = diff_matrix_det_eq_lem (fun _ _ => 1) (fun b => if b = true then F x' else F x)
        (fun b => if b = true then ϑ else 0) := by
        rw [← r.deg _ (convex_measure_eq_lem_7456 hx hx' ϑ), convex_measure_eq_lem_5310]
        congr 1
        funext b
        cases b <;> rfl
    _ = ∫ p, (p.2 + ϑ + max (p.1 - p.2 - ϑ) 0) ∂FilteredRingGrading.complex_analytic_eq_lem_698 (F x) (F x') := by
        rw [integral_eq_lem_304 r.mass]
        refine integral_congr_ae (.of_forall fun p =>
          show max p.1 (p.2 + ϑ) = p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 from ?_)
        rw [← max_add_add_left]
        congr 1 <;> ring
    _ = _ := by
        have i₁ : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (FilteredRingGrading.complex_analytic_eq_lem_698 (F x) (F x')) :=
          i₂.add (integrable_const ϑ)
        have i₃ : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (FilteredRingGrading.complex_analytic_eq_lem_698 (F x) (F x')) :=
          ((((FilteredRingGrading.convex_measure_eq_lem_2558 _ _).sub (FilteredRingGrading.convex_measure_eq_lem_464 _ _)).integrable one_le_two).sub
            (integrable_const ϑ)).pos_part
        rw [integral_add i₁ i₃, integral_add i₂ (integrable_const ϑ), integral_const, hm,
          ← FilteredRingGrading.integrable_integral_eq_lem_28, convex_measure_eq_zero_lem_854 r h hx', one_smul, zero_add]

private theorem convex_measure_eq_lem_7112 {x : ConvexMeasureNs406 N} (hx : Q x) :
    (F x).schemes_curves_eq_lem_2 = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine ConvexMeasureNs1274.convex_measure_eq_of_integral_lem_4 fun ϑ => ?_
  have e := h.pair I x ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ϑ hx hQ.zero hI.combinatorics_graph_eq_lem_4736
  rw [convex_measure_eq_of_prime_lem_54 r hQ h hx hQ.zero, hI.sqrt_disjoint_sum_le_lem, r.zero, ConvexMeasureNs1274.integral_eq_lem_426] at e
  linarith

private theorem abelian_heights_eq_lem_1338 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (val_fld_2606 : 0 ≤ ϑ) :
    J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ = FilteredRingGrading.coeffAbsSumDef (F x) (F x') ϑ := by
  rw [convex_measure_eq_of_prime_lem_54 r hQ h hx hx', FilteredRingGrading.convex_measure_eq_lem_6880 _ _ _ val_fld_2606]
  ring
theorem convex_measure_eq_lem_6322 {x : ConvexMeasureNs406 N} (hx : Q x) (b : ℝ) : ConvexMeasureNs826.matrixLinearDef_900 ((F x).step b) = IsAbsLePred54 x.norm b := by
  rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← FilteredRingGrading.convex_measure_eq_lem_1800, convex_measure_eq_lem_7112 r hQ h hx, ConvexMeasureNs1274.convex_measure_ne_zero_lem_102]
theorem convex_measure_eq_zero_lem_506 {x : ConvexMeasureNs406 N} (hx : Q x) (h0 : x ≠ ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (b : ℝ) : (F x).schemes_curves_eq_lem_2 {b} = 0 := by
  rw [convex_measure_eq_lem_7112 r hQ h hx]
  exact ConvexMeasureNs1274.convex_measure_eq_zero_lem_1060 (fun e => h0 ((hQ.plus hx).inf_place_abs_iff_lem.1 e)) b
theorem abs_le_lem_16 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ) + (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ) + (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ) + (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x ϑ) - ϑ))
      (fun ϑ => FilteredRingGrading.coeffAbsSumDef (F x) (F x') ϑ + FilteredRingGrading.coeffAbsSumDef (F x') (F x) ϑ) (Set.Ioi 0) := fun ϑ val_fld_2606 => by
    simp only [abelian_heights_eq_lem_1338 r hQ h hx hx' (le_of_lt val_fld_2606), abelian_heights_eq_lem_1338 r hQ h hx' hx (le_of_lt val_fld_2606)]
  have i₁ := FilteredRingGrading.integrable_eq_lem_38 (F x) (F x')
  have i₂ := FilteredRingGrading.integrable_eq_lem_38 (F x') (F x)
  refine ⟨(i₁.add i₂).congr_fun e.symm measurableSet_Ioi, ?_⟩
  have nn : 0 ≤ ∫ ϑ in Set.Ioi 0, (FilteredRingGrading.coeffAbsSumDef (F x) (F x') ϑ + FilteredRingGrading.coeffAbsSumDef (F x') (F x) ϑ) :=
    integral_nonneg fun _ => add_nonneg (integral_nonneg fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)
      (integral_nonneg fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)
  rw [setIntegral_congr_fun measurableSet_Ioi e, FilteredRingGrading.integral_eq_lem_128,
    Real.sq_sqrt (mul_nonneg zero_le_two nn)]
theorem core_arithmetic_le_lem_5320 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') : J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' 0) ≤ dist (F x) (F x') := by
  simp only [convex_measure_eq_of_prime_lem_54 r hQ h hx hx', zero_add, sub_zero, FilteredRingGrading.integral_eq_lem_412]
  exact FilteredRingGrading.integral_le_lem_114 (L := M.Sub Unit) r.mass _ _
theorem convex_measure_eq_lem_724 {I : Finset N} {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    dist (F x) (F x') = ConvexMeasureNs406.integralDef_16 I x x' := by
  have sym : ConvexMeasureNs406.integralDef_16 I x' x = ConvexMeasureNs406.integralDef_16 I x x' := by
    simp only [ConvexMeasureNs406.integralDef_16, ← neg_sub (x.artinGaloisDef_40 I _), neg_sq]
  have e : Set.EqOn (fun ϑ => (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ) + (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x ϑ) - ϑ))
      (fun ϑ => integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ + integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ)
      (Set.Ioi 0) := fun ϑ _ => by
    simp only [h.pair I x x' ϑ hx hx' hc, h.pair I x' x ϑ hx' hx hc.symm, sym, add_sub_cancel_left]
  have d := (abs_le_lem_16 r hQ h hx hx').2
  rw [setIntegral_congr_fun measurableSet_Ioi e, ConvexMeasureNs1274.integral_eq_lem_470] at d
  exact (pow_left_inj₀ dist_nonneg (Real.sqrt_nonneg _) two_ne_zero).1 d
theorem integral_eq_lem_234 {x : ConvexMeasureNs406 N} (hx : Q x) : (F x).integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine ⟨convex_measure_eq_zero_lem_854 r h hx, ?_⟩
  rw [norm_integral_eq_of_measurable_lem, ← r.zero, convex_measure_eq_lem_724 r hQ h hx hQ.zero hI.combinatorics_graph_eq_lem_4736, hI.sqrt_disjoint_sum_le_lem]
theorem convex_measure_eq_lem_3224 {x : ConvexMeasureNs406 N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.tensorLiouvilleDef_6 ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have h_step_hyp_30254 : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hs : Q (x.tensorLiouvilleDef_6 ξ) := hQ.scale hx h_step_hyp_30254
  have s₁ : x.tensorLiouvilleDef_6 1 = x := funext fun t => by simp [ConvexMeasureNs406.tensorLiouvilleDef_6]
  have c := hI.combinatorics_graph_prop_lem_1300 h_step_hyp_30254 one_pos
  have d := hI.abs_eq_lem_1332 h_step_hyp_30254 one_pos
  rw [s₁] at c d
  refine ConvexMeasureNs1274.convex_measure_eq_of_abs_lem_14 ?_ ?_
  · rw [(integral_eq_lem_234 r hQ h hs).2, (integral_eq_lem_234 r hQ h hx).2, (hQ.plus hx).combinatorics_graph_eq_lem_6066 h_step_hyp_30254]
  · rw [convex_measure_eq_lem_724 r hQ h hs hx c, d, (integral_eq_lem_234 r hQ h hx).2]
theorem tendsto_eq_lem_80 {I : Type*} (l : Filter I) (Q' : ConvexMeasureNs406 N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
    (M' : I → ConvexMeasureNs826.{0} ℚ) (hM' : ∀ i, (M' i).mass_2 = 1) (F' : ∀ i, ConvexMeasureNs406 N → (M' i).F)
    (h0 : ∀ i, F' i ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ), s.CoreArithmeticModelNs Q' →
      Tendsto (fun i => convexMeasureDef_412 (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => ConvexMeasureNs826.matrixLinearDef_900 (M := M' i) (w.eval (convexMeasureDef_612 Q' (F' i)))) l
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (M := M) (w.eval (convexMeasureDef_612 Q' F)))) := by
  refine ConvexMeasureNs1716.tendsto_eq_lem_470 l M' (fun i => convexMeasureDef_612 Q' (F' i)) M (convexMeasureDef_612 Q' F) (fun v a => ?_) w
  refine ConvexMeasureNs1274.convex_measure_prop_of_matrix_tendsto_lem l M' hM' (fun i (c : {x // Q' x}) => F' i c.1) M r.mass
    (fun c => F c.1) (fun c => c.1 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (a₀ := ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, z⟩) rfl
    (fun i c (hc : c.1 = _) => show F' i c.1 = 0 by rw [hc, h0])
    (fun c (hc : c.1 = _) => show F c.1 = 0 by rw [hc, r.zero])
    (fun c hc b => convex_measure_eq_zero_lem_506 r hQ h (le _ c.2) hc b) (fun v a β core_arithmetic_eq_lem_15176 => ?_) v a
  have t := lim ⟨v, fun k => (a k).1, β⟩ ⟨fun k => (a k).2, core_arithmetic_eq_lem_15176⟩
  rw [← convex_measure_eq_of_matrix_lem_110 r core_arithmetic_eq_lem_15176 (fun k => le _ (a k).2) β] at t
  simpa only [convex_measure_eq_lem_5310] using t

private theorem convex_measure_prop_of_matrix_lem_28 {inf_place_fld_8 : Type} (x x' : inf_place_fld_8 → ConvexMeasureNs406 N) (hx : ∀ a, Q (x a))
    (hx' : ∀ a, Q (x' a)) {a₀ : inf_place_fld_8} (z : x a₀ = ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
    (z' : ∀ a, x a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 → x' a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → inf_place_fld_8)
      (β : κ → ℝ), IsMatrixMatrixExistsPred18 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (inf_place_fld_8 × ℝ)) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => (a i).elim ⊤ (convexMeasureDef_148 fun c => F (x' c))) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => (a i).elim ⊤ (convexMeasureDef_148 fun c => F (x c))) := by
  refine tendsto_nhds_unique tendsto_const_nhds (ConvexMeasureNs1274.convex_measure_prop_of_matrix_tendsto_lem (⊤ : Filter Unit)
    (fun _ => M) (fun _ => r.mass) (fun _ c => F (x' c)) M r.mass (fun c => F (x c))
    (fun c => x c = ConvexMeasureNs406.mvpoly_poly_eq_lem_20) z
    (fun _ c hc => show F (x' c) = 0 by rw [z' c hc, r.zero])
    (fun c hc => show F (x c) = 0 by rw [hc, r.zero])
    (fun c hc b => convex_measure_eq_zero_lem_506 r hQ h (hx c) hc b) (fun v a β core_arithmetic_eq_lem_15176 => ?_) v a)
  show Tendsto (fun _ => diff_matrix_det_eq_lem v (fun k => F (x' (a k))) β) ⊤ (𝓝 (diff_matrix_det_eq_lem v (fun k => F (x (a k))) β))
  rw [convex_measure_eq_of_matrix_lem_110 r core_arithmetic_eq_lem_15176 (fun k => hx' (a k)), convex_measure_eq_of_matrix_lem_110 r core_arithmetic_eq_lem_15176 (fun k => hx (a k)), e v a β core_arithmetic_eq_lem_15176]
  exact tendsto_const_nhds

theorem convex_measure_prop_of_matrix_lem_18 {inf_place_fld_8 : Type} (x x' : inf_place_fld_8 → ConvexMeasureNs406 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∧ x' a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (z' : ∀ a, x a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ↔ x' a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → inf_place_fld_8) (β : κ → ℝ),
      IsMatrixMatrixExistsPred18 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → inf_place_fld_8) (b : κ → ℝ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => (F (x' (a i))).step (b i)) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => (F (x (a i))).step (b i)) := by
  obtain ⟨a₀, h₀, -⟩ := z
  exact convex_measure_prop_of_matrix_lem_28 r hQ h x x' hx hx' h₀ (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem prod_eq_zero_of_coeff_lem : ∃ (M' : ConvexMeasureNs826.{0} ℚ) (F' : ConvexMeasureNs406 N → M'.F), CoreArithmeticNs42 Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.ConvexMeasureGenNs (convex_measure_le_lem_1932 Q F') ι = Set.univ := by
  classical
  let φ := ConvexMeasureNs826.matrix_linear_prop_lem_2170 (M.convexMeasureDef_748 (convex_measure_le_lem_1932 Q F)) (ConvexMeasureNs826.convex_measure_mem_lem_338 Unit)
  have mem : ∀ x, Q x → F x ∈ Set.range φ := fun x hx => by
    rw [ConvexMeasureNs826.abs_mem_lem_402]
    exact fun a => ConvexMeasureNs826.convex_measure_mem_lem_376 (.gen ⟨x, a, hx, rfl⟩)
  let F' : ConvexMeasureNs406 N → (M.gen (convex_measure_le_lem_1932 Q F)).F := fun x => if hx : Q x then (mem x hx).choose else 0
  have hF' : ∀ x, Q x → φ (F' x) = F x := fun x hx => by
    simpa only [F', hx, ↓reduceDIte] using (mem x hx).choose_spec
  refine ⟨_, F', ⟨ConvexMeasureNs826.convex_measure_mem_lem_338.mass_2.symm.trans r.mass, ?_, fun s hs => ?_⟩, fun ι _ => ?_⟩
  · refine (ConvexMeasureNs826.convex_measure_eq_lem_3730 _ _).injective (?_ : φ (F' ConvexMeasureNs406.mvpoly_poly_eq_lem_20) = φ 0)
    exact (hF' _ hQ.zero).trans (r.zero.trans (ConvexMeasureNs826.convex_measure_eq_zero_lem_734 _ _).symm)
  · rw [← r.deg s hs, convex_measure_eq_lem_5310, convex_measure_eq_lem_5310,
      ← ConvexMeasureNs1274.convex_measure_eq_of_matrix_lem_82 ConvexMeasureNs826.convex_measure_mem_lem_338 s.v (fun i => F' (s.x i)) s.β]
    exact congrArg (diff_matrix_det_eq_lem s.v · s.β) (funext fun i => hF' _ (hs.1 i))
  · refine Set.eq_univ_of_univ_subset ?_
    rw [← ConvexMeasureNs826.convex_measure_eq_lem_7020 (𝒰 := convex_measure_le_lem_1932 Q F) (ι := ι)]
    refine ConvexMeasureNs826.ConvexMeasureGenNs.mono fun U hU => ConvexMeasureNs826.convex_measure_mem_lem_376 (.gen ?_)
    obtain ⟨x, a, hx, e⟩ := hU
    refine ⟨x, a, hx, ConvexMeasureNs826.convex_measure_mem_lem_338.inj_exists_lem ?_⟩
    rw [e, ← hF' x hx, ConvexMeasureNs826.convex_measure_eq_lem_6416]
theorem convex_measure_eq_lem_5202 (gen : ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs (convex_measure_le_lem_1932 Q F) ι = Set.univ) :
    ∃ a : CoreArithmeticNs170.ConvexMeasureNs1594 (SchemesCurvesNs400 N) M.toCoreArithmeticNs170,
      (∀ g ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((a.hom g).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S) ∧
      ∀ (g : SchemesCurvesNs400 N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (SchemesCurvesNs400 N) ({x // Q x} × ℝ) :=
    { smul := fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have IsMatrixLinearLePred72 : Set.range (convexMeasureDef_612 Q F) = convex_measure_le_lem_1932 Q F := Set.ext fun U =>
    ⟨fun ⟨p, e⟩ => ⟨p.1.1, p.2, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨b, hb⟩ := ConvexMeasureNs826.convex_measure_eq_lem_5202 (G := SchemesCurvesNs400 N) M (convexMeasureDef_612 Q F)
      (fun ι _ => by rw [IsMatrixLinearLePred72]; exact gen ι) (by
    intro g ι κ _ _ a t
    rw [← ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_80, ← ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_80]
    exact (convex_measure_prop_of_matrix_lem_28 r hQ h (fun c : {x // Q x} => c.1) (fun c => c.1.move g.1)
      (fun c => c.2) (fun c => hQ.move c.2 g.2) (a₀ := ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, hQ.zero⟩) rfl
      (fun c (hc : c.1 = _) => show c.1.move g.1 = _ by rw [hc, ConvexMeasureNs406.combinatorics_graph_eq_lem_5764])
      (fun v a' β core_arithmetic_eq_lem_15176 => h.witt_subspace_eq_of_mvpoly_poly_lem_350.move ⟨v, fun i => (a' i).1, β⟩ g.1 ⟨fun i => (a' i).2, core_arithmetic_eq_lem_15176⟩ g.2)
      t a).symm)
  exact ⟨b.toConvexMeasureNs1594, b.matrixLinearDef_900, fun g x c hx => hb g (⟨x, hx⟩, c)⟩
end CoreArithmeticNs42

end PlacedTensorLiouville
