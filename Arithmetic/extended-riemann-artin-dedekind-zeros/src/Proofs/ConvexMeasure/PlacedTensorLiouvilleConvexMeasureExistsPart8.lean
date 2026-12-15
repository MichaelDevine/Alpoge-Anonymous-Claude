module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrixEqPred24
import Proofs.ConvexMeasure.PlacedTensorLiouvilleValidConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart76
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart51

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

namespace ConvexMeasureNs1644
variable (P : ConvexMeasureNs1644) (W : ℕ → ConvexMeasureNs1854) (𝒰 : Ultrafilter ℕ)
theorem convex_measure_exists_lem_418 : ∃ J Δ, P.ConvexMeasureNs2198 W 𝒰 J Δ :=
  ⟨fun s => tendstoDef_26 𝒰 fun i => P.J (s.convexMeasureDef_724 (W i).MatrixLinearNs98), fun ℓ => fun s => tendstoDef_26 𝒰 fun i => P.Δ ℓ (s.convexMeasureDef_724 (W i).MatrixLinearNs98),
    fun s hs => ⟨(P.convex_measure_eq_lem_2364 P.model.sum_eq_lem_44 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.convex_measure_eq_lem_2364 (P.model.convex_measure_eq_of_prime_lem_4 hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem convex_measure_eq_lem_7242 (W : ConvexMeasureNs1854) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (P.F (W.MatrixLinearNs98 x)) (P.F (W.MatrixLinearNs98 x')) = W.schemes_curves_eq_lem_2 (FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.convex_measure_eq_lem_3624, W.convex_measure_eq_lem_3624]
  exact P.convex_measure_eq_lem_6124 (hI.convex_measure_eq_lem_60 Finset.subset_union_left) (hI'.convex_measure_eq_lem_60 Finset.subset_union_right)
    (c := fun c : W.s => (c : ℕ)) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) _

private theorem convex_measure_prop_lem_506 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (ϑ : ℝ) :
    (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ).CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 :=
  ⟨fun b => by cases b <;> simpa [WittSubspaceNs1120.mvpoly_poly_eq_lem_28], fun _ => ⟨true, fun _ => by simp [WittSubspaceNs1120.mvpoly_poly_eq_lem_28]⟩⟩

variable {W} in
private theorem matrix_linear_prop_of_matrix_lem_118 (hW : ConvexMeasureNs1854.ConvexMeasureNs1206 W) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂FilteredRingGrading.complex_analytic_eq_lem_698 (P.F ((W i).MatrixLinearNs98 x)) (P.F ((W i).MatrixLinearNs98 x'))) atTop
          (𝓝 (∫ z, f z ∂convexMeasureDef_62 p q r)) := by
  set μ := FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x')
  have h2 : MemLp id 2 μ := memLp_prod_iff.2 ⟨FilteredRingGrading.convex_measure_eq_lem_2558 _ _, FilteredRingGrading.convex_measure_eq_lem_464 _ _⟩
  have m1 : ∫ z, z.1 ∂μ = 0 := by
    rw [← (P.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 P.model hx).1, FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, ← FilteredRingGrading.convex_measure_eq_lem_5260 _ (P.F x'),
      integral_map (by fun_prop) (by fun_prop)]
  have log_sum_prod_exists_lem : ∫ z, z.2 ∂μ = 0 := by
    rw [← (P.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 P.model hx').1, FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, ← FilteredRingGrading.convex_measure_eq_lem_2862 (P.F x),
      integral_map (by fun_prop) (by fun_prop)]
  have core_arithmetic_le_lem_2850 := h2.integrable one_le_two
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ :=
    hW.cont_tendsto_le_of_integral_lem μ h2 (Prod.ext ((fst_integral core_arithmetic_le_lem_2850).trans m1) ((snd_integral core_arithmetic_le_lem_2850).trans log_sum_prod_exists_lem))
  refine ⟨p, q, r, ?_, fun f C hf hC => ?_⟩
  · have f1 := FilteredRingGrading.convex_measure_eq_lem_2558 (P.F x) (P.F x')
    have f2 := FilteredRingGrading.convex_measure_eq_lem_464 (P.F x) (P.F x')
    have e : ∫ z, (z.1 - z.2) ^ 2 ∂μ = ∫ z, z.1 ^ 2 ∂μ - 2 * ∫ z, z.1 * z.2 ∂μ + ∫ z, z.2 ^ 2 ∂μ := by
      simp_rw [sub_sq, mul_assoc]
      have A : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) μ := f1.integrable_sq
      have B : Integrable (fun z : ℝ × ℝ => 2 * (z.1 * z.2)) μ := (f1.integrable_mul f2).const_mul 2
      rw [integral_add (f := fun z => z.1 ^ 2 - 2 * (z.1 * z.2)) (A.sub B) f2.integrable_sq,
        integral_sub (f := fun z => z.1 ^ 2) A B, integral_const_mul]
    rw [FilteredRingGrading.integral_eq_lem_174, e, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.convex_measure_eq_lem_7242 _ hx hx', integral_eq_of_cont_lem_6 p q r hf] using lim f C hf hC

variable {P W 𝒰} {J : MatrixStruct66 CombinatoricsGraphNs16} {Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16} (hl : P.ConvexMeasureNs2198 W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : ConvexMeasureNs1854.ConvexMeasureNs1206 W)
include hl h𝒰 hW

private theorem ConvexMeasureNs2198.mvpoly_poly_eq_lem_28 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (ϑ : ℝ) :
    J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + integralDef_20 (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.matrix_linear_prop_of_matrix_lem_118 hW hx hx'
  have submodule_mem_lem_284 : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    have := mul_nonneg (abs_nonneg ϑ) (norm_nonneg z)
    have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
    have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
    exact max_le (by linarith [le_abs_self z.1, neg_abs_le z.2, neg_abs_le ϑ]) (by positivity)
  have t := (hl _ (convex_measure_prop_lem_506 hx hx' ϑ)).1
  simp only [ConvexMeasureNs1854.convex_measure_eq_lem_4898, P.rep.convex_measure_eq_of_prime_lem_54 convex_measure_eq_lem_7592 P.model ((W _).convex_measure_eq_lem_5908 hx) ((W _).convex_measure_eq_lem_5908 hx')] at t
  rw [← integral_eq_lem_142 hd]
  exact tendsto_nhds_unique t (((lim _ _ (by fun_prop) submodule_mem_lem_284).mono_left h𝒰).const_add ϑ)

theorem ConvexMeasureNs2198.convex_measure_eq_lem_1852 : IsModel ConvexMeasureNs406.CombinatoricsGraphNs34 J Δ := by
  have h_log_hyp_242 : ConvexMeasureValidNs 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  refine ⟨h_log_hyp_242.witt_subspace_eq_of_mvpoly_poly_lem_350 P.model.witt_subspace_eq_of_mvpoly_poly_lem_350, h_log_hyp_242.convex_measure_prop_of_prime_lem P.model.convex_measure_prop_of_prime_lem fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩,
    fun s i q hq hs hs' => h_log_hyp_242.eq hs' hs fun n => P.model.unit (s.convexMeasureDef_724 (W n).MatrixLinearNs98) i q hq
      ((W n).convex_measure_prop_lem_224 hs) ((W n).convex_measure_prop_lem_224 hs'),
    fun s ξ hξ hs => h_log_hyp_242.tensorLiouvilleDef_6 P.model s hξ hs, fun s hs => h_log_hyp_242.convex_eq_lem P.model s hs, fun I x x' ϑ hx hx' hc => ?_⟩
  rw [hl.mvpoly_poly_eq_lem_28 h𝒰 hW hx hx', P.rep.convex_measure_eq_lem_724 convex_measure_eq_lem_7592 P.model hx hx' hc]
variable {M : ConvexMeasureNs826.{0} ℚ} {F : ConvexMeasureNs406 CombinatoricsGraphNs16 → M.F} (r : CoreArithmeticNs42 ConvexMeasureNs406.CombinatoricsGraphNs34 J M F)
include r

private theorem ConvexMeasureNs2198.tendsto_eq_lem_80 {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 ℚ ({x : ConvexMeasureNs406 CombinatoricsGraphNs16 // x.CombinatoricsGraphNs34} × ℝ) ι) :
    Tendsto (fun i => ConvexMeasureNs826.matrixLinearDef_900 (M := P.M) (w.eval (convexMeasureDef_612 ConvexMeasureNs406.CombinatoricsGraphNs34 fun x => P.F ((W i).MatrixLinearNs98 x)))) 𝒰
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (M := M) (w.eval (convexMeasureDef_612 ConvexMeasureNs406.CombinatoricsGraphNs34 F)))) :=
  r.tendsto_eq_lem_80 convex_measure_eq_lem_7592 (hl.convex_measure_eq_lem_1852 h𝒰 hW) _ ConvexMeasureNs406.CombinatoricsGraphNs34 (fun _ h => h) convex_measure_eq_lem_7592.zero (fun _ => P.M)
    (fun _ => P.rep.mass) (fun i x => P.F ((W i).MatrixLinearNs98 x)) (fun i => by rw [(W i).mvpoly_poly_submodule_eq_zero_lem_2, P.rep.zero])
    (fun s hs => (hl s hs).1.congr fun i => (P.rep.deg _ ((W i).convex_measure_prop_lem_224 hs)).symm) w

private theorem ConvexMeasureNs2198.convex_measure_eq_lem_3596 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ FilteredRingGrading.complex_analytic_eq_lem_698 (F x) (F x') = convexMeasureDef_62 p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.matrix_linear_prop_of_matrix_lem_118 hW hx hx'
  refine ⟨p, q, s, hd, convex_measure_eq_of_cont_tendsto_lem (l := (𝒰 : Filter ℕ))
    (fun i => FilteredRingGrading.complex_analytic_eq_lem_698 (P.F ((W i).MatrixLinearNs98 x)) (P.F ((W i).MatrixLinearNs98 x'))) (fun a b => ?_)
    (fun f hf hb => (lim f 1 hf fun z => (hb z).trans (by linarith [norm_nonneg z])).mono_left h𝒰)⟩
  simp only [FilteredRingGrading.tendsto_eq_lem_66]
  exact hl.tendsto_eq_lem_80 h𝒰 hW r (.inf (.gen (⟨x, hx⟩, a)) (.gen (⟨x', hx'⟩, b)))

theorem ConvexMeasureNs2198.convex_measure_eq_lem_124 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, e⟩ := hl.convex_measure_eq_lem_3596 h𝒰 hW r hx hx'
  have := FilteredRingGrading.integral_eq_lem_174 (F x) (F x')
  rw [e, integral_eq_lem_18, ← hd] at this
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 this
theorem ConvexMeasureNs2198.mvpoly_poly_abs_eq_lem (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) : ∃ p q r, ∀ a b,
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((F x).step a ⊓ (F x').step b) = IsAbsLePred114 p q r a b := by
  obtain ⟨p, q, s, -, e⟩ := hl.convex_measure_eq_lem_3596 h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => (FilteredRingGrading.tendsto_eq_lem_66 (F x) (F x') a b).symm.trans (by rw [e, convex_measure_eq_lem_5330])⟩
theorem ConvexMeasureNs2198.sum_prod_mem_of_mvpoly_poly_lem : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := convex_measure_mem_lem_282 hS
  obtain ⟨w', rfl, hw'⟩ := convex_measure_mem_lem_282 hT
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ConvexMeasureNs1716.submodule_abs_exists_lem_40.{0} w w'
  have lim := hl.tendsto_eq_lem_80 h𝒰 hW r v
  simp only [core_arithmetic_eq_lem_15176] at lim
  refine tendsto_nhds_unique (lim.congr fun i => P.prod _ _ ((W i).disjoint_zmod_eq_lem_2 hd) _ _ (hw _ _ _ ?_) (hw' _ _ _ ?_))
    ((hl.tendsto_eq_lem_80 h𝒰 hW r w).mul (hl.tendsto_eq_lem_80 h𝒰 hW r w'))
  all_goals exact fun y a hy hyI => ⟨_, a, (W i).convex_measure_eq_lem_5908 hy, (W i).disjoint_eq_lem_48 hyI, rfl⟩

private theorem ConvexMeasureNs2198.witt_subspace_eq_of_matrix_zmod_lem {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) : norm_integral_eq_of_measurable_lem (F x) = norm_integral_eq_of_measurable_lem (P.F x) :=
  (r.integral_eq_lem_234 convex_measure_eq_lem_7592 (hl.convex_measure_eq_lem_1852 h𝒰 hW) hx).2.trans (P.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 P.model hx).2.symm

private theorem ConvexMeasureNs2198.convex_measure_eq_lem_7478 {y x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hy : y.CombinatoricsGraphNs34) (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have n := fun {z : ConvexMeasureNs406 CombinatoricsGraphNs16} (hz : z.CombinatoricsGraphNs34) => hl.witt_subspace_eq_of_matrix_zmod_lem h𝒰 hW r hz
  have h_step_hyp_16734 : ∀ {a b : ConvexMeasureNs406 CombinatoricsGraphNs16}, a.CombinatoricsGraphNs34 → b.CombinatoricsGraphNs34 → tensorLiouvilleDef_126 (F a) (F b) = tensorLiouvilleDef_126 (P.F a) (P.F b) := fun ha hb => by
    rw [tensorLiouvilleDef_126, tensorLiouvilleDef_126, n ha, n hb, hl.convex_measure_eq_lem_124 h𝒰 hW r ha hb]
  have nb : norm_integral_eq_of_measurable_lem (F x ⊞₂ F x') ^ 2 = norm_integral_eq_of_measurable_lem (P.F y) ^ 2 := by
    rw [convex_measure_le_lem_3988, h, convex_measure_le_lem_3988, n hx, n hx', h_step_hyp_16734 hx hx']
  have e1 : dist (P.F x ⊞₂ P.F x') (P.F x) = norm_integral_eq_of_measurable_lem (P.F x') := by rw [dist_comm, convex_measure_le_lem_3588]
  have e2 : dist (P.F x ⊞₂ P.F x') (P.F x') = norm_integral_eq_of_measurable_lem (P.F x) := by rw [convex_measure_eq_lem_5090, dist_comm, convex_measure_le_lem_3588]
  refine CoreArithmeticNs3666.convex_measure_eq_lem_7478 ((n hy).trans ((sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 nb).symm).le ?_
  rw [nb, h_step_hyp_16734 hy hx, h_step_hyp_16734 hy hx', h, tensorLiouvilleDef_126, tensorLiouvilleDef_126, e1, e2]
  linarith
theorem ConvexMeasureNs2198.add (I I' : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.convex_measure_eq_lem_7478 h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨_, hx⟩ ⟨_, hx'⟩ (P.add I I' x x' hx hx' hd)
theorem ConvexMeasureNs2198.lift (ϱ : ℝ≥0) (I : Finset CombinatoricsGraphNs16) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.ConvexMeasureNs1992 I) :
    F (x.lift ϱ I) = (ϱ • F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | h_lt_hyp_82
  · rw [NNReal.coe_zero, hx.val_eq_zero_of_mvpoly_poly_lem, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2438]
  have hT : (ConvexMeasureNs406.F (coreArithmeticDef_826 I)).CombinatoricsGraphNs34 := ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl⟩
  have e := P.lift ϱ I x hx
  rw [← P.rep.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 P.model hT h_lt_hyp_82] at e
  rw [← r.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 (hl.convex_measure_eq_lem_1852 h𝒰 hW) hT h_lt_hyp_82]
  exact hl.convex_measure_eq_lem_7478 h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ (convex_measure_eq_lem_7592.scale hT (by positivity)) ⟨I, hx⟩ e
theorem ConvexMeasureNs2198.convex_measure_eq_lem_3520 (ϱ : ℝ≥0) (I : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  rw [hl.convex_measure_eq_lem_124 h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩, hl.convex_measure_eq_lem_124 h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩,
    P.convex_measure_eq_lem_3520 ϱ I x x' hx hx']
end ConvexMeasureNs1644

end PlacedTensorLiouville
