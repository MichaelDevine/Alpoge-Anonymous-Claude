import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace MatrixLinearChangeNs

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Hyperbolic (Space2 derivDef_8 derivDef_32 convexMeasureDef_898 derivDef_60 IsSuppSubsetPred4)

variable {n : ℕ}

theorem convex_measure_eq_lem_4202 {f g : Space2 n → ℂ} {y : Space2 n} (h : f =ᶠ[𝓝 y] g) (v : Space2 n) :
    derivDef_32 f y v = derivDef_32 g y v := by
  unfold Hyperbolic.derivDef_32; rw [h.fderiv_eq]

theorem deriv_eq_lem_776 {f g : Space2 n → ℂ} {y : Space2 n} (h : f =ᶠ[𝓝 y] g) (v : Space2 n) :
    derivDef_8 f y v = derivDef_8 g y v := by
  unfold Hyperbolic.derivDef_8; rw [h.fderiv_eq]

theorem deriv_eq_lem_782 {f g : Space2 n → ℂ} {y : Space2 n} (h : f =ᶠ[𝓝 y] g) :
    deriv_sum_eq_lem_42 f y = deriv_sum_eq_lem_42 g y := by
  funext j; exact convex_measure_eq_lem_4202 h _

theorem convex_measure_eq_lem_1952 {a b : Space2 n → Space2 n} {y : Space2 n} (h : a =ᶠ[𝓝 y] b) :
    sumDef_526 a y = sumDef_526 b y := by
  unfold sumDef_526
  exact Finset.sum_congr rfl fun j _ => deriv_eq_lem_776 (h.mono fun z hz => congrFun hz j) _

theorem mvpoly_poly_eq_zero_lem_132 (y : Space2 n) : deriv_sum_eq_lem_42 (fun _ : Space2 n => (0 : ℂ)) y = 0 := by
  funext j; simp [deriv_sum_eq_lem_42, Hyperbolic.derivDef_32]

theorem convex_measure_eq_zero_lem_170 (y : Space2 n) : sumDef_526 (fun _ : Space2 n => (0 : Space2 n)) y = 0 := by
  simp [sumDef_526, Hyperbolic.derivDef_8]

theorem convex_measure_eq_lem_7676 (hK : DiffSumStruct) {O : Set (Space2 n)} (hO : IsOpen O) {g : Space2 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (v : Space2 n) : ContDiffOn ℝ ∞ (fun z => derivDef_8 g z v) O :=
  fun y hy => ((hK.smooth n g y v (hg.contDiffAt (hO.mem_nhds hy))).1).contDiffWithinAt

theorem integrable_eq_lem_220 (hK : PolynomialRingsNs544) {O : Set (Space2 n)} (hO : IsOpen O) {g θ : Space2 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (hθ : IsSuppSubsetPred4 O θ) : IntegrableOn (fun y => g y * θ y) O := by
  have h := (hK.parts n O g θ 0 hO hg hθ).1
  exact (h.1.continuous.integrable_of_hasCompactSupport h.2.1).integrableOn

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {C : CoreArithmeticNs1474 Y n}

theorem convex_measure_mem_lem_104 (hG : C.ConvexMeasureStruct48) {O : Set (Space2 n)} {σ : Space2 n → Y} (hS : C.IsDiffOnDiffMemPred O σ)
    {ξ : Space2 n} (hξ : ξ ∈ O) :
    σ ξ ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2 ∧ C.p (σ ξ) = ξ ∧ C.sec (σ ξ) =ᶠ[𝓝 ξ] σ := by
  have hp : C.p (σ ξ) = ξ := hS.2.2.2 ξ hξ
  refine ⟨?_, hp, (hG.deriv_sum_eq_of_analytic_lem O σ hS).2 ξ hξ⟩
  show C.p (σ ξ) ∈ C.base
  rw [hp]; exact hS.2.1 hξ

theorem convex_measure_eq_lem_3006 (hG : C.ConvexMeasureStruct48) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} {K : Set (Space2 n)} (hf : C.IsCompactEqZeroPred K f) {x : Y} (hx : x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2)
    (hxK : C.p x ∉ K) : f ∘ C.sec x =ᶠ[𝓝 (C.p x)] fun _ => 0 := by
  filter_upwards [hG.prop_fld_126 x hx, hf.1.isClosed.isOpen_compl.mem_nhds hxK] with ξ h1 h2
  exact hf.2.2 _ h1.1 (by rw [h1.2.1]; exact h2)

omit [TopologicalSpace Y] in
theorem convex_measure_eq_lem_514 (hK : DiffSumStruct) {v : Y → Space2 n} (core_arithmetic_eq_lem_15176 : C.PolynomialRingsNs34 v) : C.Smooth2 v := by
  intro x hx
  obtain ⟨g, hg⟩ := core_arithmetic_eq_lem_15176 x hx
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (v ∘ C.sec x) =ᶠ[𝓝 (C.p x)] deriv_sum_eq_lem_42 g := hg.mono fun ξ h => h.2.symm
  have hgx : ContDiffAt ℝ ∞ g (C.p x) := hg.self_of_nhds.1
  refine ContDiffAt.congr_of_eventuallyEq ?_ matrix_linear_eq_of_mvpoly_poly_lem_12
  rw [contDiffAt_pi]
  intro j
  exact (hK.smooth n g (C.p x) (convexMeasureDef_898 j) hgx).2

theorem convex_measure_prop_lem_1680 (hK : ArtinGaloisNs206) (hG : C.ConvexMeasureStruct48) {v : Y → Space2 n} (core_arithmetic_eq_lem_15176 : C.PolynomialRingsNs34 v) :
    C.Closed2 v := by
  have hs := convex_measure_eq_lem_514 hK.first core_arithmetic_eq_lem_15176
  intro O σ hS θ hθ j k
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (v ∘ σ) O := (hG.smooth (Space2 n) v hs).2 O σ hS
  have h_eq_hyp_9468 : ∀ i, ContDiffOn ℝ ∞ (fun y => (v ∘ σ) y i) O := fun i => contDiffOn_pi.mp hc i
  have ht : ∀ w, IsSuppSubsetPred4 O (fun y => derivDef_32 θ y w) := fun w =>
    (hK.second.parts n O _ θ w hO (h_eq_hyp_9468 j) hθ).2.2.2.1
  have hint : ∀ i w, IntegrableOn (fun y => (v ∘ σ) y i * derivDef_32 θ y w) O := fun i w =>
    integrable_eq_lem_220 hK.second hO (h_eq_hyp_9468 i) (ht w)
  have PolynomialRingsNs244 : ∫ y in O, (v ∘ σ) y k * derivDef_32 θ y (convexMeasureDef_898 j) =
      -∫ y in O, derivDef_32 (fun z => (v ∘ σ) z k) y (convexMeasureDef_898 j) * θ y :=
    (hK.second.parts n O _ θ (convexMeasureDef_898 j) hO (h_eq_hyp_9468 k) hθ).2.2.2.2.2
  have BinaryPolynomial : ∫ y in O, (v ∘ σ) y j * derivDef_32 θ y (convexMeasureDef_898 k) =
      -∫ y in O, derivDef_32 (fun z => (v ∘ σ) z j) y (convexMeasureDef_898 k) * θ y :=
    (hK.second.parts n O _ θ (convexMeasureDef_898 k) hO (h_eq_hyp_9468 j) hθ).2.2.2.2.2
  have hsym : EqOn (fun y => derivDef_32 (fun z => (v ∘ σ) z k) y (convexMeasureDef_898 j) * θ y)
      (fun y => derivDef_32 (fun z => (v ∘ σ) z j) y (convexMeasureDef_898 k) * θ y) O := by
    intro ξ hξ
    obtain ⟨hd, hp, h_step_hyp_7254⟩ := convex_measure_mem_lem_104 hG hS hξ
    obtain ⟨g, hg⟩ := core_arithmetic_eq_lem_15176 _ hd
    rw [hp] at hg
    have e : ∀ i, (fun z => (v ∘ σ) z i) =ᶠ[𝓝 ξ] fun z => derivDef_32 g z (convexMeasureDef_898 i) := fun i =>
      (hg.and h_step_hyp_7254).mono fun z h => by
        show v (σ z) i = derivDef_32 g z (convexMeasureDef_898 i)
        rw [← h.2, ← h.1.2]; rfl
    have g2 : ContDiffAt ℝ 2 g ξ := hg.self_of_nhds.1.of_le (by simp)
    simp only
    rw [convex_measure_eq_lem_4202 (e k), convex_measure_eq_lem_4202 (e j), hK.second.symm n g ξ (convexMeasureDef_898 k) (convexMeasureDef_898 j) g2]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  rw [integral_sub (hint k _) (hint j _), PolynomialRingsNs244, BinaryPolynomial, setIntegral_congr_fun hO.measurableSet hsym]
  ring

theorem convex_measure_eq_lem_980 (hG : C.ConvexMeasureStruct48) {u : Y → ℂ} (hu : C.Smooth2 u) : C.PolynomialRingsNs34 (C.convexMeasureDef_422 u) := by
  intro x hx
  refine ⟨u ∘ C.sec x, ?_⟩
  filter_upwards [hG.prop_fld_126 x hx] with ξ h
  obtain ⟨hd, hp, hs⟩ := h
  have h1 := hu _ hd
  rw [hp] at h1
  have e : u ∘ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] u ∘ C.sec x := hs.fun_comp u
  refine ⟨h1.congr_of_eventuallyEq e.symm, ?_⟩
  unfold CoreArithmeticNs1474.convexMeasureDef_422; rw [hp]; exact (deriv_eq_lem_782 e).symm

theorem convex_measure_prop_lem_98 (hG : C.ConvexMeasureStruct48) {u : Y → ℂ} {K : Set (Space2 n)} (hu : C.IsCompactEqZeroPred K u) :
    C.IsCompactEqZeroPred K (C.convexMeasureDef_422 u) := by
  refine ⟨hu.1, hu.2.1, fun x hx hxK => ?_⟩
  unfold CoreArithmeticNs1474.convexMeasureDef_422
  rw [deriv_eq_lem_782 (convex_measure_eq_lem_3006 hG hu hx hxK), mvpoly_poly_eq_zero_lem_132]

theorem convex_measure_prop_lem_1238 (hK : DiffSumStruct) (hG : C.ConvexMeasureStruct48) {a : Y → Space2 n} (ha : C.Smooth2 a) :
    C.Smooth2 (C.val_iff_lem_160 a) := by
  intro x hx
  have e : C.val_iff_lem_160 a ∘ C.sec x =ᶠ[𝓝 (C.p x)] sumDef_526 (a ∘ C.sec x) := by
    filter_upwards [hG.prop_fld_126 x hx] with ξ h
    show C.val_iff_lem_160 a (C.sec x ξ) = _
    unfold CoreArithmeticNs1474.val_iff_lem_160; rw [h.2.1]; exact convex_measure_eq_lem_1952 (h.2.2.fun_comp a)
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  unfold sumDef_526
  refine ContDiffAt.sum fun j _ => ?_
  exact (hK.smooth n _ _ _ (contDiffAt_pi.mp (ha x hx) j)).1

theorem convex_measure_prop_lem_658 (hK : ArtinGaloisNs206) (hG : C.ConvexMeasureStruct48) {a : Y → Space2 n} (ha : C.Smooth2 a) :
    C.IsConvexMeasureEqPred162 a (C.val_iff_lem_160 a) := by
  intro O σ hS θ hθ
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (a ∘ σ) O := (hG.smooth (Space2 n) a ha).2 O σ hS
  have h_eq_hyp_9468 : ∀ j, ContDiffOn ℝ ∞ (fun y => (a ∘ σ) y j) O := fun j => contDiffOn_pi.mp hc j
  have P : ∀ j, ∫ y in O, (a ∘ σ) y j * derivDef_8 θ y (convexMeasureDef_898 j) =
      -∫ y in O, derivDef_8 (fun z => (a ∘ σ) z j) y (convexMeasureDef_898 j) * θ y := fun j =>
    (hK.second.parts n O _ θ (convexMeasureDef_898 j) hO (h_eq_hyp_9468 j) hθ).2.2.2.2.1
  have IsCoreArithmeticLePred400 : ∀ j, IntegrableOn (fun y => (a ∘ σ) y j * derivDef_8 θ y (convexMeasureDef_898 j)) O := fun j =>
    integrable_eq_lem_220 hK.second hO (h_eq_hyp_9468 j) (hK.second.parts n O _ θ (convexMeasureDef_898 j) hO (h_eq_hyp_9468 j) hθ).2.2.1
  have polynomialRingsDef_1182 : ∀ j, IntegrableOn (fun y => derivDef_8 (fun z => (a ∘ σ) z j) y (convexMeasureDef_898 j) * θ y) O :=
    fun j => integrable_eq_lem_220 hK.second hO (convex_measure_eq_lem_7676 hK.first hO (h_eq_hyp_9468 j) _) hθ
  have e : EqOn (fun y => (C.val_iff_lem_160 a ∘ σ) y * θ y)
      (fun y => ∑ j, derivDef_8 (fun z => (a ∘ σ) z j) y (convexMeasureDef_898 j) * θ y) O := by
    intro ξ hξ
    obtain ⟨_, hp, h_step_hyp_7254⟩ := convex_measure_mem_lem_104 hG hS hξ
    show C.val_iff_lem_160 a (σ ξ) * θ ξ = _
    unfold CoreArithmeticNs1474.val_iff_lem_160
    rw [hp, convex_measure_eq_lem_1952 (h_step_hyp_7254.fun_comp a), sumDef_526, Finset.sum_mul]
  rw [setIntegral_congr_fun hO.measurableSet e, integral_finsetSum _ (fun j _ => polynomialRingsDef_1182 j),
    integral_finsetSum _ (fun j _ => IsCoreArithmeticLePred400 j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [P j, neg_neg]

theorem convex_measure_prop_lem_1570 (hG : C.ConvexMeasureStruct48) {a : Y → Space2 n} {K : Set (Space2 n)} (ha : C.IsCompactEqZeroPred K a) :
    C.IsCompactEqZeroPred K (C.val_iff_lem_160 a) := by
  refine ⟨ha.1, ha.2.1, fun x hx hxK => ?_⟩
  unfold CoreArithmeticNs1474.val_iff_lem_160
  rw [convex_measure_eq_lem_1952 (convex_measure_eq_lem_3006 hG ha hx hxK), convex_measure_eq_zero_lem_170]

omit [TopologicalSpace Y] in
theorem convex_measure_mem_lem_44 (hK : DiffSumStruct) {a a' : Y → Space2 n} (c : ℂ) (ha : C.Smooth2 a)
    (ha' : C.Smooth2 a') : C.Smooth2 (a + a') ∧ C.Smooth2 (c • a) ∧ ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2,
      C.val_iff_lem_160 (a + a') x = C.val_iff_lem_160 a x + C.val_iff_lem_160 a' x ∧ C.val_iff_lem_160 (c • a) x = c * C.val_iff_lem_160 a x := by
  have d : ∀ (b : Y → Space2 n), C.Smooth2 b → ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ∀ j,
      DifferentiableAt ℝ (fun z => (b ∘ C.sec x) z j) (C.p x) := fun b hb x hx j =>
    (contDiffAt_pi.mp (hb x hx) j).differentiableAt (by simp)
  refine ⟨fun x hx => (ha x hx).add (ha' x hx), fun x hx => (ha x hx).const_smul c,
    fun x hx => ⟨?_, ?_⟩⟩
  · unfold CoreArithmeticNs1474.val_iff_lem_160 sumDef_526
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (hK.ring n _ _ (C.p x) (convexMeasureDef_898 j) (d a ha x hx j) (d a' ha' x hx j)).1
  · unfold CoreArithmeticNs1474.val_iff_lem_160 sumDef_526
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := (hK.ring n (fun _ => c) _ (C.p x) (convexMeasureDef_898 j) (differentiableAt_const c)
      (d a ha x hx j)).2.2.2.2.1
    have h0 : derivDef_8 (fun _ : Space2 n => c) (C.p x) (convexMeasureDef_898 j) = 0 := by simp [Hyperbolic.derivDef_8]
    rw [h0, zero_mul, add_zero] at h
    exact h

theorem convex_measure_mem_lem_480 (hK : PolynomialRingsNs544) (hG : C.ConvexMeasureStruct48) (hb : IsOpen C.base) {φ : Y → ℝ}
    {κ : Space2 n → ℝ} (hφ : C.Smooth2 φ) (hκ : ContDiffOn ℝ ∞ κ C.base) :
    C.Smooth2 (fun x => φ x + κ (C.p x)) ∧ ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ∀ v,
      C.core_arithmetic_eq_of_matrix_lem_476 (fun x => φ x + κ (C.p x)) x v = C.core_arithmetic_eq_of_matrix_lem_476 φ x v + derivDef_60 κ (C.p x) v := by
  have e : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, (fun x => φ x + κ (C.p x)) ∘ C.sec x =ᶠ[𝓝 (C.p x)]
      fun z => (φ ∘ C.sec x) z + κ z := by
    intro x hx
    filter_upwards [hG.pull ℝ κ x hx] with z hz
    simp only [Function.comp_apply] at hz ⊢
    rw [hz]
  have hk : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ContDiffAt ℝ ∞ κ (C.p x) := fun x hx =>
    hκ.contDiffAt (hb.mem_nhds hx)
  refine ⟨fun x hx => ((hφ x hx).add (hk x hx)).congr_of_eventuallyEq (e x hx),
    fun x hx v => ?_⟩
  unfold CoreArithmeticNs1474.core_arithmetic_eq_of_matrix_lem_476
  rw [(hK.prop_fld_138 n _ _ _ v).2 (e x hx)]
  exact (hK.prop_fld_200 n _ _ 0 _ v ((hφ x hx).of_le (by simp))
    ((hk x hx).of_le (by simp))).1

theorem forms (hK : ArtinGaloisNs206) (hG : C.ConvexMeasureStruct48) (hb : IsOpen C.base) : C.WittSubspaceWeightsNs4 where
  exact _ core_arithmetic_eq_lem_15176 := ⟨convex_measure_eq_lem_514 hK.first core_arithmetic_eq_lem_15176, convex_measure_prop_lem_1680 hK hG core_arithmetic_eq_lem_15176⟩
  convexMeasureDef_422 _ hu := ⟨convex_measure_eq_lem_980 hG hu, fun _ h => convex_measure_prop_lem_98 hG h⟩
  val_iff_lem_160 _ ha := ⟨convex_measure_prop_lem_1238 hK.first hG ha, convex_measure_prop_lem_658 hK hG ha, fun _ h => convex_measure_prop_lem_1570 hG h⟩
  linear _ _ c ha ha' := convex_measure_mem_lem_44 hK.first c ha ha'
  core_arithmetic_eq_of_matrix_lem_476 _ _ hφ hκ := convex_measure_mem_lem_480 hK.second hG hb hφ hκ

end MatrixLinearChangeNs

theorem MatrixLinearChangeNs : IsCoreArithmeticEqPred2368 := by
  intro hK h_eq_hyp_9156 n Y _ _ C hC
  exact MatrixLinearChangeNs.forms hK (h_eq_hyp_9156 n Y C hC) hC.isOpen

end Arithmetic2.MilnorWood.CoreArithmeticNs144
