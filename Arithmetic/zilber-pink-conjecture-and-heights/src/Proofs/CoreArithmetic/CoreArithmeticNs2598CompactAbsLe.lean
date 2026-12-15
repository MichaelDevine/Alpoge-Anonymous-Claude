import Mathlib
import Proofs.CombinatoricsGraph.CoreArithmeticNs2598CombinatoricsGraphExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K.CoreArithmeticNs2598

open Metric Set Module Filter Topology CoreArithmeticNs1292 CombinatoricsGraphNs926 MatrixLinearNs2240

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem compact_abs_le_of_cont_lem {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) (R : ℝ) :
    IsCompact {x | x ∈ K ∧ f x ≤ R} :=
  hK.of_isClosed_subset (hK.isClosed.isClosed_le hf continuousOn_const) fun _ hx => hx.1

theorem core_arithmetic_prop_lem_1792 {C : CoreArithmeticNs812 X} {α e : ℕ} {ξ : X → X →L[ℝ] X} (h : MatrixLinearNs2216 C α ξ) {g : X → ℝ}
    (hg : MatrixLinearNs2040 C e g) : MatrixLinearNs2216 (C.core_arithmetic_eq_lem_236 g) (α + e + 2) ξ := by
  have hS := h.smooth
  obtain ⟨ρ, h1, h2, h3⟩ := h.matrix_linear_prop_lem_1924
  have hi : MatrixLinearNs2040 (C.core_arithmetic_eq_lem_236 g) 1 (fun x => (g x)⁻¹) := .gen (Or.inl rfl)
  refine ⟨combinatorics_graph_prop_lem_1396 hS (matrix_linear_prop_lem_970 hS hg), fun x hx => h.bij x hx.1, ?_,
    ⟨fun x => ρ x + (g x)⁻¹ * (g x)⁻¹, .add (.mono (by omega) (core_arithmetic_prop_lem_552 g h1))
      (.mono (by omega) (.mul hi hi)), fun x hx => add_nonneg (h2 x hx.1) (mul_self_nonneg _),
      fun R => ?_⟩, fun x hx ζ hζ => ?_⟩
  · rintro f (rfl | hf) v
    · refine .congr (fun x hx => ?_) (.mono (by omega)
        (matrix_linear_eq_lem_13268 (.mul (.mul hi hi) (core_arithmetic_prop_lem_552 g (deriv_eq_lem_122 h hg v))) (-1)))
      have := ((hasDerivAt_inv hx.2).comp_hasFDerivAt x (diff_prop_lem_30 hS hg hx.1).hasFDerivAt).fderiv
      show fderiv ℝ ((fun y => y⁻¹) ∘ g) x _ = _
      rw [this]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, sq, mul_inv]
      ring
    · exact .mono (by omega) (core_arithmetic_prop_lem_552 g (h.frame f hf v))
  · have hc : ContinuousOn (fun x => 1 - g x * g x * (R - ρ x)) {x | x ∈ C.U ∧ ρ x ≤ R} :=
      (continuousOn_const.sub (((matrix_linear_prop_lem_970 hS hg).continuousOn.mul (matrix_linear_prop_lem_970 hS hg).continuousOn).mul
        (continuousOn_const.sub (matrix_linear_prop_lem_970 hS h1).continuousOn))).mono fun x hx => hx.1
    convert compact_abs_le_of_cont_lem (h3 R) hc 0 using 1
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      have e1 : g x * g x * ((g x)⁻¹ * (g x)⁻¹) = 1 := by field_simp
      have := mul_self_nonneg (g x)⁻¹
      have := mul_self_nonneg (g x)
      exact ⟨⟨a, by linarith⟩, by nlinarith⟩
    · rintro ⟨⟨a, b⟩, c⟩
      have hb : g x ≠ 0 := fun h0 => by rw [h0] at c; norm_num at c
      have e1 : (g x)⁻¹ * (g x)⁻¹ * (g x * g x) = 1 := by field_simp
      have e2 := mul_self_nonneg (g x)⁻¹
      refine ⟨⟨a, hb⟩, ?_⟩
      have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left (show 1 ≤ g x * g x * (R - ρ x) by linarith) e2
      rw [← mul_assoc, e1] at matrix_linear_eq_lem_9940
      show ρ x + (g x)⁻¹ * (g x)⁻¹ ≤ R
      linarith
  · obtain ⟨f, hf, hf'⟩ := h.sep x hx.1 ζ hζ
    exact ⟨f, Or.inr hf, hf'⟩

theorem core_arithmetic_prop_lem_2030 {C : CoreArithmeticNs812 X} {α α' K : ℕ} {ξ : X → X →L[ℝ] X} {c : X → ℂ} (h : PolynomialRingsNs1144 C α ξ K c) (g : X → ℝ)
    (hα : α ≤ α') : PolynomialRingsNs1144 (C.core_arithmetic_eq_lem_236 g) α' ξ K c := by
  obtain ⟨μ, A, k, f, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := (combinatorics_graph_prop_lem_1084 h hα).ex
  exact ⟨h.diff.mono fun _ hx => hx.1, μ, A, k, f, h1, h2.mono fun _ hx => hx.1, fun x hx => h3 x hx.1,
    fun e l => core_arithmetic_prop_lem_552 g (h4 e l), fun i => ⟨core_arithmetic_prop_lem_552 g (h5 i).1, fun x hx => (h5 i).2 x hx.1⟩,
    fun x hx => core_arithmetic_eq_lem_23628 x hx.1⟩

theorem core_arithmetic_eq_lem_22114 {X Y : Type} {C : CoreArithmeticNs812 X} {D : CoreArithmeticNs812 Y} {d : ℕ} {f : X → ℝ} (h : MatrixLinearNs2040 C d f) :
    MatrixLinearNs2040 (C.sum_prod_mem_of_mvpoly_poly_lem D) d (fun p => f p.1) :=
  combinatorics_graph_eq_lem_1116 (C := C) (D := C.sum_prod_mem_of_mvpoly_poly_lem D) Prod.fst (fun _ hp => hp.1) (fun g hg => Or.inl ⟨g, hg, rfl⟩) h

theorem core_arithmetic_eq_lem_17660 {X Y : Type} {C : CoreArithmeticNs812 X} {D : CoreArithmeticNs812 Y} {d : ℕ} {f : Y → ℝ} (h : MatrixLinearNs2040 D d f) :
    MatrixLinearNs2040 (C.sum_prod_mem_of_mvpoly_poly_lem D) d (fun p => f p.2) :=
  combinatorics_graph_eq_lem_1116 (C := D) (D := C.sum_prod_mem_of_mvpoly_poly_lem D) Prod.snd (fun _ hp => hp.2) (fun g hg => Or.inr ⟨g, hg, rfl⟩) h

theorem deriv_eq_of_diff_lem_62 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V} {p : X × Y}
    (h : DifferentiableAt ℝ f p.1) (ζ : X × Y) :
    fderiv ℝ (fun q : X × Y => f q.1) p ζ = fderiv ℝ f p.1 ζ.1 :=
  DFunLike.congr_fun (h.hasFDerivAt.comp p hasFDerivAt_fst).fderiv ζ

theorem deriv_eq_of_diff_lem_96 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Y → V} {p : X × Y}
    (h : DifferentiableAt ℝ f p.2) (ζ : X × Y) :
    fderiv ℝ (fun q : X × Y => f q.2) p ζ = fderiv ℝ f p.2 ζ.2 :=
  DFunLike.congr_fun (h.hasFDerivAt.comp p hasFDerivAt_snd).fderiv ζ

theorem core_arithmetic_eq_lem_8590 {C : CoreArithmeticNs812 X} {D : CoreArithmeticNs812 Y} {α : ℕ} {ξ : X → X →L[ℝ] X} {η : Y → Y →L[ℝ] Y}
    (h : MatrixLinearNs2216 C α ξ) (h' : MatrixLinearNs2216 D α η) : MatrixLinearNs2216 (C.sum_prod_mem_of_mvpoly_poly_lem D) α (fun p => (ξ p.1).prodMap (η p.2)) := by
  have hS := abs_eq_lem_1512 h.smooth h'.smooth
  obtain ⟨ρ, h1, h2, h3⟩ := h.matrix_linear_prop_lem_1924
  obtain ⟨ρ', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := h'.matrix_linear_prop_lem_1924
  have hP : MatrixLinearNs2040 (C.sum_prod_mem_of_mvpoly_poly_lem D) α (fun p => ρ p.1 + ρ' p.2) := .add (core_arithmetic_eq_lem_22114 h1) (core_arithmetic_eq_lem_17660 linear_recurrence_eq_lem_486)
  refine ⟨hS, fun p hp => (h.bij _ hp.1).prodMap (h'.bij _ hp.2), ?_,
    ⟨_, hP, fun p hp => add_nonneg (h2 _ hp.1) (linear_recurrence_eq_lem_500 _ hp.2), fun R => ?_⟩, fun p hp ζ hζ => ?_⟩
  · rintro _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) v
    · exact .congr (fun p hp => deriv_eq_of_diff_lem_62 (diff_prop_lem_30 h.smooth (.gen hg) hp.1) _) (core_arithmetic_eq_lem_22114 (h.frame g hg v.1))
    · exact .congr (fun p hp => deriv_eq_of_diff_lem_96 (diff_prop_lem_30 h'.smooth (.gen hg) hp.2) _) (core_arithmetic_eq_lem_17660 (h'.frame g hg v.2))
  · convert compact_abs_le_of_cont_lem ((h3 R).prod (linear_recurrence_eq_lem_320 R)) ((matrix_linear_prop_lem_970 hS hP).continuousOn.mono
      fun p hp => ⟨hp.1.1, hp.2.1⟩) R using 1
    ext p
    constructor
    · rintro ⟨a, b⟩
      have := h2 _ a.1
      have := linear_recurrence_eq_lem_500 _ a.2
      exact ⟨⟨⟨a.1, by linarith⟩, ⟨a.2, by linarith⟩⟩, b⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨a.1.1, a.2.1⟩, b⟩
  · by_cases h0 : ζ.1 = 0
    · obtain ⟨g, hg, hg'⟩ := h'.sep _ hp.2 ζ.2 fun h => hζ (Prod.ext h0 h)
      exact ⟨_, Or.inr ⟨g, hg, rfl⟩, by rwa [deriv_eq_of_diff_lem_96 (diff_prop_lem_30 h'.smooth (.gen hg) hp.2)]⟩
    · obtain ⟨g, hg, hg'⟩ := h.sep _ hp.1 ζ.1 h0
      exact ⟨_, Or.inl ⟨g, hg, rfl⟩, by rwa [deriv_eq_of_diff_lem_62 (diff_prop_lem_30 h.smooth (.gen hg) hp.1)]⟩

theorem core_arithmetic_eq_lem_3752 {C : CoreArithmeticNs812 X} {D : CoreArithmeticNs812 Y} {α K : ℕ} (ξ : X → X →L[ℝ] X) {η : Y → Y →L[ℝ] Y}
    (hD : Smooth2 D) {c : Y → ℂ} (h : PolynomialRingsNs1144 D α η K c) :
    PolynomialRingsNs1144 (C.sum_prod_mem_of_mvpoly_poly_lem D) α (fun p => (ξ p.1).prodMap (η p.2)) K (fun p => c p.2) := by
  obtain ⟨μ, A, k, f, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := h.ex
  refine ⟨h.diff.comp contDiff_snd.contDiffOn fun p hp => hp.2, fun p => μ p.2,
    fun p => (A p.2).comp (.snd ℝ X Y), k, fun i p => f i p.2, h1,
    h2.comp differentiable_snd.differentiableOn fun p hp => hp.2, fun p hp => ⟨(h3 _ hp.2).1, fun ζ => ?_⟩,
    fun e l => core_arithmetic_eq_lem_17660 (h4 e.2 l), fun i => ⟨core_arithmetic_eq_lem_17660 (h5 i).1, fun p hp => (h5 i).2 _ hp.2⟩,
    fun p hp ζ => ?_⟩
  · rw [deriv_eq_of_diff_lem_96 ((h.diff.differentiableOn one_ne_zero).differentiableAt (hD.1.mem_nhds hp.2))]
    exact (h3 _ hp.2).2 _
  · rw [deriv_eq_of_diff_lem_96 (h2.differentiableAt (hD.1.mem_nhds hp.2))]
    simp only [fun i => deriv_eq_of_diff_lem_96 (X := X) (p := p) (diff_prop_lem_30 hD (h5 i).1 hp.2) ζ]
    exact core_arithmetic_eq_lem_23628 _ hp.2 _

def matrix_linear_prop_of_mvpoly_poly_lem_16 (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : CoreArithmeticNs812 Y :=
  ⟨univ, {h | ∃ l : Y →L[ℝ] ℝ, h = l}⟩

theorem cont_le_lem_6 {X : Type} (C : CoreArithmeticNs812 X) : C.ext Y = C.sum_prod_mem_of_mvpoly_poly_lem (matrix_linear_prop_of_mvpoly_poly_lem_16 Y) := by
  unfold CoreArithmeticNs812.ext CoreArithmeticNs812.sum_prod_mem_of_mvpoly_poly_lem matrix_linear_prop_of_mvpoly_poly_lem_16
  congr 1
  ext h
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨l, rfl⟩; exact ⟨l, ⟨l, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨l, rfl⟩, rfl⟩; exact ⟨l, rfl⟩

theorem cont_eq_lem_298 [FiniteDimensional ℝ Y] {α : ℕ} (hα : 2 ≤ α) :
    MatrixLinearNs2216 (matrix_linear_prop_of_mvpoly_poly_lem_16 Y) α (fun _ => ContinuousLinearMap.id ℝ Y) := by
  let B := Module.finBasis ℝ Y
  haveI := FiniteDimensional.proper_real Y
  refine ⟨⟨isOpen_univ, ?_⟩, fun _ _ => Function.bijective_id, ?_,
    ⟨fun y => ∑ i, co B i y * co B i y, .mono hα (sum_mem_lem_332 _ fun i =>
      MatrixLinearNs2040.mul (C := matrix_linear_prop_of_mvpoly_poly_lem_16 Y) (.gen ⟨co B i, rfl⟩) (.gen ⟨co B i, rfl⟩)),
      fun y _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _, fun R => ?_⟩, fun y _ ζ hζ => ?_⟩
  · rintro _ ⟨l, rfl⟩; exact l.contDiff.contDiffOn
  · rintro _ ⟨l, rfl⟩ v
    exact .congr (fun y _ => by rw [l.fderiv]; rfl) (.mono (Nat.zero_le _) (.const (l v)))
  · convert compact_abs_le_of_cont_lem (isCompact_closedBall (0 : Y) (∑ i, (1 + R) * ‖B i‖))
      (f := fun y => ∑ i, co B i y * co B i y) (by fun_prop) R using 1
    ext y
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨mem_univ _, h.2⟩⟩
    rw [mem_closedBall_zero_iff, ← B.sum_repr y]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, ← matrix_linear_eq_lem_13476]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : co B i y * co B i y ≤ R := le_trans (Finset.single_le_sum
      (f := fun i => co B i y * co B i y) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)) h.2
    rw [abs_le]; constructor <;> nlinarith
  · obtain ⟨j, hj⟩ : ∃ j, B.repr ζ j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hζ (B.ext_elem fun i => by simpa using hc i)
    exact ⟨_, ⟨co B j, rfl⟩, by rw [(co B j).fderiv]; exact hj⟩

theorem core_arithmetic_prop_of_deriv_lem_2 {C : CoreArithmeticNs812 X} {α : ℕ} {ξ : X → X →L[ℝ] X} (r : X → ℂ) (h : MatrixLinearNs2216 C α ξ)
    (hr : ContDiffOn ℝ 1 r C.U) (hf : ∀ e, IsCoreArithmeticEqPred2632 (C.matrix_linear_eventually_lem_2 r) α (fun x => fderiv ℝ r x (ξ x e))) :
    MatrixLinearNs2216 (C.matrix_linear_eventually_lem_2 r) α ξ := by
  have up : ∀ {d f}, MatrixLinearNs2040 C d f → MatrixLinearNs2040 (C.matrix_linear_eventually_lem_2 r) d f := fun hp =>
    core_arithmetic_prop_lem_2896 (C := C) (C' := C.matrix_linear_eventually_lem_2 r) (fun _ hx => hx) (fun _ hg => Or.inr (Or.inr hg)) hp
  obtain ⟨ρ, h1, h2⟩ := h.matrix_linear_prop_lem_1924
  have hl : ∀ (l : ℂ →L[ℝ] ℝ) v, MatrixLinearNs2040 (C.matrix_linear_eventually_lem_2 r) α fun x => fderiv ℝ (fun x => l (r x)) x (ξ x v) :=
    fun l v => .congr (fun x hx => DFunLike.congr_fun (l.hasFDerivAt.comp x
      ((hr.differentiableOn one_ne_zero).differentiableAt
        (h.smooth.1.mem_nhds hx)).hasFDerivAt).fderiv _) (hf v l)
  refine ⟨⟨h.smooth.1, ?_⟩, h.bij, ?_, ⟨ρ, up h1, h2⟩, fun x hx ζ hζ => ?_⟩
  · rintro g (rfl | rfl | hg)
    · exact Complex.reCLM.contDiff.comp_contDiffOn hr
    · exact Complex.imCLM.contDiff.comp_contDiffOn hr
    · exact h.smooth.2 g hg
  · rintro g (rfl | rfl | hg) v
    · exact hl Complex.reCLM v
    · exact hl Complex.imCLM v
    · exact up (h.frame g hg v)
  · obtain ⟨f, hf, hf'⟩ := h.sep x hx ζ hζ
    exact ⟨f, Or.inr (Or.inr hf), hf'⟩

theorem abs_lt_lem_422 {C : CoreArithmeticNs812 X} {α e : ℕ} {ξ : X → X →L[ℝ] X} {g : X → ℝ} (hC : Smooth2 C) (hg : MatrixLinearNs2040 C e g)
    (h : MatrixLinearNs2216 (C.core_arithmetic_eq_lem_236 g) α ξ) : MatrixLinearNs2216 ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.core_arithmetic_eq_lem_236 g).G⟩ α ξ := by
  have sub : {x | x ∈ C.U ∧ 0 < g x} ⊆ (C.core_arithmetic_eq_lem_236 g).U := fun x hx => ⟨hx.1, hx.2.ne'⟩
  have deriv_norm_integral_le_lem_2 : ∀ {d f}, MatrixLinearNs2040 (C.core_arithmetic_eq_lem_236 g) d f → MatrixLinearNs2040 ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.core_arithmetic_eq_lem_236 g).G⟩ d f := fun hp =>
    core_arithmetic_prop_lem_2896 (C := C.core_arithmetic_eq_lem_236 g) (C' := ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.core_arithmetic_eq_lem_236 g).G⟩) sub (fun _ hf => hf) hp
  obtain ⟨ρ, h1, h2, h3⟩ := h.matrix_linear_prop_lem_1924
  refine ⟨⟨(matrix_linear_prop_lem_970 hC hg).continuousOn.isOpen_inter_preimage hC.1 (isOpen_Ioi (a := (0 : ℝ))),
    fun f hf => (h.smooth.2 f hf).mono sub⟩, fun x hx => h.bij x (sub hx),
    fun f hf v => deriv_norm_integral_le_lem_2 (h.frame f hf v), ⟨ρ, deriv_norm_integral_le_lem_2 h1, fun x hx => h2 x (sub hx), fun R => ?_⟩,
    fun x hx => h.sep x (sub hx)⟩
  convert compact_abs_le_of_cont_lem (h3 R) (f := fun x => -g x) ((matrix_linear_prop_lem_970 hC hg).continuousOn.neg.mono
    fun x hx => hx.1.1) 0 using 1
  ext x
  exact ⟨fun a => ⟨⟨sub a.1, a.2⟩, neg_nonpos.2 a.1.2.le⟩,
    fun a => ⟨⟨a.1.1.1, lt_of_le_of_ne (neg_nonpos.1 a.2) a.1.1.2.symm⟩, a.1.2⟩⟩

theorem core_arithmetic_eq_lem_11472 {C : CoreArithmeticNs812 X} {b b' : ℕ → ℕ} (hb : ∀ M, b M ≤ b' M) (h : IsFinrankLePred52 C b) : IsFinrankLePred52 C b' :=
  fun M W _ _ _ hM V _ _ _ F hF Z IsConvexMeasureExistsPred82 => (h M W hM V F hF Z IsConvexMeasureExistsPred82).trans (hb M)

end MatrixLinearNs610.K.CoreArithmeticNs2598

namespace MatrixLinearNs610.K

open Set CoreArithmeticNs1292 CombinatoricsGraphNs926 MatrixLinearNs2240 CoreArithmeticNs2598

theorem core_arithmetic_eq_lem_12392 : CoreArithmeticStruct48 := fun _ _ _ _ _ _ _ _ C _ ξ hα h =>
  ⟨fun _ g hg => ⟨core_arithmetic_prop_lem_1792 h hg, fun _ _ hc => core_arithmetic_prop_lem_2030 hc g (by omega)⟩,
    by rw [cont_le_lem_6 C]; exact core_arithmetic_eq_lem_8590 h (cont_eq_lem_298 hα),
    fun _ _ h' => ⟨core_arithmetic_eq_lem_8590 h h', fun _ _ hc => core_arithmetic_eq_lem_3752 ξ h'.smooth hc⟩⟩

theorem core_arithmetic_eq_lem_16064 : DerivStruct2 := by
  refine ⟨fun X _ _ _ C α ξ => ⟨fun _ hα h => core_arithmetic_prop_lem_2958 h hα, core_arithmetic_prop_of_deriv_lem_2, fun _ _ => abs_lt_lem_422⟩,
    fun U x hU hx hi hd X _ _ _ C b hC hb h => ?_, fun D n e hD hB => ⟨fun n' hn X _ _ _ C b hC hb h =>
      core_arithmetic_eq_lem_11472 (fun M => hb (by omega)) (hB X C b hC hb h), fun r p hr hp hpr X _ _ _ C b hC hb h => ?_,
      fun g hg hg0 X _ _ _ C b hC hb h => ?_⟩⟩
  · refine core_arithmetic_eq_lem_11472 (b := fun M => b (1 * M)) (fun M => hb (by omega))
      (combinatorics_graph_eq_of_diff_deriv_lem (C := C.ext ℂ) (Prod.map id x) 1 le_rfl (abs_eq_lem_1166 hC) (hC.1.prod hU)
        (fun p hp => ⟨hp.1, mem_univ _⟩) (fun p hp q hq hpq =>
          Prod.ext (Prod.ext_iff.1 hpq).1 (hi hp.2 hq.2 (Prod.ext_iff.1 hpq).2)) (fun p hp => ?_) ?_
        (combinatorics_graph_eq_lem_2836 hC h))
    · have d1 := hx.differentiableAt (hU.mem_nhds hp.2)
      have := (hasFDerivAt_id p.1).prodMap p (d1.restrictScalars ℝ).hasFDerivAt
      refine ⟨this.differentiableAt, ?_⟩
      rw [this.fderiv]
      exact Function.bijective_id.prodMap (deriv_bij_prop_of_has_deriv_lem d1.hasDerivAt (hd _ hp.2))
    · rintro _ (⟨g, hg, rfl⟩ | ⟨_, (rfl | rfl), rfl⟩)
      · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩
      · exact ⟨_, .gen (Or.inr ⟨Complex.reCLM, rfl⟩), fun _ _ => rfl⟩
      · exact ⟨_, .gen (Or.inr ⟨Complex.imCLM, rfl⟩), fun _ _ => rfl⟩
  · have := combinatorics_graph_eq_of_deriv_bij_lem (e := e) (abs_eq_lem_1512 hC hD) (fun q => r q.2) (fun q => p (q.1.2, q.2))
      (hr.comp contDiff_snd.contDiffOn fun q hq => hq.2) (fun l => by
        refine combinatorics_graph_eq_lem_1116 (C := D.ext ℂ) (D := (C.sum_prod_mem_of_mvpoly_poly_lem D).ext ℂ) (fun q => (q.1.2, q.2))
          (fun q hq => ⟨hq.1.2, mem_univ _⟩) ?_ (hp l)
        rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
        · exact Or.inl ⟨_, Or.inr ⟨g, hg, rfl⟩, rfl⟩
        · exact Or.inr ⟨l, rfl⟩)
      (fun q hq => by
        obtain ⟨h1, w, hw, h2⟩ := hpr _ hq.2
        exact ⟨h1, deriv_bij_prop_of_has_deriv_lem h2 hw⟩) (hB X C b hC hb h)
    refine core_arithmetic_eq_lem_11472 (b := fun M => b (M + e + 2 + n)) (fun M => hb (by omega))
      (combinatorics_graph_eq_lem_1938 (C := (C.sum_prod_mem_of_mvpoly_poly_lem D).matrix_linear_eventually_lem_2 fun q => r q.2) (D := C.sum_prod_mem_of_mvpoly_poly_lem (D.matrix_linear_eventually_lem_2 r)) rfl ?_ this)
    rintro _ (⟨g, hg, rfl⟩ | ⟨_, (rfl | rfl | hg), rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨g, hg, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨_, hg, rfl⟩))
  · have := combinatorics_graph_eq_lem_118 (abs_eq_lem_1512 hC hD) (core_arithmetic_eq_lem_17660 hg) (hB X C b hC hb h)
    refine core_arithmetic_eq_lem_11472 (b := fun M => b (M + e + 3 + n)) (fun M => hb (by omega))
      (combinatorics_graph_eq_lem_1938 (D := C.sum_prod_mem_of_mvpoly_poly_lem ⟨D.U, insert (fun z => (g z)⁻¹) D.G⟩) ?_ ?_ this)
    · ext q
      exact ⟨fun hq => ⟨hq, hg0 _ hq.2⟩, fun hq => hq.1⟩
    · rintro _ (⟨f, hf, rfl⟩ | ⟨_, (rfl | hf), rfl⟩)
      · exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, hf, rfl⟩)

end MatrixLinearNs610.K
