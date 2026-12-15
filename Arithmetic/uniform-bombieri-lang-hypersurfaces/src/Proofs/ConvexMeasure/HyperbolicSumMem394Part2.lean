import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs2010ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2874ComplexAnalyticEq
import Proofs.MatrixLinear.MatrixLinearNs1856Norm4

open MeasureTheory Metric Set Filter Topology Complex Module
open scoped ContDiff

namespace Arithmetic2.Hyperbolic

open MatrixLinearNs1856

private lemma sum_mem_lem_394 {N : ℕ} {ι : Type} [Fintype ι] (e : ι → Space2 N → ℝ) (p : ι → ℝ) (y V : Space2 N)
    (he : ∀ i, ContDiffAt ℝ 2 (e i) y) :
    derivDef_60 (fun z => ∑ i, p i * e i z) y V = ∑ i, p i * derivDef_60 (e i) y V := by
  have hd : ∀ᶠ z in 𝓝 y, ∀ i, DifferentiableAt ℝ (e i) z := by
    rw [eventually_all]
    intro i
    filter_upwards [(he i).eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun z => ∑ i, p i * e i z) =ᶠ[𝓝 y] fun z => ∑ i, p i • fderiv ℝ (e i) z := by
    filter_upwards [hd] with z hz
    exact (HasFDerivAt.fun_sum fun i _ => ((hz i).hasFDerivAt.const_mul (p i))).fderiv
  have h2 : HasFDerivAt (fun z => ∑ i, p i • fderiv ℝ (e i) z) (∑ i, p i • fderiv ℝ (fderiv ℝ (e i)) y) y :=
    HasFDerivAt.fun_sum fun i _ =>
      (((he i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.const_smul (p i)
  simp only [derivDef_60, h1.fderiv_eq, h2.fderiv, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib.symm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma convex_measure_prop_lem_1730 {N n : ℕ} {ψ : Space2 N → ℝ} (hψ : IsMatrixLinearNeZeroPred2 ψ) {χ : Space2 n → Space2 N}
    {t : Space2 n} (hχ : AnalyticAt ℂ χ t) (h0 : χ t ≠ 0) : ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
  ((hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds h0))).comp t
    ((hχ.contDiffAt (n := ∞)).restrict_scalars ℝ)

private lemma deriv_eq_lem_326 {N : ℕ} {h : Space2 N → ℝ} (hh : IsMatrixLinearNeZeroPred2 h) {c : ℂ} (hc : c ≠ 0)
    {x : Space2 N} (hx : x ≠ 0) (W : Space2 N) : fderiv ℝ h x W = fderiv ℝ h (c • x) (c • W) := by
  let M : Space2 N →L[ℝ] Space2 N := (c • ContinuousLinearMap.id ℂ (Space2 N)).restrictScalars ℝ
  have hcx : c • x ≠ 0 := smul_ne_zero hc hx
  have hd : DifferentiableAt ℝ h (c • x) :=
    ((hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hcx)).differentiableAt (by simp))
  have H : HasFDerivAt (h ∘ M) ((fderiv ℝ h (c • x)).comp M) x :=
    (show HasFDerivAt h (fderiv ℝ h (c • x)) (M x) from hd.hasFDerivAt).comp x M.hasFDerivAt
  have he : h ∘ M = h := funext fun z => by simpa [M] using hh.2 c z hc
  rw [he] at H
  rw [H.fderiv]
  simp [M]

private lemma deriv_prop_lem_36 {N n : ℕ} (C : Cone N n) {χ : Space2 n → Space2 N} {t : Space2 n}
    (hF : C.IsFrame (χ t) (derivDef_128 χ t)) (e : Space2 n) : C.ConvexMeasureConeNs6 (χ t) (fderiv ℂ χ t e) := by
  intro j
  have he : e = ∑ k, e k • convexMeasureDef_898 k := by
    ext m
    simp [convexMeasureDef_898, Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, dotProduct_smul]
  have := hF.2.1 k.succ j
  simp only [derivDef_128, Fin.cons_succ] at this
  rw [this, smul_zero]

private noncomputable def sumDef_408 {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) (y : Space2 N) : ℝ :=
  ∑ i, p i * normDef_4 i y

private lemma convex_measure_prop_lem_258 {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) :
    IsMatrixLinearNeZeroPred2 (sumDef_408 p) := by
  refine ⟨ContDiffOn.sum fun i _ => contDiffOn_const.mul (matrix_linear_eq_lem_1190 i).1, fun c y hc => ?_⟩
  simp [sumDef_408, (matrix_linear_eq_lem_1190 _).2 c y hc]

private lemma matrix_linear_prop_lem_374 {N : ℕ} {f g : Space2 N → ℝ} (hf : IsMatrixLinearNeZeroPred2 f) (hg : IsMatrixLinearNeZeroPred2 g) :
    IsMatrixLinearNeZeroPred2 (f + g) :=
  ⟨hf.1.add hg.1, fun c y hc => by simp [hf.2 c y hc, hg.2 c y hc]⟩

private lemma finrank_lt_lem_96 {n : ℕ} :
    finrank ℝ (Space2 n) < finrank ℝ (ℝ × (Space2 n →L[ℝ] ℝ)) := by
  have h1 : finrank ℝ (Space2 n →L[ℝ] ℝ) = finrank ℝ (Space2 n) := by
    rw [← (LinearMap.toContinuousLinearMap : (Space2 n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq,
      Module.finrank_linearMap_self]
  rw [Module.finrank_prod, h1, Module.finrank_self]
  omega

private lemma deriv_abs_exists_lem_6 {N n : ℕ} (C : Cone N n) (hC : IsMvpolyPolyCompactIffPred)
    (f : Space2 N → ℝ) (hf : IsMatrixLinearNeZeroPred2 f)
    (y₀ : Space2 N) (hy₀ : y₀ ∈ C.matrix_linear_nonempty_lem_12) : ∃ S ∈ 𝓝[C.matrix_linear_nonempty_lem_12] y₀, volume {p : Fin N × Fin N × Bool → ℝ |
      ∃ y ∈ C.matrix_linear_nonempty_lem_12 ∩ S, f y + sumDef_408 p y = 0 ∧
        ∀ V, C.ConvexMeasureConeNs6 y V → fderiv ℝ (f + sumDef_408 p) y V = 0} = 0 := by
  obtain ⟨-, -, hloc⟩ := hC N n C
  obtain ⟨-, ⟨V₀, h_step_hyp_53970⟩, -, coreArithmeticDef_1500, hcov⟩ := hloc y₀ hy₀
  obtain ⟨χ, h_step_hyp_54714, h_le_hyp_8654, h_step_hyp_2508⟩ := coreArithmeticDef_1500 V₀ h_step_hyp_53970
  have h_step_hyp_14052 : χ 0 = y₀ := by simpa [derivDef_128] using congrFun h_le_hyp_8654 0
  set U := interior {t | AnalyticAt ℂ χ t ∧ C.IsFrame (χ t) (derivDef_128 χ t)}
  have h_le_hyp_6554 : U ∈ 𝓝 0 := interior_mem_nhds.2 (h_step_hyp_54714.eventually_analyticAt.and h_step_hyp_2508)
  have hUt : ∀ t ∈ U, AnalyticAt ℂ χ t ∧ C.IsFrame (χ t) (derivDef_128 χ t) := fun t ht =>
    (interior_subset ht : t ∈ {t | AnalyticAt ℂ χ t ∧ C.IsFrame (χ t) (derivDef_128 χ t)})
  refine ⟨{z | ∃ t ∈ U, ∃ c : ℂ, z = c • χ t}, hcov χ 0 h_step_hyp_54714 h_step_hyp_14052 h_step_hyp_2508 U h_le_hyp_6554, ?_⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ t ∈ U, ∀ ψ : Space2 N → ℝ, IsMatrixLinearNeZeroPred2 ψ → ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
    fun t ht ψ hψ => convex_measure_prop_lem_1730 hψ (hUt t ht).1 (hUt t ht).2.1.1
  let a : Space2 n → ℝ × (Space2 n →L[ℝ] ℝ) := fun t => (f (χ t), fderiv ℝ (f ∘ χ) t)
  let v : Fin N × Fin N × Bool → Space2 n → ℝ × (Space2 n →L[ℝ] ℝ) :=
    fun i t => (normDef_4 i (χ t), fderiv ℝ (normDef_4 i ∘ χ) t)
  let L : Space2 n → (Fin N × Fin N × Bool → ℝ) →L[ℝ] ℝ × (Space2 n →L[ℝ] ℝ) :=
    fun t => ∑ i, (ContinuousLinearMap.proj i).smulRight (v i t)
  have h_mem_hyp_32 : ∀ t ∈ U, ∀ p, L t p = (sumDef_408 p (χ t), fderiv ℝ (sumDef_408 p ∘ χ) t) := by
    intro t ht p
    have hd : HasFDerivAt (sumDef_408 p ∘ χ) (∑ i, p i • fderiv ℝ (normDef_4 i ∘ χ) t) t :=
      HasFDerivAt.fun_sum fun i _ =>
        (((polynomial_rings_eq_of_mvpoly_poly_lem_560 t ht _ (matrix_linear_eq_lem_1190 i)).differentiableAt (by simp)).hasFDerivAt.const_mul (p i))
    rw [hd.fderiv]
    simp [L, v, sumDef_408, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  have ha : ∀ t ∈ U, ContDiffAt ℝ 1 a t := fun t ht =>
    ((polynomial_rings_eq_of_mvpoly_poly_lem_560 t ht f hf).of_le (by simp)).prodMk ((polynomial_rings_eq_of_mvpoly_poly_lem_560 t ht f hf).fderiv_right (by simp))
  have core_arithmetic_eq_lem_15176 : ∀ i, ∀ t ∈ U, ContDiffAt ℝ 1 (v i) t := fun i t ht =>
    ((polynomial_rings_eq_of_mvpoly_poly_lem_560 t ht _ (matrix_linear_eq_lem_1190 i)).of_le (by simp)).prodMk
      ((polynomial_rings_eq_of_mvpoly_poly_lem_560 t ht _ (matrix_linear_eq_lem_1190 i)).fderiv_right (by simp))
  have hLc : ∀ t ∈ U, ContDiffAt ℝ 1 L t := fun t ht =>
    ContDiffAt.sum fun i _ => contDiffAt_const.smulRight (core_arithmetic_eq_lem_15176 i t ht)
  have hsurj : ∀ t ∈ U, Function.Surjective (L t) := by
    intro t ht ⟨r, l⟩
    have hF := (hUt t ht).2
    have hx : χ t ≠ 0 := hF.1.1
    obtain ⟨u, hu⟩ := matrix_linear_eq_of_lin_indep_lem_10 (derivDef_128 χ t) hF.2.2
      (Fin.cons 0 fun j => (l (convexMeasureDef_898 j) : ℂ) - I * l (I • convexMeasureDef_898 j))
    have hw : star (star u) ⬝ᵥ χ t = 0 := by simpa [derivDef_128] using hu 0
    obtain ⟨q, polynomial_rings_eq_lem_1442, h_step_hyp_9328⟩ := deriv_sum_eq_zero_lem_4 (χ t) (star u) hx hw
    let q₁ : Fin N × Fin N × Bool → ℝ := fun i => if i.1 = i.2.1 ∧ i.2.2 = false then 1 else 0
    have hq₁ : ∀ y, y ≠ 0 → sumDef_408 q₁ y = 1 := fun y hy => by
      rw [← sum_eq_lem_610 y hy]
      simp [sumDef_408, q₁, Fintype.sum_prod_type]
    have hL₁ : L t q₁ = (1, 0) := by
      rw [h_mem_hyp_32 t ht]
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : sumDef_408 q₁ ∘ χ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [(hUt t ht).1.continuousAt.eventually_ne hx] with s hs
        exact hq₁ _ hs
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq, hq₁ _ hx]
      simp
    have hL₂ : L t q = (0, l) := by
      rw [h_mem_hyp_32 t ht]
      refine Prod.ext (by simpa [sumDef_408] using polynomial_rings_eq_lem_1442) ?_
      ext e
      have h_diff_hyp_96 : DifferentiableAt ℝ (sumDef_408 q) (χ t) :=
        ((convex_measure_prop_lem_258 q).1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
      have h_step_hyp_23934 : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
        (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
      rw [(h_diff_hyp_96.hasFDerivAt.comp t h_step_hyp_23934).fderiv]
      change fderiv ℝ (fun y => ∑ i, q i * normDef_4 i y) (χ t) (fderiv ℂ χ t e) = l e
      rw [h_step_hyp_9328, star_star]
      have he : e = ∑ k, e k • convexMeasureDef_898 k := by
        ext m
        simp [convexMeasureDef_898, Finset.sum_apply, Pi.single_apply]
      have hle : l e = ∑ k, ((e k).re * l (convexMeasureDef_898 k) + (e k).im * l (I • convexMeasureDef_898 k)) := by
        conv_lhs => rw [he]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : e k • convexMeasureDef_898 k = (e k).re • convexMeasureDef_898 k + (e k).im • (I • convexMeasureDef_898 k) := by
          ext m
          simp only [convexMeasureDef_898, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
          split_ifs <;> simp
        rw [hk, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hle]
      conv_lhs => rw [he]
      rw [map_sum, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, dotProduct_smul, smul_eq_mul]
      have hk := hu k.succ
      simp only [derivDef_128, Fin.cons_succ] at hk
      rw [hk]
      simp [Complex.mul_re]
    refine ⟨r • q₁ + q, ?_⟩
    rw [map_add, map_smul, hL₁, hL₂]
    simp
  refine measure_mono_null ?_ (ConvexMeasureNs2010.abs_exists_of_finrank_surj_lem_2 U isOpen_interior a L ha hLc hsurj
    finrank_lt_lem_96)
  rintro p ⟨y, ⟨hy, t, ht, c, rfl⟩, h0, hT⟩
  have hF := (hUt t ht).2
  have hx : χ t ≠ 0 := hF.1.1
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (zero_smul ℂ _)
  have hh := matrix_linear_prop_lem_374 hf (convex_measure_prop_lem_258 p)
  refine ⟨t, ht, ?_⟩
  have artin_galois_eq_lem_6832 := ((polynomial_rings_eq_of_mvpoly_poly_lem_560 t ht f hf).differentiableAt (by simp))
  have matrix_linear_eq_lem_5466 := ((polynomial_rings_eq_of_mvpoly_poly_lem_560 t ht _ (convex_measure_prop_lem_258 p)).differentiableAt (by simp))
  have hcomp : (f + sumDef_408 p) ∘ χ = f ∘ χ + sumDef_408 p ∘ χ := rfl
  have h_step_hyp_60666 : DifferentiableAt ℝ (f + sumDef_408 p) (χ t) :=
    (hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have h_step_hyp_23934 : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
    (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [h_mem_hyp_32 t ht p]
  refine Prod.ext ?_ ?_
  · have := h0
    rw [hf.2 c _ hc, (convex_measure_prop_lem_258 p).2 c _ hc] at this
    simpa [a] using this
  · ext e
    have h1 : fderiv ℝ (f ∘ χ) t + fderiv ℝ (sumDef_408 p ∘ χ) t =
        fderiv ℝ ((f + sumDef_408 p) ∘ χ) t := by
      rw [hcomp, fderiv_add artin_galois_eq_lem_6832 matrix_linear_eq_lem_5466]
    have h2 : fderiv ℝ ((f + sumDef_408 p) ∘ χ) t e =
        fderiv ℝ (f + sumDef_408 p) (χ t) (fderiv ℂ χ t e) := by
      rw [(h_step_hyp_60666.hasFDerivAt.comp t h_step_hyp_23934).fderiv]
      rfl
    have hW := deriv_prop_lem_36 C hF e
    have hW' := ((hloc (χ t) hF.1).1 c hc).2 _ hW
    have hT' : C.ConvexMeasureConeNs6 (c • χ t) (c • fderiv ℂ χ t e) := fun j => by rw [dotProduct_smul, hW' j, smul_zero]
    simp only [a, Prod.snd_add]
    rw [h1, h2, deriv_eq_lem_326 hh hc hx, hT _ hT']
    rfl

theorem convex_measure_eq_lem_4624 : IsCoreArithmeticEqPred964 := by
  intro hL hG hC N n C f hf η hη
  choose K hK using fun i : Fin N × Fin N × Bool =>
    CoreArithmeticNs2874.abs_ne_zero_lem_100 hL hG _ (matrix_linear_eq_lem_1190 i)
  set ρ := η / (Fintype.card (Fin N × Fin N × Bool) + ∑ i, |K i| + 1) with h_step_hyp_49854
  have hden : 0 < (Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1 := by positivity
  have hρ : 0 < ρ := div_pos hη hden
  have h_card_abs_eq_hyp : ((Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1) * ρ = η := by
    rw [h_step_hyp_49854]
    field_simp
  set ArtinGaloisNs2700 := {p : Fin N × Fin N × Bool → ℝ | ∃ y ∈ C.matrix_linear_nonempty_lem_12, f y + sumDef_408 p y = 0 ∧
    ∀ V, C.ConvexMeasureConeNs6 y V → fderiv ℝ (f + sumDef_408 p) y V = 0}
  have h_step_hyp_61488 : volume ArtinGaloisNs2700 = 0 := by
    choose! S hS hSn using fun y (hy : y ∈ C.matrix_linear_nonempty_lem_12) => deriv_abs_exists_lem_6 C hC f hf y hy
    obtain ⟨T, hTs, h_mem_hyp_1064, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hS
    refine measure_mono_null ?_ ((measure_biUnion_null_iff h_mem_hyp_1064).2 fun y₀ hy₀ => hSn y₀ (hTs hy₀))
    rintro p ⟨y, hy, h0, hT⟩
    obtain ⟨y₀, h_mem_hyp_3898, hyS⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨y₀, h_mem_hyp_3898, y, ⟨hy, hyS⟩, h0, hT⟩
  obtain ⟨p, hp, h_step_hyp_24618⟩ : ∃ p ∈ ball (0 : Fin N × Fin N × Bool → ℝ) ρ, p ∉ ArtinGaloisNs2700 := by
    by_contra hcon
    push Not at hcon
    exact (measure_ball_pos volume _ hρ).ne' (measure_mono_null hcon h_step_hyp_61488)
  have hpi : ∀ i, |p i| ≤ ρ := fun i => by
    have h1 := norm_le_pi_norm p i
    rw [mem_ball, dist_zero_right] at hp
    rw [← Real.norm_eq_abs]
    linarith
  refine ⟨sumDef_408 p, convex_measure_prop_lem_258 p, fun y hy => ⟨?_, fun V => ?_⟩, fun y hy h0 => ?_⟩
  · calc |sumDef_408 p y| ≤ ∑ i, |p i * normDef_4 i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N × Fin N × Bool, ρ := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact (mul_le_mul (hpi i) (abs_le_lem_1498 i y) (abs_nonneg _) hρ.le).trans_eq (mul_one ρ)
      _ = Fintype.card (Fin N × Fin N × Bool) * ρ := by simp
      _ ≤ η := by
          rw [← h_card_abs_eq_hyp]
          nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (K i)]
  · have h_step_hyp_43902 : 0 ≤ matrixNormDef y V := ((hG N 0).2 y hy).2 V |>.2.1
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ i, ContDiffAt ℝ 2 (normDef_4 i) y := fun i =>
      ((matrix_linear_eq_lem_1190 i).1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
    change |derivDef_60 (fun z => ∑ i, p i * normDef_4 i z) y V| ≤ η * matrixNormDef y V
    rw [sum_mem_lem_394 _ p y V polynomial_rings_eq_of_mvpoly_poly_lem_560]
    calc |∑ i, p i * derivDef_60 (normDef_4 i) y V| ≤ ∑ i, |p i * derivDef_60 (normDef_4 i) y V| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ρ * (|K i| * matrixNormDef y V) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          refine mul_le_mul (hpi i) (((hK i y hy V).trans ?_)) (abs_nonneg _) hρ.le
          exact mul_le_mul_of_nonneg_right (le_abs_self _) h_step_hyp_43902
      _ = (∑ i, |K i|) * ρ * matrixNormDef y V := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ η * matrixNormDef y V := by
          refine mul_le_mul_of_nonneg_right ?_ h_step_hyp_43902
          rw [← h_card_abs_eq_hyp]
          nlinarith
  · by_contra hcon
    push Not at hcon
    exact h_step_hyp_24618 ⟨y, hy, h0, hcon⟩

end Arithmetic2.Hyperbolic
