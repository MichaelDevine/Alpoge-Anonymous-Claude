import Proofs.Polynomial.PolyRingHomComplexEq2
import Proofs.Measure.MeasureMvpolyEventuallyDefs
import Proofs.Polynomial.PolyLaurentRingHom

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs672
open AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : aux_sym_2191 B 1} {u : B → AuxNs1909 k d} {Δ : MvPolynomial (Fin 2) ℂ}
  {O : Set (AuxStruct22 2)} {O₁ : Set (AuxStruct22 1)} {σ : Fin U.aux_sym_377 → AuxStruct22 1 → B} {g : Fin U.aux_sym_377 → Fin k → AuxStruct22 2 → ℂ}

structure AuxStruct170 (u : B → AuxNs1909 k d) (Δ : MvPolynomial (Fin 2) ℂ) (O : Set (AuxStruct22 2)) (O₁ : Set (AuxStruct22 1))
    (σ : Fin U.aux_sym_377 → AuxStruct22 1 → B) (g : Fin U.aux_sym_377 → Fin k → AuxStruct22 2 → ℂ) : Prop where
  isOpen : IsOpen O
  aux_sym_10392 : ∀ ζ ∈ O, aux_sym_363 ζ ∈ O₁
  eval_ne : ∀ ζ ∈ O, MvPolynomial.eval ζ Δ ≠ 0
  aux_sym_8886 : ∀ i, U.auxDef_2664 O₁ (σ i)
  bijOn : ∀ v ∈ O₁, BijOn (fun i => σ i v) univ (U.aux_sym_124 v)
  roots : ∀ i, ∀ ζ ∈ O, BijOn (fun j => g i j ζ) univ {Y | ((u (σ i (aux_sym_363 ζ))).F (ζ 1)).IsRoot Y}
  differentiableOn : ∀ i j, DifferentiableOn ℂ (g i j) O

def aux_sym_38 (σ : Fin U.aux_sym_377 → AuxStruct22 1 → B) (g : Fin U.aux_sym_377 → Fin k → AuxStruct22 2 → ℂ) (a : Fin U.aux_sym_377 × Fin k)
    (ζ : AuxStruct22 2) : B × ℂ × ℂ := (σ a.1 (aux_sym_363 ζ), ζ 1, g a.1 a.2 ζ)

theorem complex_analytic_lem_66 (l : AuxNs263) (hu : ∀ p, U.aux_sym_8435 fun x => (u x).1 p) {τ : AuxStruct22 1 → B} (hτ : U.auxDef_2664 O₁ τ)
    {ξ : AuxStruct22 2} (hξ : aux_sym_363 ξ ∈ O₁) (Y : ℂ) :
    AnalyticAt ℂ (fun v : AuxStruct22 2 × ℂ => ((u (τ (aux_sym_363 v.1))).F (v.1 1)).eval v.2) (ξ, Y) := by
  have h1 : AnalyticAt ℂ (fun v : AuxStruct22 2 × ℂ => v.1 1) (ξ, Y) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt ξ).comp_of_eq analyticAt_fst rfl
  have h2 : ∀ p, AnalyticAt ℂ (fun v : AuxStruct22 2 × ℂ => (u (τ (aux_sym_363 v.1))).1 p) (ξ, Y) := fun p =>
    (((l.aux_sym_6007.aux_sym_4241 1 O₁ hτ.1).1 _ (hu p O₁ τ hτ)).1 _ hξ).comp_of_eq
      ((complex_analytic_lem_93 ξ).comp_of_eq analyticAt_fst rfl) rfl
  simp only [AuxNs1909.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul]
  exact ((analyticAt_snd.pow _).sub (h1.pow _)).add (Finset.analyticAt_fun_sum _ fun p _ =>
    ((h2 p).mul (h1.pow _)).mul (analyticAt_snd.pow _))

theorem complex_lem_196 (l : AuxNs263) (hk : 0 < k) (hU : U.mvpolyEvalDef_9) (hu : ∀ p, U.aux_sym_8435 fun x => (u x).1 p)
    (hΔ : mvpolyComplexEvalDef_18 U u Δ) {ξ : AuxStruct22 2} (hξ : MvPolynomial.eval ξ Δ ≠ 0) :
    ∃ O O₁, ∃ (σ : Fin U.aux_sym_377 → AuxStruct22 1 → B) (g : Fin U.aux_sym_377 → Fin k → AuxStruct22 2 → ℂ), ξ ∈ O ∧ AuxStruct170 u Δ O O₁ σ g := by
  obtain ⟨h0, hs⟩ := hΔ ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_dist_ne_zero_lem_2 l.aux_sym_8886 hU h0
  have hm := mem_ball_self (x := aux_sym_363 ξ) hr
  choose g hg hroots using fun i => complex_analytic_exists_of_poly_lem (P := fun ζ => (u (σ i (aux_sym_363 ζ))).F (ζ 1))
    (complex_analytic_lem_66 l hu (h1 i) hm) (fun ζ => AuxNs5282.poly_of_complex_lem_4 hk _ _) (fun ζ => AuxNs5282.poly_eq_of_complex_lem_6 hk _ _)
    (hs _ ((h2 _ hm).mapsTo (mem_univ i)))
  obtain ⟨O, hO, hopen, h_step_28739⟩ := _root_.eventually_nhds_iff.1
    ((continuous_lem_19.continuousAt.eventually (ball_mem_nhds _ hr)).and
      (((mvpoly_eval_ne_zero_of_complex_lem_9 Δ).eventually_mem hξ).and ((eventually_all.2 hroots).and
        (eventually_all.2 fun i => eventually_all.2 fun j => (hg i j).eventually_analyticAt))))
  exact ⟨O, _, σ, g, h_step_28739, hopen, fun ζ h => (hO ζ h).1, fun ζ h => (hO ζ h).2.1, h1, h2,
    fun i ζ h => (hO ζ h).2.2.1 i, fun i j ζ h => ((hO ζ h).2.2.2 i j).differentiableAt.differentiableWithinAt⟩

omit [TopologicalSpace B] in
theorem eq_of_complex_lem_741 (z : B × ℂ × ℂ) : aux_sym_363 ((mvpolyComplexEvalDef_17 U u Δ).p z) = U.p z.1 := eq_of_complex_lem_77 _ _

theorem continuous_lem_2 (l : AuxNs263) (hU : U.mvpolyEvalDef_9) : ContinuousOn (mvpolyComplexEvalDef_17 U u Δ).p (mvpolyComplexEvalDef_17 U u Δ).Ω := by
  have h : ContinuousOn (fun z : B × ℂ × ℂ => U.p z.1) (mvpolyComplexEvalDef_17 U u Δ).Ω :=
    (l.aux_sym_8886 1 B U hU).1.comp continuous_fst.continuousOn fun z hz => hz.1
  exact continuousOn_pi.2 (Fin.forall_fin_two.2
    ⟨continuousOn_pi.1 h 0, (continuous_fst.comp continuous_snd).continuousOn⟩)

namespace AuxStruct170

theorem aux_eq_lem_16270 (h : AuxStruct170 u Δ O O₁ σ g) (a : Fin U.aux_sym_377 × Fin k) {ζ : AuxStruct22 2} (hζ : ζ ∈ O) :
    (mvpolyComplexEvalDef_17 U u Δ).p (aux_sym_38 σ g a ζ) = ζ :=
  funext (Fin.forall_fin_two.2 ⟨congrFun ((h.aux_sym_8886 a.1).2.2 _ (h.aux_sym_10392 ζ hζ)).2 0, rfl⟩)

theorem aux_lem_12942 (h : AuxStruct170 u Δ O O₁ σ g) (a : Fin U.aux_sym_377 × Fin k) : (mvpolyComplexEvalDef_17 U u Δ).auxDef_2664 O (aux_sym_38 σ g a) := by
  refine ⟨h.isOpen, ((h.aux_sym_8886 a.1).2.1.comp continuous_lem_19.continuousOn h.aux_sym_10392).prodMk
    ((continuous_apply 1).continuousOn.prodMk (h.differentiableOn _ _).continuousOn), fun ζ hζ =>
      ⟨⟨((h.aux_sym_8886 a.1).2.2 _ (h.aux_sym_10392 ζ hζ)).1, ?_, (h.roots a.1 ζ hζ).mapsTo (mem_univ a.2)⟩, h.aux_eq_lem_16270 a hζ⟩⟩
  exact (congrArg (MvPolynomial.eval · Δ) (h.aux_eq_lem_16270 a hζ)).trans_ne (h.eval_ne ζ hζ)

theorem eq_of_complex_lem_486 (h : AuxStruct170 u Δ O O₁ σ g) {z : B × ℂ × ℂ} (hz : z ∈ (mvpolyComplexEvalDef_17 U u Δ).Ω)
    (hO : (mvpolyComplexEvalDef_17 U u Δ).p z ∈ O) {i : Fin U.aux_sym_377} (hi : σ i (U.p z.1) = z.1) :
    ∃ j, aux_sym_38 σ g (i, j) ((mvpolyComplexEvalDef_17 U u Δ).p z) = z := by
  obtain ⟨j, -, hj⟩ := (h.roots i _ hO).surjOn (show z.2.2 ∈ _ by
    rw [mem_ofPred_eq, eq_of_complex_lem_741, hi]
    exact hz.2.2)
  exact ⟨j, Prod.ext ((congrArg (σ i) (eq_of_complex_lem_741 z)).trans hi) (Prod.ext rfl hj)⟩

theorem aux_lem_9526 (h : AuxStruct170 u Δ O O₁ σ g) {ζ : AuxStruct22 2} (hζ : ζ ∈ O) :
    BijOn (fun a => aux_sym_38 σ g a ζ) univ ((mvpolyComplexEvalDef_17 U u Δ).aux_sym_124 ζ) := by
  refine ⟨fun a _ => (h.aux_lem_12942 a).2.2 ζ hζ, ?_, ?_⟩
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - e
    obtain rfl : i = i' := (h.bijOn _ (h.aux_sym_10392 ζ hζ)).injOn (mem_univ i) (mem_univ i') (congrArg Prod.fst e)
    rw [(h.roots i ζ hζ).injOn (mem_univ j) (mem_univ j') (congrArg (fun z => z.2.2) e)]
  · rintro z ⟨hz, rfl⟩
    have hb := h.aux_sym_10392 _ hζ
    rw [eq_of_complex_lem_741] at hb
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hb).surjOn (show z.1 ∈ U.aux_sym_124 (U.p z.1) from ⟨hz.1, rfl⟩)
    obtain ⟨j, hj⟩ := h.eq_of_complex_lem_486 hz hζ hi
    exact ⟨(i, j), mem_univ _, hj⟩

theorem eventually_nhds_eq_lem_3 (h : AuxStruct170 u Δ O O₁ σ g) (l : AuxNs263) (hU : U.mvpolyEvalDef_9) (a : Fin U.aux_sym_377 × Fin k)
    {ζ : AuxStruct22 2} (hζ : ζ ∈ O) :
    ∀ᶠ z in 𝓝[(mvpolyComplexEvalDef_17 U u Δ).Ω] (aux_sym_38 σ g a ζ), aux_sym_38 σ g a ((mvpolyComplexEvalDef_17 U u Δ).p z) = z := by
  obtain ⟨i, j⟩ := a
  have h1 : Tendsto Prod.fst (𝓝[(mvpolyComplexEvalDef_17 U u Δ).Ω] (aux_sym_38 σ g (i, j) ζ)) (𝓝[U.Ω] (σ i (aux_sym_363 ζ))) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun z hz => hz.1
  have h2 : Tendsto (mvpolyComplexEvalDef_17 U u Δ).p (𝓝[(mvpolyComplexEvalDef_17 U u Δ).Ω] (aux_sym_38 σ g (i, j) ζ)) (𝓝 ζ) := by
    have := continuous_lem_2 l hU _ ((h.aux_lem_12942 (i, j)).2.2 ζ hζ).1
    rwa [ContinuousWithinAt, h.aux_eq_lem_16270 _ hζ] at this
  have h3 : ∀ᶠ z in 𝓝[(mvpolyComplexEvalDef_17 U u Δ).Ω] (aux_sym_38 σ g (i, j) ζ), ∀ j', j' ≠ j →
      g i j' ((mvpolyComplexEvalDef_17 U u Δ).p z) ≠ z.2.2 := by
    refine eventually_all.2 fun j' => eventually_imp_distrib_left.2 fun hj => ?_
    refine ((((h.differentiableOn i j').continuousOn.continuousAt (h.isOpen.mem_nhds hζ)).tendsto.comp h2).prodMk_nhds
      (continuous_snd.comp continuous_snd).continuousWithinAt).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds fun e => hj ?_)
    exact (h.roots i ζ hζ).injOn (mem_univ j') (mem_univ j) e
  filter_upwards [self_mem_nhdsWithin, h1.eventually ((l.aux_sym_8886 1 B U hU).2.2.2.1 O₁ _ (h.aux_sym_8886 i) _ (h.aux_sym_10392 ζ hζ)),
    h2.eventually (h.isOpen.mem_nhds hζ), h3] with z hz hi hO aux_sym_8036
  obtain ⟨j', hj'⟩ := h.eq_of_complex_lem_486 hz hO hi
  obtain rfl : j' = j := by_contra fun hj => aux_sym_8036 j' hj (congrArg (fun z => z.2.2) hj')
  exact hj'

end AuxStruct170

variable (l : AuxNs263) (hk : 0 < k) (hU : U.mvpolyEvalDef_9) (hu : ∀ p, U.aux_sym_8435 fun x => (u x).1 p) (hΔ : mvpolyComplexEvalDef_18 U u Δ)
  (h₀ : Δ ≠ 0)
include l hk hU hu hΔ h₀

theorem aux_lem_7686 : (mvpolyComplexEvalDef_17 U u Δ).mvpolyEvalDef_9 := by
  refine of_mvpoly_eventually_lem h₀ (fun z hz => hz.2.1) (continuous_lem_2 l hU) fun ξ hξ => ?_
  obtain ⟨O, O₁, σ, g, h_step_28739, h⟩ := complex_lem_196 l hk hU hu hΔ hξ
  exact ⟨_, inferInstance, O, aux_sym_38 σ g, h.isOpen, h_step_28739, h.aux_lem_12942, fun a ζ hζ => h.eventually_nhds_eq_lem_3 l hU a hζ,
    fun ζ hζ => h.aux_lem_9526 hζ⟩

theorem of_complex_deriv_lem_11 {F : B × ℂ × ℂ → ℂ} (hF : ∀ O O₁ (σ : Fin U.aux_sym_377 → AuxStruct22 1 → B) g a, AuxStruct170 u Δ O O₁ σ g →
    DifferentiableOn ℂ (F ∘ aux_sym_38 σ g a) O) : (mvpolyComplexEvalDef_17 U u Δ).aux_sym_8435 F := by
  refine ((l.aux_sym_8886 2 _ _ (aux_lem_7686 l hk hU hu hΔ h₀)).2.2.2.2.1 F).2 fun z hz => ?_
  obtain ⟨O, O₁, σ, g, hO, h⟩ := complex_lem_196 l hk hU hu hΔ hz.2.1
  obtain ⟨a, -, ha⟩ := (h.aux_lem_9526 hO).surjOn (show z ∈ _ from ⟨hz, rfl⟩)
  exact ⟨O, aux_sym_38 σ g a, h.aux_lem_12942 a, hO, ha, hF O O₁ σ g a h⟩

theorem aux_lem_21272 : (mvpolyComplexEvalDef_17 U u Δ).aux_sym_8435 fun z => z.2.2 :=
  of_complex_deriv_lem_11 l hk hU hu hΔ h₀ fun _ _ _ _ a h => h.differentiableOn a.1 a.2

theorem of_complex_lem_489 {f : B → ℂ} (hf : U.aux_sym_8435 f) : (mvpolyComplexEvalDef_17 U u Δ).aux_sym_8435 fun z => f z.1 :=
  of_complex_deriv_lem_11 l hk hU hu hΔ h₀ fun _ _ _ _ a h => (hf _ _ (h.aux_sym_8886 a.1)).comp
    (fun ζ _ => (complex_analytic_lem_93 ζ).differentiableAt.differentiableWithinAt) h.aux_sym_10392

end aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs672
