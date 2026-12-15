import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureSplittingNs

open Arithmetic2.MilnorWood

section Splitting
variable {E B ι : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : E → B} {O : Set B}
  {σ : ι → B → E}

structure PolynomialRingsSplittingNs (q : E → B) (O : Set B) (σ : ι → B → E) : Prop where
  isOpen : IsOpen O
  continuousOn_proj : ContinuousOn q (q ⁻¹' O)
  continuousOn : ∀ i, ContinuousOn (σ i) O
  isOpen_image : ∀ i, IsOpen (σ i '' O)
  bijOn : ∀ b ∈ O, BijOn (fun i => σ i b) univ (q ⁻¹' {b})

theorem PolynomialRingsSplittingNs.polynomial_rings_eq_lem_16 (h : PolynomialRingsSplittingNs q O σ) (i : ι) {b : B} (hb : b ∈ O) :
    q (σ i b) = b :=
  (h.bijOn b hb).mapsTo (mem_univ i)

theorem PolynomialRingsSplittingNs.polynomial_rings_eq_lem_50 (h : PolynomialRingsSplittingNs q O σ) : q ⁻¹' O = ⋃ i, σ i '' O := by
  ext x
  simp only [mem_preimage, mem_iUnion, mem_image]
  constructor
  · intro hx
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
    exact ⟨i, q x, hx, hi⟩
  · rintro ⟨i, b, hb, rfl⟩
    rwa [h.polynomial_rings_eq_lem_16 i hb]

theorem PolynomialRingsSplittingNs.polynomial_rings_prop_lem_1784 (h : PolynomialRingsSplittingNs q O σ) (i : ι) {O' : Set B}
    (h_eq_hyp_4800 : IsOpen O') (hs : O' ⊆ O) : IsOpen (σ i '' O') := by
  have e : σ i '' O' = σ i '' O ∩ q ⁻¹' O' := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hs hb, rfl⟩, by rwa [mem_preimage, h.polynomial_rings_eq_lem_16 i (hs hb)]⟩
    · rintro ⟨⟨b, hb, rfl⟩, hx⟩
      exact ⟨b, by rwa [mem_preimage, h.polynomial_rings_eq_lem_16 i hb] at hx, rfl⟩
  rw [e]
  refine (h.continuousOn_proj.mono ?_).isOpen_inter_preimage (h.isOpen_image i) h_eq_hyp_4800
  rw [h.polynomial_rings_eq_lem_50]
  exact subset_iUnion (fun i => σ i '' O) i

theorem PolynomialRingsSplittingNs.polynomial_rings_prop_lem_1994 (h : PolynomialRingsSplittingNs q O σ) {b : B} (hb : b ∈ O) :
    IsEvenlyCovered q b (q ⁻¹' {b}) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hmem (z : O × ι) : σ z.2 z.1 ∈ q ⁻¹' O := by
    rw [mem_preimage, h.polynomial_rings_eq_lem_16 z.2 z.1.2]
    exact z.1.2
  let G : O × ι → q ⁻¹' O := fun z => ⟨σ z.2 z.1, hmem z⟩
  have hbij : Function.Bijective G := by
    constructor
    · rintro ⟨⟨c, hc⟩, i⟩ ⟨⟨c', hc'⟩, j⟩ e
      have e' : σ i c = σ j c' := congrArg Subtype.val e
      obtain rfl : c = c' := by rw [← h.polynomial_rings_eq_lem_16 i hc, e', h.polynomial_rings_eq_lem_16 j hc']
      rw [(h.bijOn c hc).injOn (mem_univ i) (mem_univ j) e']
    · rintro ⟨x, hx⟩
      obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
      exact ⟨(⟨q x, hx⟩, i), Subtype.ext hi⟩
  have hcont : Continuous G := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_right.mpr fun i => ?_) _
    exact continuousOn_iff_continuous_domRestrict.mp (h.continuousOn i)
  have hopen : IsOpenMap G := by
    refine isOpenMap_prod_of_discrete_right.mpr fun i V hV => ?_
    have e : (fun c : O => G (c, i)) '' V = Subtype.val ⁻¹' (σ i '' (Subtype.val '' V)) := by
      ext x
      simp only [mem_image, mem_preimage, exists_exists_and_eq_and, G, Subtype.ext_iff]
    rw [e]
    exact (h.polynomial_rings_prop_lem_1784 i (h.isOpen.isOpenMap_subtype_val V hV)
      (Subtype.coe_image_subset O V)).preimage continuous_subtype_val
  let H : O × ι ≃ₜ q ⁻¹' O := (Equiv.ofBijective G hbij).toHomeomorphOfContinuousOpen hcont hopen
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ι)
    ⟨inferInstance, O, hb, h.isOpen, ?_, H.symm, fun x => ?_⟩
  · rw [h.polynomial_rings_eq_lem_50]
    exact isOpen_iUnion h.isOpen_image
  · obtain ⟨z, rfl⟩ := H.surjective x
    rw [H.symm_apply_apply]
    exact (h.polynomial_rings_eq_lem_16 z.2 z.1.2).symm

end Splitting


theorem polynomial_rings_prop_of_mvpoly_poly_lem_564 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} (hΔ : U.Δ ≠ 0)
    (h_step_hyp_61992 : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) (hp : ContinuousOn U.p U.Ω)
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (ι : Type) (_ : Finite ι) (O : Set (Space2 n))
      (σ : ι → Space2 n → X), IsOpen O ∧ ξ ∈ O ∧ (∀ i, U.IsDiffOnDiffMemPred O (σ i)) ∧
        (∀ i, ∀ ζ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ i ζ), σ i (U.p x) = x) ∧
        ∀ ζ ∈ O, BijOn (fun i => σ i ζ) univ (U.abs_le_lem_6 ζ)) : U.IsMvpolyPolyAbsNeZeroPred2 := by
  classical
  have hc : Continuous (U.Ω.domRestrict U.p) := continuousOn_iff_continuous_domRestrict.mp hp
  refine ⟨hΔ, h_step_hyp_61992, fun ξ hξ => ?_, fun ξ => ?_⟩
  · obtain ⟨ι, -, O, σ, hO, h_mem_hyp_2202, hs, hinv, hb⟩ := h ξ hξ
    let τ : ι → Space2 n → U.Ω := fun i ζ =>
      if hζ : ζ ∈ O then ⟨σ i ζ, ((hs i).2.2 ζ hζ).1⟩ else ⟨σ i ξ, ((hs i).2.2 ξ h_mem_hyp_2202).1⟩
    have hτ (i : ι) {ζ : Space2 n} (hζ : ζ ∈ O) : (τ i ζ : X) = σ i ζ :=
      congrArg Subtype.val (dite_eq_left hζ)
    refine PolynomialRingsSplittingNs.polynomial_rings_prop_lem_1994 (σ := τ) ⟨hO, hc.continuousOn, fun i => ?_, fun i => ?_,
      fun ζ hζ => ⟨fun i _ => ?_, fun i _ k _ e => ?_, fun x hx => ?_⟩⟩ h_mem_hyp_2202
    · exact IsInducing.subtypeVal.continuousOn_iff.mpr ((hs i).2.1.congr fun ζ hζ => hτ i hζ)
    · rw [isOpen_iff_mem_nhds]
      rintro _ ⟨ζ, hζ, rfl⟩
      have h₁ := hinv i ζ hζ
      rw [← hτ i hζ, nhdsWithin_eq_map_subtype_coe (τ i ζ).2, eventually_map] at h₁
      have h₂ : U.Ω.domRestrict U.p (τ i ζ) ∈ O := by
        change U.p (τ i ζ) ∈ O
        rwa [hτ i hζ, ((hs i).2.2 ζ hζ).2]
      filter_upwards [h₁, hc.continuousAt.preimage_mem_nhds (hO.mem_nhds h₂)] with x e hx
      exact ⟨U.p x, hx, Subtype.ext ((hτ i hx).trans e)⟩
    · change U.p (τ i ζ) = ζ
      rw [hτ i hζ, ((hs i).2.2 ζ hζ).2]
    · exact (hb ζ hζ).injOn (mem_univ i) (mem_univ k)
        ((hτ i hζ).symm.trans ((congrArg Subtype.val e).trans (hτ k hζ)))
    · obtain ⟨i, -, hi⟩ := (hb ζ hζ).surjOn (show x.1 ∈ U.abs_le_lem_6 ζ from ⟨x.2, hx⟩)
      exact ⟨i, mem_univ i, Subtype.ext ((hτ i hζ).trans hi)⟩
  · by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
    · refine (finite_empty).subset fun x hx => h_step_hyp_61992 x hx.1 ?_
      rwa [(hx.2 : U.p x = ξ)]
    · obtain ⟨ι, _, O, σ, -, h_mem_hyp_2202, -, -, hb⟩ := h ξ hξ
      rw [← (hb ξ h_mem_hyp_2202).image_eq]
      exact finite_univ.image _

theorem polynomial_rings_eq_of_mvpoly_poly_lem_526 {σ τ : Type} (v : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval v (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem mvpoly_poly_abs_exists_lem_12 {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (v : Space2 n)
    (core_arithmetic_eq_lem_15176 : MvPolynomial.eval v P ≠ 0) : ∃ r > 0, ball v r ⊆ {w | MvPolynomial.eval w P ≠ 0} :=
  Metric.isOpen_iff.mp (isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const) v core_arithmetic_eq_lem_15176

theorem convex_measure_mem_lem_290 {X : Type} (f : X → Space2 1) (x : X) : f x = fun _ => f x 0 := by
  funext i
  rw [Subsingleton.elim i 0]

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y] {C : MatrixLinearNs626 B 1} {T : MatrixLinearNs626 Y 2}
  {q : Y → B}

theorem mvpoly_poly_eq_lem_1444 (hS : PolynomialRingsNs1672 C T q) {y : Y} (hy : y ∈ T.Ω) : T.p y = ![C.p (q y) 0, T.p y 1] := by
  funext i
  fin_cases i
  · exact (hS.2.2.2.1 y hy).2
  · rfl

theorem mvpoly_poly_eq_lem_252 (x : B) (ζ : Space2 1) :
    MvPolynomial.eval ζ (mvpolyPolyAbsDef_26 C T q x).Δ = MvPolynomial.eval ![C.p x 0, ζ 0] T.Δ := by
  simp only [mvpolyPolyAbsDef_26]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_526]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> simp

theorem mvpoly_poly_prod_eq_lem_12 (F : MatrixLinearNs626 Y 1) (N : ℕ) (ζ : Space2 N) :
    MvPolynomial.eval ζ (power_2 F N).Δ = ∏ j, MvPolynomial.eval (fun _ => ζ j) F.Δ := by
  simp only [power_2, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  rfl

theorem mvpoly_poly_prop_lem_180 (N : ℕ) (ξ : Space2 (N + 1)) :
    MvPolynomial.eval ξ (IsMvpolyPolyAbsMemPred C T q N).Δ = MvPolynomial.eval (fun _ => ξ 0) C.Δ *
      ∏ j : Fin N, MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ := by
  simp only [IsMvpolyPolyAbsMemPred, map_mul, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> rfl

theorem mvpoly_poly_sum_eq_lem_36 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X (n + 1)) (c : ℂ) (v : Space2 n) :
    MvPolynomial.eval v (U.slice (Pi.single 0 c)).Δ = MvPolynomial.eval (Fin.cons c v) U.Δ := by
  simp only [MatrixLinearNs626.slice]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_526]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_ne_zero]


theorem convex_measure_eq_lem_100 (l : CoreArithmeticNs134) (hS : PolynomialRingsNs1672 C T q) {IsMatrixLinearEqPred1310 : Set (Space2 1)}
    {h_step_hyp_42540 : Fin C.deg_ne_lem → Space2 1 → B} (h_step_hyp_63108 : ∀ a, C.IsDiffOnDiffMemPred IsMatrixLinearEqPred1310 (h_step_hyp_42540 a))
    (h_mem_hyp_2310 : ∀ η ∈ IsMatrixLinearEqPred1310, BijOn (fun a => h_step_hyp_42540 a η) univ (C.abs_le_lem_6 η)) {submoduleDef_258 : Set (Space2 2)}
    {τ : Space2 2 → Y} (hτ : T.IsDiffOnDiffMemPred submoduleDef_258 τ) {w : Space2 2} (hw : w ∈ submoduleDef_258)
    (hw0 : (fun _ => w 0) ∈ IsMatrixLinearEqPred1310) : ∃ a, ∀ᶠ v in 𝓝 w, q (τ v) = h_step_hyp_42540 a (fun _ => v 0) := by
  obtain ⟨-, -, -, h_step_hyp_44032, -⟩ := l.deriv_sum_eq_of_analytic_lem 1 B C hS.1
  have hy := hτ.2.2 w hw
  have h_step_hyp_36240 : q (τ w) ∈ C.abs_le_lem_6 (fun _ => w 0) := by
    refine ⟨(hS.2.2.2.1 _ hy.1).1, ?_⟩
    rw [mem_preimage, mem_singleton_iff, convex_measure_mem_lem_290 C.p (q (τ w)), ← (hS.2.2.2.1 _ hy.1).2, hy.2]
  obtain ⟨a, -, ha⟩ := (h_mem_hyp_2310 _ hw0).surjOn h_step_hyp_36240
  refine ⟨a, ?_⟩
  have h1 := h_step_hyp_44032 IsMatrixLinearEqPred1310 (h_step_hyp_42540 a) (h_step_hyp_63108 a) _ hw0
  have ha' : h_step_hyp_42540 a (fun _ => w 0) = q (τ w) := ha
  rw [ha'] at h1
  have h_prod_mem_hyp_44 : submoduleDef_258 ∈ 𝓝 w := hτ.1.mem_nhds hw
  have h_eq_hyp_2388 : Tendsto τ (𝓝 w) (𝓝[T.Ω] (τ w)) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ.2.1.continuousAt h_prod_mem_hyp_44, Filter.mem_of_superset h_prod_mem_hyp_44
      fun v core_arithmetic_eq_lem_15176 => (hτ.2.2 v core_arithmetic_eq_lem_15176).1⟩
  have hqc : Tendsto (fun v => q (τ v)) (𝓝 w) (𝓝[C.Ω] (q (τ w))) :=
    tendsto_nhdsWithin_iff.2 ⟨((hS.2.2.1 _ hy.1).tendsto).comp h_eq_hyp_2388, Filter.mem_of_superset h_prod_mem_hyp_44
      fun v core_arithmetic_eq_lem_15176 => (hS.2.2.2.1 _ (hτ.2.2 v core_arithmetic_eq_lem_15176).1).1⟩
  filter_upwards [hqc.eventually h1, h_prod_mem_hyp_44] with v core_arithmetic_eq_lem_15176 h_step_hyp_49218
  rw [convex_measure_mem_lem_290 C.p (q (τ v)), ← (hS.2.2.2.1 _ (hτ.2.2 v h_step_hyp_49218).1).2, (hτ.2.2 v h_step_hyp_49218).2] at core_arithmetic_eq_lem_15176
  exact core_arithmetic_eq_lem_15176.symm

theorem cont_eq_lem_160 (N : ℕ) : Continuous fun ζ : Space2 (N + 1) => (fun _ : Fin 1 => ζ 0) :=
  continuous_pi fun _ => continuous_apply 0

theorem inj_eq_of_cont_lem {N : ℕ} (j : Fin N) : Continuous fun ζ : Space2 (N + 1) => ![ζ 0, ζ j.succ] := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply j.succ

theorem inj_lt_lem_34 {N : ℕ} (j : Fin N) : Function.Injective ![(0 : Fin (N + 1)), j.succ] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all
  exact absurd h.symm (Fin.succ_ne_zero j)


theorem convex_measure_prop_lem_314 (l : CoreArithmeticNs134) (hS : PolynomialRingsNs1672 C T q) (N : ℕ) :
    (IsMvpolyPolyAbsMemPred C T q N).IsMvpolyPolyAbsNeZeroPred2 := by
  classical
  obtain ⟨h_mvpoly_poly_ne_zero_hyp_6, -, hCs, h_step_hyp_44032, -⟩ := l.deriv_sum_eq_of_analytic_lem 1 B C hS.1
  obtain ⟨h_prime_mem_hyp_6, -, hTs, hTi, -⟩ := l.deriv_sum_eq_of_analytic_lem 2 Y T hS.2.1
  refine polynomial_rings_prop_of_mvpoly_poly_lem_564 ?_ (fun z hz => ?_) ?_ (fun ξ hξ => ?_)
  · simp only [IsMvpolyPolyAbsMemPred]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · exact fun h => hS.1.1 (MvPolynomial.rename_injective _
        (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
    · exact fun h => hS.2.1.1 (MvPolynomial.rename_injective _ (inj_lt_lem_34 j)
        (by rw [h, map_zero]))
  · rw [mvpoly_poly_prop_lem_180]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · have h := hS.1.2.1 _ hz.1
      rwa [convex_measure_mem_lem_290 C.p z.1] at h
    · have h := hS.2.1.2.1 _ (hz.2 j).1
      rw [mvpoly_poly_eq_lem_1444 hS (hz.2 j).1, (hz.2 j).2] at h
      exact h
  · refine continuousOn_pi.2 fun i => ?_
    induction i using Fin.cases with
    | zero =>
      show ContinuousOn (fun z : B × (Fin N → Y) => C.p z.1 0) (IsMvpolyPolyAbsMemPred C T q N).Ω
      exact (continuous_apply 0).comp_continuousOn
        (h_mvpoly_poly_ne_zero_hyp_6.comp continuous_fst.continuousOn fun z hz => hz.1)
    | succ j =>
      show ContinuousOn (fun z : B × (Fin N → Y) => T.p (z.2 j) 1) (IsMvpolyPolyAbsMemPred C T q N).Ω
      exact (continuous_apply 1).comp_continuousOn
        (h_prime_mem_hyp_6.comp ((continuous_apply j).comp continuous_snd).continuousOn fun z hz => (hz.2 j).1)
  rw [mvpoly_poly_prop_lem_180] at hξ
  have h_mem_hyp_1594 : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := left_ne_zero_of_mul hξ
  have h_mem_hyp_2226 (j : Fin N) : MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hξ) j (Finset.mem_univ j)
  obtain ⟨matrix_linear_eq_lem_5424, h_finrank_hyp, h_eq_hyp_1080⟩ := mvpoly_poly_abs_exists_lem_12 C.Δ _ h_mem_hyp_1594
  obtain ⟨h_step_hyp_42540, h_step_hyp_63108, h_mem_hyp_2310⟩ := hCs _ isOpen_ball (convex_ball _ _) h_eq_hyp_1080
  choose h_le_hyp_4554 h_mem_hyp_1330 h_step_hyp_9816 using fun j => mvpoly_poly_abs_exists_lem_12 T.Δ _ (h_mem_hyp_2226 j)
  choose h_eq_hyp_8406 h_step_hyp_59844 h_step_hyp_6868 using fun j => hTs _ isOpen_ball (convex_ball _ _) (h_step_hyp_9816 j)
  choose A hA using fun j k => convex_measure_eq_lem_100 l hS h_step_hyp_63108 h_mem_hyp_2310 (h_step_hyp_59844 j k) (mem_ball_self (h_mem_hyp_1330 j))
    (by simp only [Matrix.cons_val_zero]; exact mem_ball_self h_finrank_hyp)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) matrix_linear_eq_lem_5424 ∧
      ∀ j, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (h_le_hyp_4554 j) ∧
        ∀ k, q (h_eq_hyp_8406 j k ![ζ 0, ζ j.succ]) = h_step_hyp_42540 (A j k) (fun _ => ζ 0) := by
    have h0 : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) matrix_linear_eq_lem_5424 :=
      (cont_eq_lem_160 N).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self h_finrank_hyp))
    have hj : ∀ j, ∀ᶠ ζ in 𝓝 ξ, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (h_le_hyp_4554 j) := fun j =>
      (inj_eq_of_cont_lem j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (h_mem_hyp_1330 j)))
    have hk : ∀ j k, ∀ᶠ ζ in 𝓝 ξ, q (h_eq_hyp_8406 j k ![ζ 0, ζ j.succ]) = h_step_hyp_42540 (A j k) (fun _ => ζ 0) :=
      fun j k => by
        have h := ((inj_eq_of_cont_lem j).tendsto ξ).eventually (hA j k)
        simp only [Matrix.cons_val_zero] at h
        exact h
    exact h0.and (eventually_all.2 fun j => (hj j).and (eventually_all.2 (hk j)))
  obtain ⟨O, h_step_hyp_58366, hO, h_mem_hyp_2202⟩ := _root_.mem_nhds_iff.mp matrix_linear_eq_of_mvpoly_poly_lem_12
  let σ : {x : Fin C.deg_ne_lem × (Fin N → Fin T.deg_ne_lem) // ∀ j, A j (x.2 j) = x.1} →
      Space2 (N + 1) → B × (Fin N → Y) := fun i ζ =>
    (h_step_hyp_42540 i.1.1 (fun _ => ζ 0), fun j => h_eq_hyp_8406 j (i.1.2 j) ![ζ 0, ζ j.succ])
  have h_exists_hyp_148 : ∀ i, (IsMvpolyPolyAbsMemPred C T q N).IsDiffOnDiffMemPred O (σ i) := by
    intro i
    refine ⟨hO, ?_, fun ζ hζ => ?_⟩
    · exact ((h_step_hyp_63108 i.1.1).2.1.comp (cont_eq_lem_160 N).continuousOn fun ζ hζ => (h_step_hyp_58366 hζ).1).prodMk
        (continuousOn_pi.2 fun j => (h_step_hyp_59844 j (i.1.2 j)).2.1.comp (inj_eq_of_cont_lem j).continuousOn
          fun ζ hζ => ((h_step_hyp_58366 hζ).2 j).1)
    · obtain ⟨h0, hj⟩ := h_step_hyp_58366 hζ
      refine ⟨⟨((h_step_hyp_63108 _).2.2 _ h0).1, fun j => ⟨((h_step_hyp_59844 j _).2.2 _ (hj j).1).1, ?_⟩⟩, ?_⟩
      · change q (h_eq_hyp_8406 j (i.1.2 j) ![ζ 0, ζ j.succ]) = h_step_hyp_42540 i.1.1 (fun _ => ζ 0)
        rw [(hj j).2 (i.1.2 j), i.2 j]
      · have val_fld_5594 : C.p (h_step_hyp_42540 i.1.1 (fun _ => ζ 0)) = fun _ => ζ 0 := ((h_step_hyp_63108 _).2.2 _ h0).2
        have h_step_hyp_1460 : ∀ j, T.p (h_eq_hyp_8406 j (i.1.2 j) ![ζ 0, ζ j.succ]) = ![ζ 0, ζ j.succ] :=
          fun j => ((h_step_hyp_59844 j _).2.2 _ (hj j).1).2
        change Fin.cons (C.p (h_step_hyp_42540 i.1.1 (fun _ => ζ 0)) 0)
          (fun j => T.p (h_eq_hyp_8406 j (i.1.2 j) ![ζ 0, ζ j.succ]) 1) = ζ
        simp only [val_fld_5594, h_step_hyp_1460]
        exact Fin.cons_self_tail ζ
  refine ⟨_, inferInstance, O, σ, hO, h_mem_hyp_2202, h_exists_hyp_148, fun i ζ hζ => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨h0, hj⟩ := h_step_hyp_58366 hζ
    have e1 := h_step_hyp_44032 _ _ (h_step_hyp_63108 i.1.1) _ h0
    have e2 := fun j => hTi _ _ (h_step_hyp_59844 j (i.1.2 j)) _ (hj j).1
    have t1 : Tendsto Prod.fst (𝓝[(IsMvpolyPolyAbsMemPred C T q N).Ω] (σ i ζ)) (𝓝[C.Ω] (σ i ζ).1) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => hz.1⟩
    have t2 (j : Fin N) : Tendsto (fun z : B × (Fin N → Y) => z.2 j)
        (𝓝[(IsMvpolyPolyAbsMemPred C T q N).Ω] (σ i ζ)) (𝓝[T.Ω] ((σ i ζ).2 j)) :=
      tendsto_nhdsWithin_iff.2 ⟨(((continuous_apply j).comp continuous_snd).tendsto _).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => (hz.2 j).1⟩
    filter_upwards [t1.eventually e1, eventually_all.2 fun j => (t2 j).eventually (e2 j),
      eventually_mem_nhdsWithin] with z h1 h2 hz
    have h_step_hyp_21172 : (fun _ : Fin 1 => (IsMvpolyPolyAbsMemPred C T q N).p z 0) = C.p z.1 := (convex_measure_mem_lem_290 C.p z.1).symm
    have h_step_hyp_364 (j : Fin N) : ![(IsMvpolyPolyAbsMemPred C T q N).p z 0, (IsMvpolyPolyAbsMemPred C T q N).p z j.succ] =
        T.p (z.2 j) := by
      rw [mvpoly_poly_eq_lem_1444 hS (hz.2 j).1, (hz.2 j).2]
      rfl
    refine Prod.ext ?_ (funext fun j => ?_)
    · change h_step_hyp_42540 i.1.1 (fun _ => (IsMvpolyPolyAbsMemPred C T q N).p z 0) = z.1
      rw [h_step_hyp_21172]
      exact h1
    · change h_eq_hyp_8406 j (i.1.2 j) ![(IsMvpolyPolyAbsMemPred C T q N).p z 0, (IsMvpolyPolyAbsMemPred C T q N).p z j.succ] = z.2 j
      rw [h_step_hyp_364 j]
      exact h2 j
  · obtain ⟨h0, hj⟩ := h_step_hyp_58366 hζ
    refine ⟨fun i _ => ((h_exists_hyp_148 i).2.2 ζ hζ), fun i _ i' _ e => ?_, fun z hz => ?_⟩
    · have matrix_linear_eq_lem_13958 : i.1.1 = i'.1.1 :=
        (h_mem_hyp_2310 _ h0).injOn (mem_univ _) (mem_univ _) (congrArg Prod.fst e)
      have mvpolyPolyDef_862 : ∀ j, i.1.2 j = i'.1.2 j := fun j =>
        (h_step_hyp_6868 j _ (hj j).1).injOn (mem_univ _) (mem_univ _) (congrFun (congrArg Prod.snd e) j)
      exact Subtype.ext (Prod.ext matrix_linear_eq_lem_13958 (funext mvpolyPolyDef_862))
    · have h_norm_lt_hyp_2 : (IsMvpolyPolyAbsMemPred C T q N).p z = ζ := hz.2
      have hp0 : C.p z.1 = fun _ => ζ 0 := by
        rw [convex_measure_mem_lem_290 C.p z.1, ← h_norm_lt_hyp_2]
        rfl
      have hpj : ∀ j, T.p (z.2 j) = ![ζ 0, ζ j.succ] := fun j => by
        rw [mvpoly_poly_eq_lem_1444 hS (hz.1.2 j).1, (hz.1.2 j).2, ← h_norm_lt_hyp_2]
        rfl
      obtain ⟨a, -, ha⟩ := (h_mem_hyp_2310 _ h0).surjOn ⟨hz.1.1, hp0⟩
      choose k _ hk using fun j => (h_step_hyp_6868 j _ (hj j).1).surjOn ⟨(hz.1.2 j).1, hpj j⟩
      have hcomp : ∀ j, A j (k j) = a := fun j => (h_mem_hyp_2310 _ h0).injOn (mem_univ _) (mem_univ _)
        (((hj j).2 (k j)).symm.trans ((congrArg q (hk j)).trans ((hz.1.2 j).2.trans ha.symm)))
      exact ⟨⟨(a, k), hcomp⟩, mem_univ _, Prod.ext ha (funext hk)⟩


theorem convex_measure_prop_lem_60 (l : CoreArithmeticNs134) (hS : PolynomialRingsNs1672 C T q) {x : B} (hx : x ∈ C.Ω) :
    (mvpolyPolyAbsDef_26 C T q x).IsMvpolyPolyAbsNeZeroPred2 := by
  classical
  obtain ⟨-, -, hCs, -, -⟩ := l.deriv_sum_eq_of_analytic_lem 1 B C hS.1
  obtain ⟨h_prime_mem_hyp_6, -, hTs, hTi, -⟩ := l.deriv_sum_eq_of_analytic_lem 2 Y T hS.2.1
  have hcx : C.p x = fun _ => C.p x 0 := convex_measure_mem_lem_290 C.p x
  refine polynomial_rings_prop_of_mvpoly_poly_lem_564 (hS.2.2.2.2 x hx) (fun y hy => ?_) ?_ (fun η hη => ?_)
  · rw [mvpoly_poly_eq_lem_252]
    have h := hS.2.1.2.1 y hy.1
    rw [mvpoly_poly_eq_lem_1444 hS hy.1, hy.2] at h
    exact h
  · exact continuousOn_pi.2 fun _ =>
      (continuous_apply 1).comp_continuousOn (h_prime_mem_hyp_6.mono fun y hy => hy.1)
  · rw [mvpoly_poly_eq_lem_252] at hη
    obtain ⟨matrix_linear_eq_lem_5424, h_finrank_hyp, h_eq_hyp_1080⟩ := mvpoly_poly_abs_exists_lem_12 C.Δ (fun _ => C.p x 0)
      (by rw [← hcx]; exact hS.1.2.1 x hx)
    obtain ⟨h_step_hyp_42540, h_step_hyp_63108, h_mem_hyp_2310⟩ := hCs _ isOpen_ball (convex_ball _ _) h_eq_hyp_1080
    obtain ⟨h_le_hyp_4554, h_mem_hyp_1330, h_step_hyp_9816⟩ := mvpoly_poly_abs_exists_lem_12 T.Δ ![C.p x 0, η 0] hη
    obtain ⟨h_eq_hyp_8406, h_step_hyp_59844, h_step_hyp_6868⟩ := hTs _ isOpen_ball (convex_ball _ _) h_step_hyp_9816
    have hc0 : (fun _ : Fin 1 => C.p x 0) ∈ ball (fun _ : Fin 1 => C.p x 0) matrix_linear_eq_lem_5424 := mem_ball_self h_finrank_hyp
    obtain ⟨a0, -, ha0⟩ := (h_mem_hyp_2310 _ hc0).surjOn (show x ∈ C.abs_le_lem_6 (fun _ => C.p x 0) from ⟨hx, hcx⟩)
    choose A hA using fun k =>
      convex_measure_eq_lem_100 l hS h_step_hyp_63108 h_mem_hyp_2310 (h_step_hyp_59844 k) (mem_ball_self h_mem_hyp_1330) (by simpa using hc0)
    have hρ : Continuous fun ζ : Space2 1 => ![C.p x 0, ζ 0] := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_apply 0
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] h_le_hyp_4554 ∧
        ∀ k, q (h_eq_hyp_8406 k ![C.p x 0, ζ 0]) = h_step_hyp_42540 (A k) (fun _ => C.p x 0) := by
      have h1 : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] h_le_hyp_4554 :=
        hρ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self h_mem_hyp_1330))
      refine h1.and (eventually_all.2 fun k => ?_)
      simpa using (hρ.tendsto η).eventually (hA k)
    obtain ⟨O, h_step_hyp_58366, hO, h_mem_hyp_1348⟩ := _root_.mem_nhds_iff.mp matrix_linear_eq_of_mvpoly_poly_lem_12
    have h_exists_hyp_148 : ∀ k : {k : Fin T.deg_ne_lem // A k = a0},
        (mvpolyPolyAbsDef_26 C T q x).IsDiffOnDiffMemPred O (fun ζ => h_eq_hyp_8406 k.1 ![C.p x 0, ζ 0]) := by
      intro k
      refine ⟨hO, (h_step_hyp_59844 k.1).2.1.comp hρ.continuousOn fun ζ hζ => (h_step_hyp_58366 hζ).1, fun ζ hζ => ?_⟩
      have hm := (h_step_hyp_59844 k.1).2.2 _ (h_step_hyp_58366 hζ).1
      refine ⟨⟨hm.1, ?_⟩, ?_⟩
      · rw [(h_step_hyp_58366 hζ).2 k.1, k.2]
        exact ha0
      · funext i
        rw [Subsingleton.elim i 0]
        show T.p (h_eq_hyp_8406 k.1 ![C.p x 0, ζ 0]) 1 = ζ 0
        rw [hm.2]
        rfl
    refine ⟨{k : Fin T.deg_ne_lem // A k = a0}, inferInstance, O, fun k ζ => h_eq_hyp_8406 k.1 ![C.p x 0, ζ 0], hO,
      h_mem_hyp_1348, h_exists_hyp_148, fun k ζ hζ => ?_, fun ζ hζ => ?_⟩
    · have e := hTi _ _ (h_step_hyp_59844 k.1) _ (h_step_hyp_58366 hζ).1
      filter_upwards [nhdsWithin_mono _ (fun y hy => hy.1) e, eventually_mem_nhdsWithin]
        with y h1 hy
      have hpy : T.p y = ![C.p x 0, T.p y 1] := by
        have h := mvpoly_poly_eq_lem_1444 hS hy.1
        rwa [hy.2] at h
      show h_eq_hyp_8406 k.1 ![C.p x 0, T.p y 1] = y
      rw [← hpy]
      exact h1
    · refine ⟨fun k _ => ⟨((h_exists_hyp_148 k).2.2 ζ hζ).1, ((h_exists_hyp_148 k).2.2 ζ hζ).2⟩,
        fun k _ k' _ e => Subtype.ext ((h_step_hyp_6868 _ (h_step_hyp_58366 hζ).1).injOn (mem_univ _) (mem_univ _) e),
        fun y hy => ?_⟩
      have hp : (mvpolyPolyAbsDef_26 C T q x).p y = ζ := hy.2
      have hyp : T.p y = ![C.p x 0, ζ 0] := by
        rw [mvpoly_poly_eq_lem_1444 hS hy.1.1, hy.1.2, ← hp]
        rfl
      obtain ⟨k, -, hk⟩ := (h_step_hyp_6868 _ (h_step_hyp_58366 hζ).1).surjOn ⟨hy.1.1, hyp⟩
      have h_step_hyp_62032 : A k = a0 := (h_mem_hyp_2310 _ hc0).injOn (mem_univ _) (mem_univ _)
        (((h_step_hyp_58366 hζ).2 k).symm.trans ((congrArg q hk).trans (hy.1.2.trans ha0.symm)))
      exact ⟨⟨k, h_step_hyp_62032⟩, mem_univ _, hk⟩

theorem convex_measure_prop_lem_1414 (l : CoreArithmeticNs134) {F : MatrixLinearNs626 Y 1} (hF : F.IsMvpolyPolyAbsNeZeroPred2) (N : ℕ) :
    (power_2 F N).IsMvpolyPolyAbsNeZeroPred2 := by
  classical
  obtain ⟨h_step_hyp_38824, -, hFs, hFi, -⟩ := l.deriv_sum_eq_of_analytic_lem 1 Y F hF
  refine polynomial_rings_prop_of_mvpoly_poly_lem_564 ?_ (fun y hy => ?_) ?_ (fun ζ hζ => ?_)
  · simp only [power_2]
    exact Finset.prod_ne_zero_iff.mpr fun j _ h => hF.1 (MvPolynomial.rename_injective _
      (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
  · rw [mvpoly_poly_prod_eq_lem_12]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have h := hF.2.1 _ (hy j)
    rw [convex_measure_mem_lem_290 F.p (y j)] at h
    exact h
  · exact continuousOn_pi.2 fun j => (continuous_apply 0).comp_continuousOn
      (h_step_hyp_38824.comp (continuous_apply j).continuousOn fun y hy => hy j)
  · rw [mvpoly_poly_prod_eq_lem_12] at hζ
    have h_mvpoly_poly_hyp_132 : ∀ j, MvPolynomial.eval (fun _ => ζ j) F.Δ ≠ 0 := fun j =>
      Finset.prod_ne_zero_iff.mp hζ j (Finset.mem_univ j)
    choose r hr hr' using fun j => mvpoly_poly_abs_exists_lem_12 F.Δ _ (h_mvpoly_poly_hyp_132 j)
    choose h_step_hyp_36522 h_le_hyp_18 hbF using fun j => hFs _ isOpen_ball (convex_ball _ _) (hr' j)
    have hcj : ∀ j : Fin N, Continuous fun ζ' : Space2 N => (fun _ : Fin 1 => ζ' j) := fun j =>
      continuous_pi fun _ => continuous_apply j
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ ζ' in 𝓝 ζ, ∀ j, (fun _ : Fin 1 => ζ' j) ∈ ball (fun _ : Fin 1 => ζ j) (r j) :=
      eventually_all.2 fun j =>
        (hcj j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr j)))
    obtain ⟨O, h_step_hyp_58366, hO, h_mem_hyp_3624⟩ := _root_.mem_nhds_iff.mp matrix_linear_eq_of_mvpoly_poly_lem_12
    have h_exists_hyp_148 : ∀ k : Fin N → Fin F.deg_ne_lem,
        (power_2 F N).IsDiffOnDiffMemPred O (fun ζ' j => h_step_hyp_36522 j (k j) (fun _ => ζ' j)) := by
      intro k
      refine ⟨hO, continuousOn_pi.2 fun j => (h_le_hyp_18 j (k j)).2.1.comp (hcj j).continuousOn
        fun ζ' h => h_step_hyp_58366 h j, fun ζ' h => ⟨fun j => ((h_le_hyp_18 j (k j)).2.2 _ (h_step_hyp_58366 h j)).1,
        funext fun j => ?_⟩⟩
      show F.p (h_step_hyp_36522 j (k j) (fun _ => ζ' j)) 0 = ζ' j
      rw [((h_le_hyp_18 j (k j)).2.2 _ (h_step_hyp_58366 h j)).2]
    refine ⟨Fin N → Fin F.deg_ne_lem, inferInstance, O, fun k ζ' j => h_step_hyp_36522 j (k j) (fun _ => ζ' j), hO,
      h_mem_hyp_3624, h_exists_hyp_148, fun k ζ' h => ?_, fun ζ' h => ?_⟩
    · have e : ∀ j, ∀ᶠ y in 𝓝[(power_2 F N).Ω] (fun j => h_step_hyp_36522 j (k j) (fun _ => ζ' j)),
          h_step_hyp_36522 j (k j) (F.p (y j)) = y j := by
        intro j
        have t : Tendsto (fun y : Fin N → Y => y j)
            (𝓝[(power_2 F N).Ω] (fun j => h_step_hyp_36522 j (k j) (fun _ => ζ' j)))
            (𝓝[F.Ω] (h_step_hyp_36522 j (k j) (fun _ => ζ' j))) :=
          tendsto_nhdsWithin_iff.2 ⟨((continuous_apply j).tendsto _).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun y hy => hy j⟩
        exact t.eventually (hFi _ _ (h_le_hyp_18 j (k j)) _ (h_step_hyp_58366 h j))
      filter_upwards [eventually_all.2 e] with y hy
      funext j
      show h_step_hyp_36522 j (k j) (fun _ => F.p (y j) 0) = y j
      rw [← convex_measure_mem_lem_290 F.p (y j)]
      exact hy j
    · refine ⟨fun k _ => (h_exists_hyp_148 k).2.2 ζ' h, fun k _ k' _ e => funext fun j =>
        (hbF j _ (h_step_hyp_58366 h j)).injOn (mem_univ _) (mem_univ _) (congrFun e j), fun y hy => ?_⟩
      have hp : (power_2 F N).p y = ζ' := hy.2
      have h_step_hyp_59288 : ∀ j, y j ∈ F.abs_le_lem_6 (fun _ => ζ' j) := fun j => by
        refine ⟨hy.1 j, ?_⟩
        show F.p (y j) = fun _ => ζ' j
        rw [convex_measure_mem_lem_290 F.p (y j), ← hp]
        rfl
      choose k _ hk using fun j => (hbF j _ (h_step_hyp_58366 h j)).surjOn (h_step_hyp_59288 j)
      exact ⟨k, mem_univ _, funext hk⟩


theorem convex_measure_prop_of_cont_measurable_lem (l : CoreArithmeticNs134) {n : ℕ} {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X n}
    (hU : U.IsMvpolyPolyAbsNeZeroPred2) {G : X → ℝ≥0∞} (hG : ContinuousOn G U.Ω) :
    Measurable fun ξ => ∑' x : U.abs_le_lem_6 ξ, G x := by
  let : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := (l.mass n X U hU).1.2.2.2
  exact (h G (continuousOn_iff_continuous_domRestrict.mp hG).measurable).1

theorem convex_measure_iff_lem_226 {N : ℕ} (t : ℂ) (ζ : Space2 N) (z : B × (Fin N → Y)) :
    z ∈ (IsMvpolyPolyAbsMemPred C T q N).abs_le_lem_6 (Fin.cons t ζ) ↔
      z.1 ∈ C.abs_le_lem_6 (fun _ => t) ∧ z.2 ∈ (power_2 (mvpolyPolyAbsDef_26 C T q z.1) N).abs_le_lem_6 ζ := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h_eq_hyp_9622 : Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : Space2 (N + 1)) := h3
    rw [Fin.cons_inj] at h_eq_hyp_9622
    exact ⟨⟨h1, show C.p z.1 = fun _ => t by rw [convex_measure_mem_lem_290 C.p z.1, h_eq_hyp_9622.1]⟩, fun j => h2 j, h_eq_hyp_9622.2⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    refine ⟨⟨h1, fun j => h2 j⟩, ?_⟩
    show Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : Space2 (N + 1))
    rw [Fin.cons_inj]
    exact ⟨congrFun h3 0, h4⟩

theorem convex_measure_prop_of_sum_lem_4 {N : ℕ} (t : ℂ) (ζ : Space2 N) (G : B × (Fin N → Y) → ℝ≥0∞) :
    ∑' z : (IsMvpolyPolyAbsMemPred C T q N).abs_le_lem_6 (Fin.cons t ζ), G z =
      ∑' x : C.abs_le_lem_6 (fun _ => t), ∑' y : (power_2 (mvpolyPolyAbsDef_26 C T q x) N).abs_le_lem_6 ζ, G (x, y) := by
  let e : (IsMvpolyPolyAbsMemPred C T q N).abs_le_lem_6 (Fin.cons t ζ) ≃
      Σ x : C.abs_le_lem_6 (fun _ => t), (power_2 (mvpolyPolyAbsDef_26 C T q x) N).abs_le_lem_6 ζ :=
    { toFun := fun z => ⟨⟨z.1.1, ((convex_measure_iff_lem_226 t ζ z.1).1 z.2).1⟩,
        ⟨z.1.2, ((convex_measure_iff_lem_226 t ζ z.1).1 z.2).2⟩⟩
      invFun := fun w => ⟨(w.1.1, w.2.1), (convex_measure_iff_lem_226 t ζ _).2 ⟨w.1.2, w.2.2⟩⟩
      left_inv := fun z => rfl
      right_inv := fun w => rfl }
  exact (e.symm.tsum_eq (fun z => G z)).symm.trans (ENNReal.tsum_sigma'
    (fun w : Σ x : C.abs_le_lem_6 (fun _ => t), (power_2 (mvpolyPolyAbsDef_26 C T q x) N).abs_le_lem_6 ζ => G (w.1.1, w.2.1)))

theorem convex_measure_eq_of_cont_sum_lem_2 (l : CoreArithmeticNs134) (hS : PolynomialRingsNs1672 C T q) {N : ℕ}
    {G : B × (Fin N → Y) → ℝ≥0∞} (hG : ContinuousOn G (IsMvpolyPolyAbsMemPred C T q N).Ω) (t : ℂ) :
    ∫⁻ ζ, ∑' z : (IsMvpolyPolyAbsMemPred C T q N).abs_le_lem_6 (Fin.cons t ζ), G z =
      ∑' x : C.abs_le_lem_6 (fun _ => t), (power_2 (mvpolyPolyAbsDef_26 C T q x) N).mass_2 fun y => G (x, y) := by
  have : Countable (C.abs_le_lem_6 fun _ => t) := (hS.1.2.2.2 _).countable.to_subtype
  have hm : ∀ x : C.abs_le_lem_6 (fun _ => t),
      AEMeasurable (fun ζ => ∑' y : (power_2 (mvpolyPolyAbsDef_26 C T q x) N).abs_le_lem_6 ζ, G (x, y)) := fun x =>
    (convex_measure_prop_of_cont_measurable_lem l (convex_measure_prop_lem_1414 l (convex_measure_prop_lem_60 l hS x.2.1) N)
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨x.2.1, fun j => hy j⟩)).aemeasurable
  calc ∫⁻ ζ, ∑' z : (IsMvpolyPolyAbsMemPred C T q N).abs_le_lem_6 (Fin.cons t ζ), G z
      = ∫⁻ ζ, ∑' x : C.abs_le_lem_6 (fun _ => t),
          ∑' y : (power_2 (mvpolyPolyAbsDef_26 C T q x) N).abs_le_lem_6 ζ, G (x, y) :=
        lintegral_congr fun ζ => convex_measure_prop_of_sum_lem_4 t ζ G
    _ = _ := lintegral_tsum hm


theorem convex_measure_eq_of_cont_lem_58 (l : CoreArithmeticNs134) (hS : PolynomialRingsNs1672 C T q) (N : ℕ) {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (IsMvpolyPolyAbsMemPred C T q N).Ω) :
    (IsMvpolyPolyAbsMemPred C T q N).mass_2 G =
      C.mass_2 fun x => (power_2 (mvpolyPolyAbsDef_26 C T q x) N).mass_2 fun y => G (x, y) := by
  set S : Space2 (N + 1) → ℝ≥0∞ := fun ξ => ∑' z : (IsMvpolyPolyAbsMemPred C T q N).abs_le_lem_6 ξ, G z with h_step_hyp_43226
  have hmeas : Measurable S := convex_measure_prop_of_cont_measurable_lem l (convex_measure_prop_lem_314 l hS N) hG
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have he : MeasurePreserving e (volume : Measure (Space2 (N + 1)))
      (volume : Measure (ℂ × Space2 N)) := volume_preserving_piFinSuccAbove (fun _ => ℂ) 0
  have hsymm : ∀ w : ℂ × Space2 N, e.symm w = Fin.cons w.1 w.2 := fun w => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  let e1 := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he1 : MeasurePreserving e1 (volume : Measure (Space2 1)) (volume : Measure ℂ) :=
    volume_preserving_funUnique (Fin 1) ℂ
  have h1 : (IsMvpolyPolyAbsMemPred C T q N).mass_2 G = ∫⁻ w : ℂ × Space2 N, S (e.symm w) :=
    (he.symm.lintegral_comp_emb e.symm.measurableEmbedding S).symm
  rw [h1, Measure.volume_eq_prod, lintegral_prod (fun w : ℂ × Space2 N => S (e.symm w))
    (hmeas.comp e.symm.measurable).aemeasurable]
  rw [MatrixLinearNs626.mass_2, ← he1.symm.lintegral_comp_emb e1.symm.measurableEmbedding]
  refine lintegral_congr fun t => ?_
  simp only [hsymm, h_step_hyp_43226]
  exact convex_measure_eq_of_cont_sum_lem_2 l hS hG t

theorem convex_measure_eq_lem_3858 {N : ℕ} (c : ℂ) (ζ : Space2 N) :
    ((IsMvpolyPolyAbsMemPred C T q N).slice (Pi.single 0 c)).abs_le_lem_6 ζ =
      (IsMvpolyPolyAbsMemPred C T q N).abs_le_lem_6 (Fin.cons c ζ) := by
  have key : ∀ v : Space2 (N + 1), v = Fin.cons c ζ ↔ v 0 = c ∧ Fin.tail v = ζ := fun v => by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, ht⟩
      rw [← Fin.cons_self_tail v, h0, ht]
  ext z
  simp only [MatrixLinearNs626.abs_le_lem_6, MatrixLinearNs626.slice, mem_inter_iff, mem_preimage, mem_singleton_iff,
    mem_ofPred_eq, key]
  simp [Fin.succ_ne_zero, and_assoc]

theorem convex_measure_eq_of_cont_sum_lem (l : CoreArithmeticNs134) (hS : PolynomialRingsNs1672 C T q) {N : ℕ} {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (IsMvpolyPolyAbsMemPred C T q N).Ω) (x : B) :
    ((IsMvpolyPolyAbsMemPred C T q N).slice (Pi.single 0 (C.p x 0))).mass_2 G =
      ∑' x' : C.abs_le_lem_6 (C.p x), (power_2 (mvpolyPolyAbsDef_26 C T q x') N).mass_2 fun y => G (x', y) := by
  have hf : C.abs_le_lem_6 (C.p x) = C.abs_le_lem_6 (fun _ => C.p x 0) := congrArg C.abs_le_lem_6 (convex_measure_mem_lem_290 C.p x)
  rw [hf]
  calc ((IsMvpolyPolyAbsMemPred C T q N).slice (Pi.single 0 (C.p x 0))).mass_2 G
      = ∫⁻ ζ, ∑' z : (IsMvpolyPolyAbsMemPred C T q N).abs_le_lem_6 (Fin.cons (C.p x 0) ζ), G z :=
        lintegral_congr fun ζ => by rw [convex_measure_eq_lem_3858]
    _ = _ := convex_measure_eq_of_cont_sum_lem_2 l hS hG (C.p x 0)

theorem convex_measure_ne_zero_lem_114 (hS : PolynomialRingsNs1672 C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω) :
    ((IsMvpolyPolyAbsMemPred C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : Space2 1, MvPolynomial.eval v (mvpolyPolyAbsDef_26 C T q x).Δ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hS.2.2.2.2 x hx (MvPolynomial.funext fun v => by rw [h v, map_zero])
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin N => v 0)) h0
  rw [mvpoly_poly_sum_eq_lem_36, map_zero, mvpoly_poly_prop_lem_180] at h1
  rw [mvpoly_poly_eq_lem_252] at core_arithmetic_eq_lem_15176
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_) h1
  · simp only [Fin.cons_zero]
    rw [← convex_measure_mem_lem_290 C.p x]
    exact hS.1.2.1 x hx
  · simpa using core_arithmetic_eq_lem_15176

theorem convex_measure_eq_lem_2814 (l : CoreArithmeticNs134) (hS : PolynomialRingsNs1672 C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω)
    {F : B × (Fin N → Y) → ℂ} (hF : (IsMvpolyPolyAbsMemPred C T q N).ComplexAnalyticNs154 F) :
    (power_2 (mvpolyPolyAbsDef_26 C T q x) N).ComplexAnalyticNs154 fun y => F (x, y) := by
  have polynomial_rings_eq_lem_5442 := ((l.slice N _ (IsMvpolyPolyAbsMemPred C T q N) (convex_measure_prop_lem_314 l hS N)).2 _
    (convex_measure_ne_zero_lem_114 hS hx)).2.2.1 F hF
  intro O σ hσ
  refine polynomial_rings_eq_lem_5442 O (fun ζ => (x, σ ζ)) ⟨hσ.1, continuousOn_const.prodMk hσ.2.1, fun ζ hζ => ?_⟩
  refine ⟨⟨⟨hx, fun j => (hσ.2.2 ζ hζ).1 j⟩, ?_⟩, (hσ.2.2 ζ hζ).2⟩
  simp [IsMvpolyPolyAbsMemPred, Fin.succ_ne_zero]

theorem ideal_exists_of_prime_lem : IsLinearRecurrenceEqPred2 := by
  intro l N B Y _ _ C T q hS
  exact ⟨convex_measure_prop_lem_314 l hS N, fun G hG => convex_measure_eq_of_cont_lem_58 l hS N hG, fun x hx =>
    ⟨convex_measure_prop_lem_60 l hS hx, convex_measure_prop_lem_1414 l (convex_measure_prop_lem_60 l hS hx) N, convex_measure_ne_zero_lem_114 hS hx,
      fun F hF => convex_measure_eq_lem_2814 l hS hx hF, fun G hG => convex_measure_eq_of_cont_sum_lem l hS hG x⟩⟩

end ConvexMeasureSplittingNs

theorem ConvexMeasureSplittingNs : IsLinearRecurrenceEqPred2 := by
  exact ConvexMeasureSplittingNs.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
