import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs1102

open Hyperbolic (Space2)
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ} {C : CoreArithmeticNs1474 Y n}

lemma cont_iff_lem_2 {O : Set (Space2 n)} {σ : Space2 n → Y} : C.IsDiffOnDiffMemPred O σ ↔
    IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ := Iff.rfl

lemma cont_prop_lem_14 {O : Set (Space2 n)} {σ : Space2 n → Y} (h : C.IsDiffOnDiffMemPred O σ) {ξ : Space2 n}
    (hξ : ξ ∈ O) : ContinuousAt σ ξ := by
  obtain ⟨h1, -, h3, -⟩ := cont_iff_lem_2.1 h
  exact h3.continuousAt (h1.mem_nhds hξ)

lemma convex_measure_eventually_lem_122 {O : Set (Space2 n)} {σ : Space2 n → Y} (h : C.IsDiffOnDiffMemPred O σ) {ξ : Space2 n}
    (hξ : ξ ∈ O) : ∀ᶠ η in 𝓝 ξ, η ∈ O ∧ C.p (σ η) = η := by
  obtain ⟨h1, -, -, h4⟩ := cont_iff_lem_2.1 h
  exact (show ∀ᶠ η in 𝓝 ξ, η ∈ O from h1.mem_nhds hξ).mono fun η hη => ⟨hη, h4 η hη⟩

lemma convex_measure_mem_lem_218 {O : Set (Space2 n)} {σ : Space2 n → Y} (h : C.IsDiffOnDiffMemPred O σ) {ξ : Space2 n}
    (hξ : ξ ∈ O) : σ ξ ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2 := by
  obtain ⟨-, h2, -, h4⟩ := cont_iff_lem_2.1 h
  show C.p (σ ξ) ∈ C.base
  rw [h4 ξ hξ]
  exact h2 hξ

lemma convex_measure_eq_of_cont_lem_14 (hC : C.CoreArithmeticNs3170) {y : Y} (hy : y ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2) {τ : Space2 n → Y} {ξ : Space2 n}
    (hc : ContinuousAt τ ξ) (h0 : τ ξ = y) (hp : ∀ᶠ η in 𝓝 ξ, C.p (τ η) = η) :
    C.sec y =ᶠ[𝓝 ξ] τ := by
  subst h0
  have h1 : ∀ᶠ η in 𝓝 ξ, C.sec (τ ξ) (C.p (τ η)) = τ η := hc.eventually (hC.sec _ hy).2
  filter_upwards [h1, hp] with η h1 hp
  rw [hp] at h1
  exact h1

lemma convex_measure_eq_lem_7220 (hC : C.CoreArithmeticNs3170) {O : Set (Space2 n)} {σ : Space2 n → Y} (h : C.IsDiffOnDiffMemPred O σ)
    {ξ : Space2 n} (hξ : ξ ∈ O) : C.sec (σ ξ) =ᶠ[𝓝 ξ] σ :=
  convex_measure_eq_of_cont_lem_14 hC (convex_measure_mem_lem_218 h hξ) (cont_prop_lem_14 h hξ) rfl ((convex_measure_eventually_lem_122 h hξ).mono fun _ h => h.2)

omit [MeasurableSpace Y] in
lemma convex_measure_eventually_of_cont_lem_2 [T2Space Y] {τ τ' : Space2 n → Y} {ξ : Space2 n} (hc : ContinuousAt τ ξ)
    (hc' : ContinuousAt τ' ξ) (coeff_ne_zero_of_val_lem : τ ξ ≠ τ' ξ) : ∀ᶠ η in 𝓝 ξ, τ η ≠ τ' η := by
  obtain ⟨u, v, hu, core_arithmetic_eq_lem_15176, huv⟩ := t2_separation_nhds coeff_ne_zero_of_val_lem
  filter_upwards [hc.eventually hu, hc'.eventually core_arithmetic_eq_lem_15176] with η h1 h2
  exact huv.ne_of_mem h1 h2

lemma convex_measure_exists_lem_550 (hC : C.CoreArithmeticNs3170) {x : Y} (hx : x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2) :
    (∃ O, C.IsDiffOnDiffMemPred O (C.sec x) ∧ C.p x ∈ O) ∧ C.sec x (C.p x) = x :=
  ⟨(hC.sec x hx).1, (hC.sec x hx).2.self_of_nhds⟩


lemma mvpoly_poly_eventually_lem_40 (matrix_linear_eq_lem_7804 : ArtinGaloisNs206) (hC : C.CoreArithmeticNs3170) : C.ConvexMeasureStruct48 := by
  have := hC.t2
  have := hC.borel
  refine ⟨?restrict, fun x hx => (convex_measure_exists_lem_550 hC hx).2, ?sum_ne_zero_of_abs_lem, fun O σ hO => ?deriv_sum_eq_of_analytic_lem, ?unique,
    ?proper, ?smooth, ?pull, ?artin_galois_prop_lem_1672, ?lift⟩
  case restrict =>
    intro B hB h_step_hyp_18248
    refine ⟨hC.t2, hC.second, hC.borel, hB, hC.cont, ?_, ?_, ?_⟩
    · intro x hx
      have hxd : x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2 := h_step_hyp_18248 hx
      obtain ⟨O, hO, h_eq_hyp_5250⟩ := (hC.sec x hxd).1
      obtain ⟨h1, -, h3, h4⟩ := cont_iff_lem_2.1 hO
      exact ⟨⟨O ∩ B, cont_iff_lem_2.2 ⟨h1.inter hB, inter_subset_right, h3.mono inter_subset_left,
        fun ξ hξ => h4 ξ hξ.1⟩, h_eq_hyp_5250, hx⟩, (hC.sec x hxd).2⟩
    · intro O hO hc h_mem_hyp_3058
      obtain ⟨d, σ, hs, hb⟩ := hC.split O hO hc (h_mem_hyp_3058.trans h_step_hyp_18248)
      refine ⟨d, σ, fun i => ?_, hb⟩
      obtain ⟨h1, -, h3, h4⟩ := cont_iff_lem_2.1 (hs i)
      exact cont_iff_lem_2.2 ⟨h1, h_mem_hyp_3058, h3, h4⟩
    · intro g hg
      have hm : MeasurableSet (C.p ⁻¹' B) := (hB.preimage hC.cont).measurableSet
      show ∫⁻ x, g x ∂(C.μ.restrict (C.p ⁻¹' B)) = ∫⁻ ξ in B, ∑' x : C.p ⁻¹' {ξ}, g x
      rw [← lintegral_indicator hm, hC.mass _ (hg.indicator hm)]
      have h_step_hyp_26934 : ∀ ξ, ∑' x : C.p ⁻¹' {ξ}, (C.p ⁻¹' B).indicator g x =
          B.indicator (fun ξ => ∑' x : C.p ⁻¹' {ξ}, g x) ξ := by
        intro ξ
        by_cases hξ : ξ ∈ B
        · rw [indicator_of_mem hξ]
          refine tsum_congr fun x => indicator_of_mem ?_ g
          show C.p x.1 ∈ B
          rw [show C.p x.1 = ξ from x.2]
          exact hξ
        · rw [indicator_of_notMem hξ]
          refine (tsum_congr fun x => indicator_of_notMem ?_ g).trans tsum_zero
          show C.p x.1 ∉ B
          rw [show C.p x.1 = ξ from x.2]
          exact hξ
      simp_rw [h_step_hyp_26934]
      rw [lintegral_indicator hB.measurableSet, Measure.restrict_restrict hB.measurableSet,
        inter_eq_left.2 h_step_hyp_18248]
  case sum_ne_zero_of_abs_lem =>
    intro x hx
    obtain ⟨O, hO, h_eq_hyp_5250⟩ := (convex_measure_exists_lem_550 hC hx).1
    filter_upwards [convex_measure_eventually_lem_122 hO h_eq_hyp_5250] with ξ hξ
    exact ⟨convex_measure_mem_lem_218 hO hξ.1, hξ.2, convex_measure_eq_lem_7220 hC hO hξ.1⟩
  case deriv_sum_eq_of_analytic_lem =>
    refine ⟨?_, fun ξ hξ => convex_measure_eq_lem_7220 hC hO hξ⟩
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨hOo, -, -, h4⟩ := cont_iff_lem_2.1 hO
    have hpc : Tendsto C.p (𝓝 (σ ξ)) (𝓝 ξ) := by
      have := hC.cont.tendsto (σ ξ)
      rwa [h4 ξ hξ] at this
    have h2 := hpc.eventually ((convex_measure_eq_lem_7220 hC hO hξ).and (hOo.mem_nhds hξ : ∀ᶠ η in 𝓝 ξ, η ∈ O))
    filter_upwards [(hC.sec _ (convex_measure_mem_lem_218 hO hξ)).2, h2] with w h1 h2
    exact ⟨C.p w, h2.2, h2.1.symm.trans h1⟩
  case unique =>
    rintro O σ σ' hO h_eq_hyp_4800 hpre ⟨h_poly_hyp_58, h_step_hyp_19986, he⟩ ξ₁ h_step_hyp_42484
    by_contra h_eq_hyp_6080
    have hopen : ∀ ξ ∈ O, σ ξ = σ' ξ → ∀ᶠ η in 𝓝 ξ, σ η = σ' η := by
      intro ξ hξ h
      have a := convex_measure_eq_lem_7220 hC hO hξ
      have b := convex_measure_eq_of_cont_lem_14 hC (convex_measure_mem_lem_218 hO hξ) (cont_prop_lem_14 h_eq_hyp_4800 hξ) h.symm
        ((convex_measure_eventually_lem_122 h_eq_hyp_4800 hξ).mono fun _ h => h.2)
      exact a.symm.trans b
    obtain ⟨ζ, h_mem_hyp_3624, h_step_hyp_18788, h_step_hyp_42392⟩ := hpre (interior {ξ | σ ξ = σ' ξ}) (interior {ξ | σ ξ ≠ σ' ξ})
      isOpen_interior isOpen_interior
      (fun ξ hξ => by
        by_cases h : σ ξ = σ' ξ
        · exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen ξ hξ h))
        · exact Or.inr (mem_interior_iff_mem_nhds.2 (convex_measure_eventually_of_cont_lem_2 (cont_prop_lem_14 hO hξ)
            (cont_prop_lem_14 h_eq_hyp_4800 hξ) h)))
      ⟨h_poly_hyp_58, h_step_hyp_19986, mem_interior_iff_mem_nhds.2 (hopen h_poly_hyp_58 h_step_hyp_19986 he)⟩
      ⟨ξ₁, h_step_hyp_42484, mem_interior_iff_mem_nhds.2 (convex_measure_eventually_of_cont_lem_2 (cont_prop_lem_14 hO h_step_hyp_42484) (cont_prop_lem_14 h_eq_hyp_4800 h_step_hyp_42484) h_eq_hyp_6080)⟩
    have hu : ζ ∈ {ξ | σ ξ = σ' ξ} := interior_subset h_step_hyp_18788
    have core_arithmetic_eq_lem_15176 : ζ ∈ {ξ | σ ξ ≠ σ' ξ} := interior_subset h_step_hyp_42392
    exact core_arithmetic_eq_lem_15176 hu
  case proper =>
    intro K hK h_le_hyp_9416
    have polynomial_rings_eq_lem_148 : IsClosed (C.p ⁻¹' K) := hK.isClosed.preimage hC.cont
    have hε : ∀ ξ ∈ K, ∃ ε > 0, ball ξ ε ⊆ C.base := fun ξ hξ =>
      Metric.isOpen_iff.1 hC.isOpen ξ (h_le_hyp_9416 hξ)
    choose! ε hε0 h_norm_hyp_96 using hε
    have mvpoly_poly_submodule_exists_lem_6 : ∀ ξ, ∃ (d : ℕ) (σ : Fin d → Space2 n → Y), ξ ∈ K → C.CombinatoricsGraphNs2 (ball ξ (ε ξ)) σ := by
      intro ξ
      by_cases hξ : ξ ∈ K
      · obtain ⟨d, σ, h⟩ := hC.split _ isOpen_ball (convex_ball _ _) (h_norm_hyp_96 ξ hξ)
        exact ⟨d, σ, fun _ => h⟩
      · exact ⟨0, Fin.elim0, fun h => absurd h hξ⟩
    choose d σ hσ using mvpoly_poly_submodule_exists_lem_6
    obtain ⟨t, cardSumDef_10, hcov⟩ := hK.elim_nhds_subcover (fun ξ => ball ξ (ε ξ / 2))
      (fun ξ hξ => ball_mem_nhds ξ (half_pos (hε0 ξ hξ)))
    let S : Space2 n → Set Y := fun ξ =>
      ⋃ i : Fin (d ξ), Set.image (σ ξ i) (K ∩ closedBall ξ (ε ξ / 2))
    refine IsCompact.of_isClosed_subset (s := ⋃ ξ ∈ t, S ξ)
      (t.isCompact_biUnion fun ξ hξ => isCompact_iUnion fun i => ?_) polynomial_rings_eq_lem_148 ?_
    · have h_eq_hyp_8486 := cardSumDef_10 ξ hξ
      refine (hK.inter_right isClosed_closedBall).image_of_continuousOn ?_
      obtain ⟨-, -, h3, -⟩ := cont_iff_lem_2.1 ((hσ ξ h_eq_hyp_8486).1 i)
      exact h3.mono fun η hη => mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hη.2)
        (half_lt_self (hε0 ξ h_eq_hyp_8486)))
    · intro z hz
      obtain ⟨ξ, h_mem_hyp_2308, h_step_hyp_38032⟩ := mem_iUnion₂.1 (hcov hz)
      have h_eq_hyp_8486 := cardSumDef_10 ξ h_mem_hyp_2308
      have h_mem_hyp_2126 : C.p z ∈ ball ξ (ε ξ) :=
        mem_ball.2 (lt_trans (mem_ball.1 h_step_hyp_38032) (half_lt_self (hε0 ξ h_eq_hyp_8486)))
      obtain ⟨i, -, hi⟩ := ((hσ ξ h_eq_hyp_8486).2 (C.p z) h_mem_hyp_2126).surjOn
        (show z ∈ C.p ⁻¹' {C.p z} from rfl)
      exact mem_iUnion₂.2 ⟨ξ, h_mem_hyp_2308, mem_iUnion.2 ⟨i, ⟨C.p z, ⟨hz, mem_closedBall.2
        (le_of_lt (mem_ball.1 h_step_hyp_38032))⟩, hi⟩⟩⟩
  case smooth =>
    intro E _ _ f hf
    refine ⟨fun x hx => ?_, fun O σ hO ξ hξ => ?_⟩
    · have h1 : ContinuousAt ((f ∘ C.sec x) ∘ C.p) x :=
        (hf x hx).continuousAt.comp hC.cont.continuousAt
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [(hC.sec x hx).2] with y hy
      simp only [Function.comp_apply, hy]
    · have h1 := hf _ (convex_measure_mem_lem_218 hO hξ)
      rw [(cont_iff_lem_2.1 hO).2.2.2 ξ hξ] at h1
      exact (h1.congr_of_eventuallyEq ((convex_measure_eq_lem_7220 hC hO hξ).fun_comp f).symm).contDiffWithinAt
  case pull =>
    intro E f x hx
    obtain ⟨O, hO, h_eq_hyp_5250⟩ := (convex_measure_exists_lem_550 hC hx).1
    filter_upwards [convex_measure_eventually_lem_122 hO h_eq_hyp_5250] with ξ h
    show f (C.p (C.sec x ξ)) = f ξ
    rw [h.2]
  case artin_galois_prop_lem_1672 =>
    intro f hf
    have hat : ∀ O σ, C.IsDiffOnDiffMemPred O σ → ∀ ξ ∈ O, DifferentiableAt ℂ (f ∘ σ) ξ := by
      intro O σ hO ξ hξ
      have h1 := hf _ (convex_measure_mem_lem_218 hO hξ)
      rw [(cont_iff_lem_2.1 hO).2.2.2 ξ hξ] at h1
      exact h1.congr_of_eventuallyEq ((convex_measure_eq_lem_7220 hC hO hξ).fun_comp f).symm
    have han : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, AnalyticAt ℂ (f ∘ C.sec x) (C.p x) := by
      intro x hx
      obtain ⟨O, hO, h_eq_hyp_5250⟩ := (convex_measure_exists_lem_550 hC hx).1
      exact ((matrix_linear_eq_lem_7804.artin_galois_prop_lem_1672 n O (cont_iff_lem_2.1 hO).1).1 (f ∘ C.sec x)
        (fun ξ hξ => (hat O _ hO ξ hξ).differentiableWithinAt)).1 (C.p x) h_eq_hyp_5250
    exact ⟨fun x hx => (han x hx).contDiffAt.restrict_scalars ℝ, han,
      fun O σ hO ξ hξ => (hat O σ hO ξ hξ).differentiableWithinAt⟩
  case lift =>
    intro E _ _ O σ θ hO hθ hcs primeSpectrumIdealPrimeDef
    obtain ⟨hOo, h_step_hyp_55252, -, h4⟩ := cont_iff_lem_2.1 hO
    have core_arithmetic_prop_lem_2620 : ∀ x ∈ σ '' O, C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ := by
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [h4 ξ hξ]
      filter_upwards [convex_measure_eq_lem_7220 hC hO hξ, hOo.mem_nhds hξ] with η h1 h2
      show (σ '' O).indicator (θ ∘ C.p) (C.sec (σ ξ) η) = θ η
      rw [h1, indicator_of_mem (mem_image_of_mem σ h2)]
      show θ (C.p (σ η)) = θ η
      rw [h4 η h2]
    have hout : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0 := by
      intro x hx h_eq_hyp_5250
      obtain ⟨⟨O', h_eq_hyp_4800, h_step_hyp_44386⟩, ideal_mem_lem_130⟩ := convex_measure_exists_lem_550 hC hx
      by_cases ht : C.p x ∈ tsupport θ
      · have hξ : C.p x ∈ O := primeSpectrumIdealPrimeDef ht
        have coeff_ne_zero_of_val_lem : C.sec x (C.p x) ≠ σ (C.p x) := by
          rw [ideal_mem_lem_130]
          exact fun h => h_eq_hyp_5250 ⟨_, hξ, h.symm⟩
        filter_upwards [convex_measure_eventually_of_cont_lem_2 (cont_prop_lem_14 h_eq_hyp_4800 h_step_hyp_44386) (cont_prop_lem_14 hO hξ) coeff_ne_zero_of_val_lem, convex_measure_eventually_lem_122 h_eq_hyp_4800 h_step_hyp_44386]
          with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        refine indicator_of_notMem ?_ _
        rintro ⟨η', val_fld_128, he⟩
        have : η' = η := by rw [← h4 η' val_fld_128, he, h2.2]
        subst this
        exact h1 he.symm
      · have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ η in 𝓝 (C.p x), η ∉ tsupport θ :=
          (isClosed_tsupport θ).isOpen_compl.mem_nhds ht
        filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, convex_measure_eventually_lem_122 h_eq_hyp_4800 h_step_hyp_44386] with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        by_cases hm : C.sec x η ∈ σ '' O
        · rw [indicator_of_mem hm]
          show θ (C.p (C.sec x η)) = 0
          rw [h2.2]
          exact image_eq_zero_of_notMem_tsupport h1
        · exact indicator_of_notMem hm _
    refine ⟨fun x hx => ?_, ⟨hcs.isCompact, primeSpectrumIdealPrimeDef.trans h_step_hyp_55252, fun x hx ht => ?_⟩,
      fun x hx => ⟨core_arithmetic_prop_lem_2620 x, hout x hx⟩⟩
    · by_cases hm : x ∈ σ '' O
      · exact hθ.contDiffAt.congr_of_eventuallyEq (core_arithmetic_prop_lem_2620 x hm)
      · exact (contDiff_const (c := (0 : E))).contDiffAt.congr_of_eventuallyEq (hout x hx hm)
    · show (σ '' O).indicator (θ ∘ C.p) x = 0
      by_cases hm : x ∈ σ '' O
      · rw [indicator_of_mem hm]
        exact image_eq_zero_of_notMem_tsupport (f := θ) ht
      · exact indicator_of_notMem hm _

end ConvexMeasureNs1102

theorem ConvexMeasureNs1102 : IsCoreArithmeticEqPred1424 := by
  intro matrix_linear_eq_lem_7804 n Y _ _ C hC
  exact _root_.Arithmetic2.MilnorWood.CoreArithmeticNs144.ConvexMeasureNs1102.mvpoly_poly_eventually_lem_40 matrix_linear_eq_lem_7804 hC

end Arithmetic2.MilnorWood.CoreArithmeticNs144
