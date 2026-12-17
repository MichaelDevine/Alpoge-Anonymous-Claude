import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs3558

open AuxNs5459 (AuxStruct22)
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ} {C : AuxNs2555 Y n}

lemma continuous_iff_lem {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → Y} : C.auxDef_2664 O σ ↔
    IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ := Iff.rfl

lemma continuous_lem_43 {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → Y} (h : C.auxDef_2664 O σ) {ξ : AuxStruct22 n}
    (hξ : ξ ∈ O) : ContinuousAt σ ξ := by
  obtain ⟨h1, -, h3, -⟩ := continuous_iff_lem.1 h
  exact h3.continuousAt (h1.mem_nhds hξ)

lemma eventually_nhds_eq_lem_9 {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → Y} (h : C.auxDef_2664 O σ) {ξ : AuxStruct22 n}
    (hξ : ξ ∈ O) : ∀ᶠ η in 𝓝 ξ, η ∈ O ∧ C.p (σ η) = η := by
  obtain ⟨h1, -, -, h4⟩ := continuous_iff_lem.1 h
  exact (show ∀ᶠ η in 𝓝 ξ, η ∈ O from h1.mem_nhds hξ).mono fun η hη => ⟨hη, h4 η hη⟩

lemma aux_mem_lem_1064 {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → Y} (h : C.auxDef_2664 O σ) {ξ : AuxStruct22 n}
    (hξ : ξ ∈ O) : σ ξ ∈ C.aux_sym_94 := by
  obtain ⟨-, h2, -, h4⟩ := continuous_iff_lem.1 h
  show C.p (σ ξ) ∈ C.base
  rw [h4 ξ hξ]
  exact h2 hξ

lemma nhds_of_eventually_continuous_lem (hC : C.aux_sym_8606) {y : Y} (hy : y ∈ C.aux_sym_94) {τ : AuxStruct22 n → Y} {ξ : AuxStruct22 n}
    (hc : ContinuousAt τ ξ) (h0 : τ ξ = y) (hp : ∀ᶠ η in 𝓝 ξ, C.p (τ η) = η) :
    C.sec y =ᶠ[𝓝 ξ] τ := by
  subst h0
  have h1 : ∀ᶠ η in 𝓝 ξ, C.sec (τ ξ) (C.p (τ η)) = τ η := hc.eventually (hC.sec _ hy).2
  filter_upwards [h1, hp] with η h1 hp
  rw [hp] at h1
  exact h1

lemma nhds_lem_14 (hC : C.aux_sym_8606) {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → Y} (h : C.auxDef_2664 O σ)
    {ξ : AuxStruct22 n} (hξ : ξ ∈ O) : C.sec (σ ξ) =ᶠ[𝓝 ξ] σ :=
  nhds_of_eventually_continuous_lem hC (aux_mem_lem_1064 h hξ) (continuous_lem_43 h hξ) rfl ((eventually_nhds_eq_lem_9 h hξ).mono fun _ h => h.2)

omit [MeasurableSpace Y] in
lemma eventually_nhds_ne_of_continuous_lem [T2Space Y] {τ τ' : AuxStruct22 n → Y} {ξ : AuxStruct22 n} (hc : ContinuousAt τ ξ)
    (hc' : ContinuousAt τ' ξ) (aux_sym_8036 : τ ξ ≠ τ' ξ) : ∀ᶠ η in 𝓝 ξ, τ η ≠ τ' η := by
  obtain ⟨u, v, hu, aux_sym_6589, huv⟩ := t2_separation_nhds aux_sym_8036
  filter_upwards [hc.eventually hu, hc'.eventually aux_sym_6589] with η h1 h2
  exact huv.ne_of_mem h1 h2

lemma aux_eq_lem_16658 (hC : C.aux_sym_8606) {x : Y} (hx : x ∈ C.aux_sym_94) :
    (∃ O, C.auxDef_2664 O (C.sec x) ∧ C.p x ∈ O) ∧ C.sec x (C.p x) = x :=
  ⟨(hC.sec x hx).1, (hC.sec x hx).2.self_of_nhds⟩


lemma aux_sym_7778 (aux_sym_6199 : AuxStruct41) (hC : C.aux_sym_8606) : C.aux_decl_610 := by
  have := hC.t2
  have := hC.borel
  refine ⟨?restrict, fun x hx => (aux_eq_lem_16658 hC hx).2, ?aux_sym_3679, fun O σ hO => ?aux_sym_8886, ?unique,
    ?proper, ?smooth, ?pull, ?aux_sym_5811, ?lift⟩
  case restrict =>
    intro B hB h_step_16121
    refine ⟨hC.t2, hC.second, hC.borel, hB, hC.cont, ?_, ?_, ?_⟩
    · intro x hx
      have hxd : x ∈ C.aux_sym_94 := h_step_16121 hx
      obtain ⟨O, hO, h_step_30374⟩ := (hC.sec x hxd).1
      obtain ⟨h1, -, h3, h4⟩ := continuous_iff_lem.1 hO
      exact ⟨⟨O ∩ B, continuous_iff_lem.2 ⟨h1.inter hB, inter_subset_right, h3.mono inter_subset_left,
        fun ξ hξ => h4 ξ hξ.1⟩, h_step_30374, hx⟩, (hC.sec x hxd).2⟩
    · intro O hO hc h_step_39395
      obtain ⟨d, σ, hs, hb⟩ := hC.split O hO hc (h_step_39395.trans h_step_16121)
      refine ⟨d, σ, fun i => ?_, hb⟩
      obtain ⟨h1, -, h3, h4⟩ := continuous_iff_lem.1 (hs i)
      exact continuous_iff_lem.2 ⟨h1, h_step_39395, h3, h4⟩
    · intro g hg
      have hm : MeasurableSet (C.p ⁻¹' B) := (hB.preimage hC.cont).measurableSet
      show ∫⁻ x, g x ∂(C.μ.restrict (C.p ⁻¹' B)) = ∫⁻ ξ in B, ∑' x : C.p ⁻¹' {ξ}, g x
      rw [← lintegral_indicator hm, hC.mass _ (hg.indicator hm)]
      have h_step_23817 : ∀ ξ, ∑' x : C.p ⁻¹' {ξ}, (C.p ⁻¹' B).indicator g x =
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
      simp_rw [h_step_23817]
      rw [lintegral_indicator hB.measurableSet, Measure.restrict_restrict hB.measurableSet,
        inter_eq_left.2 h_step_16121]
  case aux_sym_3679 =>
    intro x hx
    obtain ⟨O, hO, h_step_30374⟩ := (aux_eq_lem_16658 hC hx).1
    filter_upwards [eventually_nhds_eq_lem_9 hO h_step_30374] with ξ hξ
    exact ⟨aux_mem_lem_1064 hO hξ.1, hξ.2, nhds_lem_14 hC hO hξ.1⟩
  case aux_sym_8886 =>
    refine ⟨?_, fun ξ hξ => nhds_lem_14 hC hO hξ⟩
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨hOo, -, -, h4⟩ := continuous_iff_lem.1 hO
    have hpc : Tendsto C.p (𝓝 (σ ξ)) (𝓝 ξ) := by
      have := hC.cont.tendsto (σ ξ)
      rwa [h4 ξ hξ] at this
    have h2 := hpc.eventually ((nhds_lem_14 hC hO hξ).and (hOo.mem_nhds hξ : ∀ᶠ η in 𝓝 ξ, η ∈ O))
    filter_upwards [(hC.sec _ (aux_mem_lem_1064 hO hξ)).2, h2] with w h1 h2
    exact ⟨C.p w, h2.2, h2.1.symm.trans h1⟩
  case unique =>
    rintro O σ σ' hO h_step_27837 hpre ⟨h_step_30717, h_step_17685, he⟩ ξ₁ h_step_37497
    by_contra h_step_34968
    have hopen : ∀ ξ ∈ O, σ ξ = σ' ξ → ∀ᶠ η in 𝓝 ξ, σ η = σ' η := by
      intro ξ hξ h
      have a := nhds_lem_14 hC hO hξ
      have b := nhds_of_eventually_continuous_lem hC (aux_mem_lem_1064 hO hξ) (continuous_lem_43 h_step_27837 hξ) h.symm
        ((eventually_nhds_eq_lem_9 h_step_27837 hξ).mono fun _ h => h.2)
      exact a.symm.trans b
    obtain ⟨ζ, h_step_46549, h_step_16593, h_step_37412⟩ := hpre (interior {ξ | σ ξ = σ' ξ}) (interior {ξ | σ ξ ≠ σ' ξ})
      isOpen_interior isOpen_interior
      (fun ξ hξ => by
        by_cases h : σ ξ = σ' ξ
        · exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen ξ hξ h))
        · exact Or.inr (mem_interior_iff_mem_nhds.2 (eventually_nhds_ne_of_continuous_lem (continuous_lem_43 hO hξ)
            (continuous_lem_43 h_step_27837 hξ) h)))
      ⟨h_step_30717, h_step_17685, mem_interior_iff_mem_nhds.2 (hopen h_step_30717 h_step_17685 he)⟩
      ⟨ξ₁, h_step_37497, mem_interior_iff_mem_nhds.2 (eventually_nhds_ne_of_continuous_lem (continuous_lem_43 hO h_step_37497) (continuous_lem_43 h_step_27837 h_step_37497) h_step_34968)⟩
    have hu : ζ ∈ {ξ | σ ξ = σ' ξ} := interior_subset h_step_16593
    have aux_sym_6589 : ζ ∈ {ξ | σ ξ ≠ σ' ξ} := interior_subset h_step_37412
    exact aux_sym_6589 hu
  case proper =>
    intro K hK h_step_33515
    have aux_sym_446 : IsClosed (C.p ⁻¹' K) := hK.isClosed.preimage hC.cont
    have hε : ∀ ξ ∈ K, ∃ ε > 0, ball ξ ε ⊆ C.base := fun ξ hξ =>
      Metric.isOpen_iff.1 hC.isOpen ξ (h_step_33515 hξ)
    choose! ε hε0 h_step_31990 using hε
    have aux_sym_2720 : ∀ ξ, ∃ (d : ℕ) (σ : Fin d → AuxStruct22 n → Y), ξ ∈ K → C.AuxNs55 (ball ξ (ε ξ)) σ := by
      intro ξ
      by_cases hξ : ξ ∈ K
      · obtain ⟨d, σ, h⟩ := hC.split _ isOpen_ball (convex_ball _ _) (h_step_31990 ξ hξ)
        exact ⟨d, σ, fun _ => h⟩
      · exact ⟨0, Fin.elim0, fun h => absurd h hξ⟩
    choose d σ hσ using aux_sym_2720
    obtain ⟨t, aux_sym_9582, hcov⟩ := hK.elim_nhds_subcover (fun ξ => ball ξ (ε ξ / 2))
      (fun ξ hξ => ball_mem_nhds ξ (half_pos (hε0 ξ hξ)))
    let S : AuxStruct22 n → Set Y := fun ξ =>
      ⋃ i : Fin (d ξ), Set.image (σ ξ i) (K ∩ closedBall ξ (ε ξ / 2))
    refine IsCompact.of_isClosed_subset (s := ⋃ ξ ∈ t, S ξ)
      (t.isCompact_biUnion fun ξ hξ => isCompact_iUnion fun i => ?_) aux_sym_446 ?_
    · have h_step_48506 := aux_sym_9582 ξ hξ
      refine (hK.inter_right isClosed_closedBall).image_of_continuousOn ?_
      obtain ⟨-, -, h3, -⟩ := continuous_iff_lem.1 ((hσ ξ h_step_48506).1 i)
      exact h3.mono fun η hη => mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hη.2)
        (half_lt_self (hε0 ξ h_step_48506)))
    · intro z hz
      obtain ⟨ξ, h_step_30006, h_step_33580⟩ := mem_iUnion₂.1 (hcov hz)
      have h_step_48506 := aux_sym_9582 ξ h_step_30006
      have h_step_27609 : C.p z ∈ ball ξ (ε ξ) :=
        mem_ball.2 (lt_trans (mem_ball.1 h_step_33580) (half_lt_self (hε0 ξ h_step_48506)))
      obtain ⟨i, -, hi⟩ := ((hσ ξ h_step_48506).2 (C.p z) h_step_27609).surjOn
        (show z ∈ C.p ⁻¹' {C.p z} from rfl)
      exact mem_iUnion₂.2 ⟨ξ, h_step_30006, mem_iUnion.2 ⟨i, ⟨C.p z, ⟨hz, mem_closedBall.2
        (le_of_lt (mem_ball.1 h_step_33580))⟩, hi⟩⟩⟩
  case smooth =>
    intro E _ _ f hf
    refine ⟨fun x hx => ?_, fun O σ hO ξ hξ => ?_⟩
    · have h1 : ContinuousAt ((f ∘ C.sec x) ∘ C.p) x :=
        (hf x hx).continuousAt.comp hC.cont.continuousAt
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [(hC.sec x hx).2] with y hy
      simp only [Function.comp_apply, hy]
    · have h1 := hf _ (aux_mem_lem_1064 hO hξ)
      rw [(continuous_iff_lem.1 hO).2.2.2 ξ hξ] at h1
      exact (h1.congr_of_eventuallyEq ((nhds_lem_14 hC hO hξ).fun_comp f).symm).contDiffWithinAt
  case pull =>
    intro E f x hx
    obtain ⟨O, hO, h_step_30374⟩ := (aux_eq_lem_16658 hC hx).1
    filter_upwards [eventually_nhds_eq_lem_9 hO h_step_30374] with ξ h
    show f (C.p (C.sec x ξ)) = f ξ
    rw [h.2]
  case aux_sym_5811 =>
    intro f hf
    have hat : ∀ O σ, C.auxDef_2664 O σ → ∀ ξ ∈ O, DifferentiableAt ℂ (f ∘ σ) ξ := by
      intro O σ hO ξ hξ
      have h1 := hf _ (aux_mem_lem_1064 hO hξ)
      rw [(continuous_iff_lem.1 hO).2.2.2 ξ hξ] at h1
      exact h1.congr_of_eventuallyEq ((nhds_lem_14 hC hO hξ).fun_comp f).symm
    have han : ∀ x ∈ C.aux_sym_94, AnalyticAt ℂ (f ∘ C.sec x) (C.p x) := by
      intro x hx
      obtain ⟨O, hO, h_step_30374⟩ := (aux_eq_lem_16658 hC hx).1
      exact ((aux_sym_6199.aux_sym_5811 n O (continuous_iff_lem.1 hO).1).1 (f ∘ C.sec x)
        (fun ξ hξ => (hat O _ hO ξ hξ).differentiableWithinAt)).1 (C.p x) h_step_30374
    exact ⟨fun x hx => (han x hx).contDiffAt.restrict_scalars ℝ, han,
      fun O σ hO ξ hξ => (hat O σ hO ξ hξ).differentiableWithinAt⟩
  case lift =>
    intro E _ _ O σ θ hO hθ hcs aux_sym_1270
    obtain ⟨hOo, h_step_48929, -, h4⟩ := continuous_iff_lem.1 hO
    have aux_sym_7472 : ∀ x ∈ σ '' O, C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ := by
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [h4 ξ hξ]
      filter_upwards [nhds_lem_14 hC hO hξ, hOo.mem_nhds hξ] with η h1 h2
      show (σ '' O).indicator (θ ∘ C.p) (C.sec (σ ξ) η) = θ η
      rw [h1, indicator_of_mem (mem_image_of_mem σ h2)]
      show θ (C.p (σ η)) = θ η
      rw [h4 η h2]
    have hout : ∀ x ∈ C.aux_sym_94, x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0 := by
      intro x hx h_step_30374
      obtain ⟨⟨O', h_step_27837, h_step_39211⟩, aux_sym_6294⟩ := aux_eq_lem_16658 hC hx
      by_cases ht : C.p x ∈ tsupport θ
      · have hξ : C.p x ∈ O := aux_sym_1270 ht
        have aux_sym_8036 : C.sec x (C.p x) ≠ σ (C.p x) := by
          rw [aux_sym_6294]
          exact fun h => h_step_30374 ⟨_, hξ, h.symm⟩
        filter_upwards [eventually_nhds_ne_of_continuous_lem (continuous_lem_43 h_step_27837 h_step_39211) (continuous_lem_43 hO hξ) aux_sym_8036, eventually_nhds_eq_lem_9 h_step_27837 h_step_39211]
          with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        refine indicator_of_notMem ?_ _
        rintro ⟨η', aux_sym_600, he⟩
        have : η' = η := by rw [← h4 η' aux_sym_600, he, h2.2]
        subst this
        exact h1 he.symm
      · have aux_sym_398 : ∀ᶠ η in 𝓝 (C.p x), η ∉ tsupport θ :=
          (isClosed_tsupport θ).isOpen_compl.mem_nhds ht
        filter_upwards [aux_sym_398, eventually_nhds_eq_lem_9 h_step_27837 h_step_39211] with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        by_cases hm : C.sec x η ∈ σ '' O
        · rw [indicator_of_mem hm]
          show θ (C.p (C.sec x η)) = 0
          rw [h2.2]
          exact image_eq_zero_of_notMem_tsupport h1
        · exact indicator_of_notMem hm _
    refine ⟨fun x hx => ?_, ⟨hcs.isCompact, aux_sym_1270.trans h_step_48929, fun x hx ht => ?_⟩,
      fun x hx => ⟨aux_sym_7472 x, hout x hx⟩⟩
    · by_cases hm : x ∈ σ '' O
      · exact hθ.contDiffAt.congr_of_eventuallyEq (aux_sym_7472 x hm)
      · exact (contDiff_const (c := (0 : E))).contDiffAt.congr_of_eventuallyEq (hout x hx hm)
    · show (σ '' O).indicator (θ ∘ C.p) x = 0
      by_cases hm : x ∈ σ '' O
      · rw [indicator_of_mem hm]
        exact image_eq_zero_of_notMem_tsupport (f := θ) ht
      · exact indicator_of_notMem hm _

end AuxNs3558

theorem AuxNs3558 : auxDef_6754 := by
  intro aux_sym_6199 n Y _ _ C hC
  exact _root_.aux_sym_5167.aux_sym_7962.AuxNs289.AuxNs3558.aux_sym_7778 aux_sym_6199 hC

end aux_sym_5167.aux_sym_7962.AuxNs289
