import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Core
open AuxNs5459 (AuxStruct22)

variable {Y : Type} [TopologicalSpace Y] {m : ℕ}

private lemma dist_lt_lem_2 (l : AuxNs263) {V : aux_sym_2191 Y m} (hV : V.mvpolyEvalDef_9) {x : Y} (hx : x ∈ V.Ω) :
    ∃ (r : ℝ) (σ : AuxStruct22 m → Y), 0 < r ∧ V.auxDef_2664 (ball (V.p x) r) σ ∧ σ (V.p x) = x := by
  obtain ⟨-, -, hsplit, -⟩ := l.aux_sym_8886 m Y V hV
  have hopen : IsOpen {ξ : AuxStruct22 m | MvPolynomial.eval ξ V.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval V.Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (V.p x) (hV.2.1 x hx)
  obtain ⟨σ, hσ, hbij⟩ := hsplit (ball (V.p x) r) isOpen_ball (convex_ball _ _) fun ξ hξ => hball hξ
  obtain ⟨i, -, hi⟩ := (hbij (V.p x) (mem_ball_self hr)).surjOn (show x ∈ V.aux_sym_124 (V.p x) from ⟨hx, rfl⟩)
  exact ⟨r, σ i, hr, hσ i, hi⟩

private lemma nhds_mem_lem_2 (l : AuxNs263) {V : aux_sym_2191 Y m} (hV : V.mvpolyEvalDef_9) {x : Y}
    (hx : x ∈ V.Ω) : connectedComponentIn V.Ω x ∈ 𝓝[V.Ω] x := by
  obtain ⟨hcont, -, -, hloc, -⟩ := l.aux_sym_8886 m Y V hV
  obtain ⟨r, σ, hr, hσ, h_step_28580⟩ := dist_lt_lem_2 l hV hx
  have hsub : σ '' ball (V.p x) r ⊆ connectedComponentIn V.Ω x := by
    refine IsPreconnected.subset_connectedComponentIn ?_ ⟨V.p x, mem_ball_self hr, h_step_28580⟩ ?_
    · exact (convex_ball _ _).isPreconnected.image _ hσ.2.1
    · rintro _ ⟨ξ, hξ, rfl⟩
      exact (hσ.2.2 ξ hξ).1
  have h₁ : ∀ᶠ y in 𝓝[V.Ω] x, σ (V.p y) = y := by
    have h := hloc _ σ hσ (V.p x) (mem_ball_self hr)
    rwa [h_step_28580] at h
  have h₂ : ∀ᶠ y in 𝓝[V.Ω] x, V.p y ∈ ball (V.p x) r := (hcont x hx) (ball_mem_nhds _ hr)
  filter_upwards [h₁, h₂] with y hy hyb
  exact hsub ⟨V.p y, hyb, hy⟩

private lemma aux_eq_lem_14682 (l : AuxNs263) {V : aux_sym_2191 Y m} (hV : V.mvpolyEvalDef_9) :
    ∃ T : Set Y, T.Countable ∧ T ⊆ V.Ω ∧
      ∀ y ∈ V.Ω, ∃ x ∈ T, connectedComponentIn V.Ω y = connectedComponentIn V.Ω x := by
  obtain ⟨⟨-, aux_sym_9897, -⟩, -⟩ := l.mass m Y V hV
  let W : V.Ω → Set V.Ω := fun x => Subtype.val ⁻¹' connectedComponentIn V.Ω x
  have hW : ∀ x, IsOpen (W x) := by
    intro x
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hxy : connectedComponentIn V.Ω x = connectedComponentIn V.Ω y := connectedComponentIn_eq hy
    show Subtype.val ⁻¹' connectedComponentIn V.Ω x ∈ 𝓝 y
    rw [hxy, preimage_coe_mem_nhds_subtype]
    exact nhds_mem_lem_2 l hV y.2
  obtain ⟨S, hS, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  refine ⟨Subtype.val '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · intro y hy
    have hmem : (⟨y, hy⟩ : V.Ω) ∈ ⋃ x ∈ S, W x := by
      rw [hSU]
      exact mem_iUnion.2 ⟨⟨y, hy⟩, mem_connectedComponentIn hy⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hmem
    exact ⟨x, ⟨x, hx, rfl⟩, (connectedComponentIn_eq hyx).symm⟩

private lemma measure_ne_zero_lem (l : AuxNs263) {V : aux_sym_2191 Y m} (hV : V.mvpolyEvalDef_9) {x : Y} (hx : x ∈ V.Ω) :
    volume (V.p '' V.Ω) ≠ 0 := by
  obtain ⟨r, σ, hr, hσ, -⟩ := dist_lt_lem_2 l hV hx
  intro h
  refine (measure_ball_pos volume (V.p x) hr).ne' (measure_mono_null ?_ h)
  intro ξ hξ
  exact ⟨σ ξ, (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩

theorem aux_lem_13965 : auxDef_14241 := by
  intro l v us iso aux_sym_9256 n X _ A U hU hA
  obtain ⟨c, hc⟩ := us (n + 1) U.Δ
  have h_step_37212 : ∀ j, (U.pull (A.proj j)).mvpolyEvalDef_9 := fun j =>
    (l.cover (n + 1) X (A.AuxNs345 j) U (A.proj j) _ hU.1 ((v X A j).2.1 (n + 1) U)).1
  have hsep : ∀ j, (U.pull (A.proj j)).AuxNs6579 c := fun j => hc _ _ (h_step_37212 j) rfl
  refine ⟨c, fun μ => ?_⟩
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  choose T h_step_13241 h_step_50408 hT using fun j => aux_eq_lem_14682 l (h_step_37212 j)
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  apply measure_ne_zero_lem l hU.1 hx₀
  refine measure_mono_null (t := ⋃ j, ⋃ z ∈ T j, (U.p ∘ A.proj j) ''
    {w ∈ ((U.pull (A.proj j)).comp z).Ω | ((U.pull (A.proj j)).comp z).AuxNs1114 c w μ}) ?_
    (measure_iUnion_null fun j => (measure_biUnion_null_iff (h_step_13241 j)).2 fun z hz => aux_sym_8036 j z (h_step_50408 j hz))
  rintro _ ⟨x, hx, rfl⟩
  have h_step_10306 : (A.proj 0 ⁻¹' {x}).Nonempty := by
    rw [← Set.encard_ne_zero, ((v X A 0).2.1 (n + 1) U).2 x hx]
    exact_mod_cast (v X A 0).1.ne'
  obtain ⟨y₀, hy₀⟩ := h_step_10306
  obtain ⟨z₀, rfl⟩ := Quotient.mk''_surjective y₀
  have hπ : A.π z₀ = x := hy₀
  have hz₀ : A.π z₀ ∈ U.Ω := hπ ▸ hx
  obtain ⟨j, hfin⟩ := iso (n + 1) c μ X A U z₀ hU.1 hA hsep hz₀
  have hy : (Quotient.mk'' z₀ : A.AuxNs345 j) ∈ (U.pull (A.proj j)).Ω := hz₀
  have h_step_34666 := (aux_sym_9256 n c μ (A.AuxNs345 j) (U.pull (A.proj j)) (h_step_37212 j) (hsep j) _ hy hfin).2
  obtain ⟨z, h_step_36618, hcomp⟩ := hT j _ hy
  have hreg : (U.pull (A.proj j)).comp (Quotient.mk'' z₀) = (U.pull (A.proj j)).comp z := by
    unfold aux_sym_2191.comp
    rw [hcomp]
  rw [hreg] at h_step_34666
  refine mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨z, h_step_36618, Quotient.mk'' z₀, ⟨?_, h_step_34666⟩, congrArg U.p hπ⟩⟩
  show _ ∈ connectedComponentIn _ z
  rw [← hcomp]
  exact mem_connectedComponentIn hy

end aux_sym_5167.aux_sym_7962.Core
