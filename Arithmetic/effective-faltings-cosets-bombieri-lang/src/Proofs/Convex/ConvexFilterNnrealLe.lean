module

public import Proofs.Matrix.MatrixPrimeTendstoEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6875
open aux_sym_1917 aux_sym_10020

variable {N : Type} [AuxClass N] [DecidableEq N] (m : AuxNs6375 N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {I : Finset N} {s : aux_sym_10109 N ρ κ}

theorem le_of_nnreal_lem_131 (hs : s.AuxNs91 aux_sym_1917.AuxNs423) (on : s.aux_sym_7508 I) (η : ℝ≥0) :
    integralCardDef m.F (up η I s) ≤ integralCardDef m.F s := by
  have mean := (m.rep.aux_sym_5814 aux_lem_12115 m.aux_lem_7770 (aux_lem_23342 (I := I) le_rfl)).1
  have h_step_29159 := nnreal_lem_50 m.mass hs.2 mean (fun i => m.F (s.x i)) s.β (zero_le (a := η))
  simp only [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_3680, ← fun i => m.eq_of_nnreal_finset_lem_3 (hs.1 i) (on i)] at h_step_29159
  rwa [aux_eq_lem_11755, aux_eq_lem_11755]

structure AuxNs5983 (h_step_8403 : ℝ) (I : Finset N) {κ : Type} (x : κ → aux_sym_1917 N) : Prop where
  nonneg : 0 ≤ h_step_8403
  on : ∀ i, (x i).AuxNs6217 I
  chain : ∀ ϱ, h_step_8403 ≤ ϱ → ∀ i, ((x i).lift ϱ I).AuxNs423

theorem aux_exists_lem_98 {κ : Type} [Finite κ] {x : κ → aux_sym_1917 N} (on : ∀ i, (x i).AuxNs6217 I) : ∃ h_step_8403, AuxNs5983 h_step_8403 I x :=
  let ⟨h_step_8403, h⟩ := eventually_atTop.1
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (on i).eventually_filter_lem_13))
  ⟨h_step_8403, (h h_step_8403 le_rfl).1, on, fun ϱ h_step_2350 => (h ϱ h_step_2350).2⟩

theorem aux_lem_7952 {h_step_8403 : ℝ} (h : AuxNs5983 h_step_8403 I s.x) (aux_sym_6589 : matrixDef_298 s.v) :
    AntitoneOn (fun ϱ => integralCardDef m.F (up ϱ I s)) (Set.Ici h_step_8403) := fun ϱ h_step_2350 σ _ le => by
  have h_step_29159 := le_of_nnreal_lem_131 m (s := up ϱ I s) ⟨h.chain ϱ h_step_2350, aux_sym_6589⟩ (fun i => (h.on i).lift (h.nonneg.trans h_step_2350))
    (σ - ϱ).toNNReal
  simpa only [aux_sym_10109.auxDef_11642, fun i => (h.on i).aux_eq_lem_207, Real.coe_toNNReal _ (sub_nonneg.2 le), add_sub_cancel]
    using h_step_29159

variable {m} {f : auxDef_6965 N}

theorem aux_lem_23126 (hf : AuxNs144 aux_sym_1917.AuxNs423 (integralCardDef m.F) f) {h_step_8403 : ℝ} (h : AuxNs5983 h_step_8403 I s.x) (aux_sym_6589 : matrixDef_298 s.v) :
    ∃ a b, ∀ ϱ, h_step_8403 ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using id aux_sym_6589
  refine ⟨∑ j, s.β (c j), integralCardDef m.F (up h_step_8403 I s), fun ϱ h_step_2350 => ?_⟩
  have valid : (up ϱ I s).AuxNs91 aux_sym_1917.AuxNs423 := ⟨h.chain ϱ h_step_2350, aux_sym_6589⟩
  exact ⟨hf.aux_sym_8186.sum_le_lem_324 _ c valid hc,
    (hf.le _ valid).trans (aux_lem_7952 m h aux_sym_6589 Set.self_mem_Ici h_step_2350 h_step_2350)⟩

theorem filter_lem_15 (m : AuxNs6375 N) : AuxNs5919 atTop (integralCardDef m.F) (filterDef_9 atTop (integralCardDef m.F)) := by
  refine of_tendsto_nhds_lem_9 le_rfl m.aux_lem_7770.aux_sym_8186 fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨h_step_8403, h⟩ := aux_exists_lem_98 on
  obtain ⟨a, b, aux_sym_5639⟩ := aux_lem_23126 m.aux_lem_7770.aux_sym_234 h hs.2
  have anti : Antitone fun ϱ => integralCardDef m.F (up (max ϱ h_step_8403) I s) := fun ϱ σ le =>
    aux_lem_7952 m h hs.2 (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ le)
  refine ⟨_, (tendsto_atTop_ciInf anti ⟨a, Set.forall_mem_range.2 fun ϱ => ?_⟩).congr' ?_⟩
  · exact (aux_sym_5639 _ (le_max_right _ _)).1
  · filter_upwards [eventually_ge_atTop h_step_8403] with ϱ h_step_2350
    rw [max_eq_left h_step_2350]

theorem of_filter_lem (hf : AuxNs144 aux_sym_1917.AuxNs423 (integralCardDef m.F) f) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    AuxNs5919 𝒰 f (filterDef_9 𝒰 f) := by
  refine of_tendsto_nhds_lem_9 h𝒰 hf.aux_sym_8186 fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨h_step_8403, h⟩ := aux_exists_lem_98 on
  obtain ⟨a, b, aux_sym_5639⟩ := aux_lem_23126 hf h hs.2
  exact ⟨_, tendsto_nhds_lem_109 𝒰 (h𝒰 ((eventually_ge_atTop h_step_8403).mono fun ϱ h_step_2350 =>
    abs_le_max_abs_abs (aux_sym_5639 ϱ h_step_2350).1 (aux_sym_5639 ϱ h_step_2350).2))⟩

namespace AuxNs5919
variable {J J' : auxDef_6965 N} {Δ : ℕ → auxDef_6965 N} (lim : AuxNs5919 atTop J J') (h : AuxNs6188 aux_sym_1917.AuxNs423 J Δ)
include lim h

theorem aux_sym_226 {ξ : ℝ} (hξ : 0 < ξ) (hs : s.AuxNs91 AuxNs392) : J' (s.aux_sym_226 ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := aux_lem_3492 hs
  have aux_sym_3399 := (lim.tendsto (s := s.aux_sym_226 ξ) ⟨fun i => aux_sym_10855.scale (hs.1 i) hξ, hs.2⟩
    fun i => (on i).aux_sym_226 hξ).comp (tendsto_id.const_mul_atTop hξ)
  refine tendsto_nhds_unique (aux_sym_3399.congr' ((eventually_lem_5 hs on).mono fun ϱ valid => ?_))
    ((lim.tendsto hs on).const_mul ξ)
  rw [← h.scale _ ξ hξ valid]
  simp only [Function.comp_apply, id, aux_sym_10109.aux_sym_226, aux_sym_10109.auxDef_11642, aux_eq_lem_3215 hξ]

theorem aux_lem_141 (hs : s.AuxNs91 AuxNs392) : ConvexOn ℝ Set.univ fun β => J' (s.aux_sym_2890 β) := by
  obtain ⟨I, on⟩ := aux_lem_3492 hs
  have aux_sym_2072 := fun β => lim.tendsto (s := s.aux_sym_2890 β) hs on
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (aux_sym_2072 _) (((aux_sym_2072 β).const_smul a).add ((aux_sym_2072 β').const_smul b))
    ((eventually_lem_5 hs on).mono fun _ valid => (h.convex _ valid).2 trivial trivial ha hb hab)

theorem aux_sym_352 {x x' : aux_sym_1917 N} (hc : AuxNs6159 I x x') (ϑ : ℝ) :
    J' (aux_sym_10109.aux_sym_352 x x' ϑ) = ϑ + integralDef_4 (integralFinsetDef I x x') ϑ := by
  refine tendsto_nhds_unique ((lim.tendsto (aux_sym_10654 ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (aux_lem_32893 hc.1 hc.2.1 ϑ)).congr' ?_)
    tendsto_const_nhds
  filter_upwards [hc.1.eventually_filter_lem_13, hc.2.1.eventually_filter_lem_13, eventually_ge_atTop 0] with ϱ ch ch' h_step_2350
  rw [aux_eq_lem_5988, h.pair I _ _ ϑ ch ch' (hc.lift h_step_2350).1, (hc.lift h_step_2350).2]
end AuxNs5919

theorem filter_lem_22 (m : AuxNs6375 N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    AuxNs6188 AuxNs392 (filterDef_9 atTop (integralCardDef m.F)) fun ℓ => filterDef_9 𝒰 (m.Δ ℓ) :=
  have lim := filter_lem_15 m
  have h_step_10136 : AuxNs5919 𝒰 (integralCardDef m.F) (filterDef_9 atTop (integralCardDef m.F)) :=
    ⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩
  { aux_sym_8186 := lim.aux_sym_8186 le_rfl m.aux_lem_7770.aux_sym_8186
    aux_sym_1155 := h_step_10136.aux_sym_1155 h𝒰 m.aux_sym_1155 fun _ hℓ => of_filter_lem (m.aux_lem_7770.of_prime_lem_7 hℓ) h𝒰
    unit := fun _ i q hq => lim.aux_decl_835 le_rfl fun s => m.aux_lem_7770.unit s i q hq
    scale := fun _ _ hξ hs => lim.aux_sym_226 m.aux_lem_7770 hξ hs
    convex := fun _ hs => lim.aux_lem_141 m.aux_lem_7770 hs
    pair := fun _ _ _ ϑ _ _ hc => lim.aux_sym_352 m.aux_lem_7770 hc ϑ }

end aux_sym_4249.AuxNs6875
