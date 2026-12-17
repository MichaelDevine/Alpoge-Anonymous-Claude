module

public import Proofs.Convex.ConvexMatrixTendstoMem
import Proofs.Topology.TendstoEventuallyNhdsLe4

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs227
open aux_sym_223
variable {T : aux_sym_223} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem ennreal_eq_lem_20 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toAuxStruct262.aux_sym_10069 S - T.toAuxStruct262.aux_sym_10069 S') := by
  have fin : T.rel S S' ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.aux_le_lem_7259 _ _ _)
  rw [← aux_eq_lem_10697 hS hS', aux_sym_204, T.aux_sym_7315 le, ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal fin]

theorem aux_sym_8681 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toAuxStruct262.aux_sym_10069 S' ≤ T.toAuxStruct262.aux_sym_10069 S :=
  (T.toAuxStruct262.aux_lem_13520 ι).monotone (show (⟨S', hS'⟩ : T.L ι) ≤ ⟨S, hS⟩ from le)

theorem eq_of_tendsto_nhds_lem_8 {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toAuxStruct262.aux_sym_10069 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toAuxStruct262.aux_sym_10069 b = v := by
  obtain ⟨b, le, lim'⟩ := T.toAuxStruct262.tendsto_nhds_le_lem_12 ι (fun n => ⟨a n, ha n⟩) mono lim.bddAbove_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.aux_le_lem_1249 (l := atTop) (.of_tendsto_eventually_lem_3
    (by simpa using ENNReal.tendsto_ofReal (lim'.const_sub (T.toAuxStruct262.aux_sym_10069 b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.aux_le_lem_9646 _ (hU ⟨n, rfl⟩)).trans_eq (ennreal_eq_lem_20 b.2 (ha n) (le n))

theorem eq_of_tendsto_nhds_lem_6 {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toAuxStruct262.aux_sym_10069 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toAuxStruct262.aux_sym_10069 b = v := by
  obtain ⟨b, le, lim'⟩ := T.toAuxStruct262.tendsto_nhds_le_lem ι (fun n => ⟨a n, ha n⟩) anti lim.bddBelow_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.aux_le_lem_1249 (l := atTop) (.of_tendsto_eventually_lem_3
    (by simpa using ENNReal.tendsto_ofReal (lim'.sub_const (T.toAuxStruct262.aux_sym_10069 b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.aux_le_lem_5168 (hU ⟨n, rfl⟩) _).trans_eq (ennreal_eq_lem_20 (ha n) b.2 (le n))

theorem aux_lem_298 {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.aux_sym_9569 φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let s : Set (T.L ι) := {J | J.1 ∈ lowerBounds (upperBounds G)}
  have aux_sym_3054 : ∀ g (hg : g ∈ G), (⟨_, T.fld_2495 φ g (hG g hg)⟩ : T.L ι) ∈ s :=
    fun g hg U hU => sup_le (hU hg) (hU hφ)
  obtain ⟨N, hN, aux_sym_6589⟩ := AuxStruct315.aux_lem_298 (s := s)
    (fun J aux_sym_5952 J' hJ' => ⟨J ⊔ J', fun U hU => sup_le (aux_sym_5952 hU) (hJ' hU), le_sup_left, le_sup_right⟩)
    ⟨_, aux_sym_3054 _ hφ⟩ ⟨_, Set.forall_mem_image.2 fun J aux_sym_5952 => aux_sym_8681 hS J.2 (aux_sym_5952 le)⟩
  refine ⟨N, N.2, fun g hg => le_sup_left.trans (show _ ≤ N.1 from hN.1 (aux_sym_3054 g hg)),
    fun U hU => T.aux_le_lem_2134 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h_step_25730⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ₀ : 0 < δ := ENNReal.ofReal_pos.1 h_step_25730.1
  obtain ⟨_, ⟨J, aux_sym_5952, rfl⟩, lt, -⟩ := aux_sym_6589.exists_between (sub_lt_self _ hδ₀)
  refine (T.aux_le_lem_9646 _ (aux_sym_5952 hU)).trans ((ennreal_eq_lem_20 N.2 J.2 (hN.1 aux_sym_5952)).trans_le ?_)
  exact (ENNReal.ofReal_le_ofReal (sub_le_comm.1 lt.le)).trans h_step_25730.2.le

end aux_sym_4249.AuxNs227
