module
public import Proofs.Convex.ConvexMatrixTendstoMem2
import Proofs.Topology.TendstoEventuallyNhdsLe11

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs227
open aux_sym_223
variable {T : aux_sym_223} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem ennreal_eq_lem_20 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toAuxStruct262.aux_sym_10069 S - T.toAuxStruct262.aux_sym_10069 S') := by
  rw [← aux_eq_lem_10697 hS hS', aux_sym_223.aux_sym_204, T.aux_sym_7315 le, ENNReal.toReal_zero, sub_zero,
    ENNReal.ofReal_toReal (AuxStruct262.aux_ne_lem_71 ⟨S, hS⟩ ⟨S', hS'⟩)]

theorem aux_sym_8681 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toAuxStruct262.aux_sym_10069 S' ≤ T.toAuxStruct262.aux_sym_10069 S := by
  have h := aux_eq_lem_10697 hS hS'
  rw [aux_sym_223.aux_sym_204, T.aux_sym_7315 le, ENNReal.toReal_zero, sub_zero] at h
  linarith [ENNReal.toReal_nonneg (a := T.rel S S')]

theorem eq_of_tendsto_nhds_lem_8 {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toAuxStruct262.aux_sym_10069 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toAuxStruct262.aux_sym_10069 b = v := by
  obtain ⟨b, hb, lb⟩ := T.toAuxStruct262.tendsto_nhds_le_lem_12 ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => mono h) lim.bddAbove_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.const_sub (T.toAuxStruct262.aux_sym_10069 b.1))) fun n => ?_
  exact (T.aux_le_lem_7259 _ (a n) U).trans_eq (by rw [T.aux_sym_7315 (hU ⟨n, rfl⟩), add_zero, ennreal_eq_lem_20 b.2 (ha n) (hb n)])

theorem eq_of_tendsto_nhds_lem_6 {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toAuxStruct262.aux_sym_10069 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toAuxStruct262.aux_sym_10069 b = v := by
  obtain ⟨b, hb, lb⟩ := T.toAuxStruct262.tendsto_nhds_le_lem ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => anti h) lim.bddBelow_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.sub_const (T.toAuxStruct262.aux_sym_10069 b.1))) fun n => ?_
  exact (T.aux_le_lem_7259 U (a n) _).trans_eq (by rw [T.aux_sym_7315 (hU ⟨n, rfl⟩), zero_add, ennreal_eq_lem_20 (ha n) b.2 (hb n)])

theorem aux_lem_298 {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.aux_sym_9569 φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let K := {X | X ∈ T.L ι ∧ X ∈ lowerBounds (upperBounds G)}
  have sup_mem : ∀ X ∈ K, ∀ Y ∈ K, X ⊔ Y ∈ K := fun X hX Y hY =>
    ⟨(T.L ι).sup_mem hX.1 hY.1, fun U hU => sup_le (hX.2 hU) (hY.2 hU)⟩
  have bdd : BddAbove (T.toAuxStruct262.aux_sym_10069 '' K) := ⟨_, by rintro _ ⟨X, hX, rfl⟩; exact aux_sym_8681 hS hX.1 (hX.2 le)⟩
  have w : T.aux_sym_9569 φ (T.o.pow ι) ∈ K := ⟨aux_mem_lem_1060 φ (T.aux_sym_2712 ι), fun U hU => hU hφ⟩
  obtain ⟨u, -, hu, h_step_27856⟩ := exists_seq_tendsto_sSup ⟨_, Set.mem_image_of_mem T.toAuxStruct262.aux_sym_10069 w⟩ bdd
  choose X hX h_step_45997 using h_step_27856
  have aux_sym_7798 : ∀ n, partialSups X n ∈ K := fun n => by
    rw [partialSups_apply]; exact Finset.sup'_induction _ _ sup_mem fun i _ => hX i
  obtain ⟨b, hbL, h_step_12054, aux_sym_6589⟩ := eq_of_tendsto_nhds_lem_8 (fun n => (aux_sym_7798 n).1) (partialSups X).monotone
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (hu.congr fun n => (h_step_45997 n).symm) tendsto_const_nhds
      (fun n => aux_sym_8681 (aux_sym_7798 n).1 (hX n).1 (le_partialSups X n)) fun n => le_csSup bdd ⟨_, aux_sym_7798 n, rfl⟩)
  have h_step_44602 : b ∈ K := ⟨hbL, fun U hU => h_step_12054.2 (by rintro _ ⟨n, rfl⟩; exact (aux_sym_7798 n).2 hU)⟩
  refine ⟨b, hbL, fun g hg => ?_, fun U hU => h_step_44602.2 hU⟩
  have hc : b ⊔ T.aux_sym_3054 φ g ∈ K := sup_mem b h_step_44602 _ ⟨T.fld_2495 φ g (hG g hg), fun U hU => sup_le (hU hg) (hU hφ)⟩
  have hcb : b ⊔ T.aux_sym_3054 φ g ≤ b := T.strict (by
    rw [ennreal_eq_lem_20 hc.1 hbL le_sup_left, ENNReal.ofReal_eq_zero, sub_nonpos, aux_sym_6589]
    exact le_csSup bdd ⟨_, hc, rfl⟩)
  exact (show g ≤ T.aux_sym_3054 φ g from le_sup_left).trans (le_sup_right.trans hcb)

end aux_sym_4249.AuxNs227
