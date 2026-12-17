import Proofs.IntermediateField.IntermediateFieldRingHomAlgHom17
import Proofs.IntermediateField.IntermediateFieldPowerSeriesIdealMem

set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace aux_sym_6671.AuxNs3605.aux_sym_1455
open aux_sym_6671.aux_sym_6091.AuxNs3154 Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]

theorem aux_lem_30126 (u : AuxNs2111.aux_sym_10408 p) : @IsClosed (aux_sym_9538 u) _ (u.K : Set ℂ) := isSeqClosed_iff_isClosed.1 fun x a hx t => by
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := u.aux_sym_7045 x (((cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq).comp
    (((tendsto_add_atTop_nat 1).prod_atTop tendsto_id).comp tendsto_atTop_diagonal)).congr fun i => dist_eq_norm (x (i + 1)) (x i))
  have e : a = b := tendsto_nhds_unique t ((tendsto_iff_norm_sub_tendsto_zero (E := aux_sym_9538 u)).2 aux_sym_8407)
  rw [e]
  exact aux_sym_6691 hx
theorem norm_le_of_subfield_lem {C : Type} [NormedField C] [IsUltrametricDist C] [IsAlgClosed C] {K : Subfield C}
    (res : ∀ a : C, ‖a‖ ≤ 1 → ∃ b ∈ K, ‖a - b‖ < 1) {a : C} (a1 : ‖a‖ ≤ 1) : ∃ b ∈ K, ‖b‖ ≤ 1 ∧ ‖a - b ^ p‖ < 1 := by
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.1.pos
  have t1 : ‖t‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 ((norm_pow t p).symm.trans_le a1)
  obtain ⟨b, aux_sym_3389, aux_sym_8407⟩ := res t t1
  have aux_sym_6691 : ‖b‖ ≤ 1 := by rw [← sub_sub_cancel t b]; exact aux_lem_490 t1 aux_sym_8407.le
  refine ⟨b, aux_sym_3389, aux_sym_6691, lt_of_le_of_lt ?_ aux_sym_8407⟩
  simpa using aux_decl_17 (Finset.range p) (fun _ => t) (norm_nonneg _) aux_sym_6691 fun _ => ⟨t1, le_rfl⟩
theorem aux_exists_lem_151 (u : AuxNs2111.aux_sym_10408 p) (a : u.W) : ∃ b, (p : u.W) ∣ a - b ^ p := by
  obtain ⟨a0, a1⟩ := (u.hW a).1 a.2
  obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ : ∃ b ∈ u.K, u.v.ν b ≤ 1 ∧ u.v.ν (a - b ^ p) < 1 := norm_le_of_subfield_lem (C := aux_sym_9538 u) u.aux_sym_4978.2 a1
  have m := sub_mem a0 (pow_mem aux_sym_3389 p)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  refine ⟨⟨b, (u.hW b).2 ⟨aux_sym_3389, aux_sym_8407⟩⟩, ⟨_, (u.hW _).2 ⟨div_mem m (natCast_mem u.K p), ?_⟩⟩, Subtype.ext (mul_div_cancel₀ _ p0).symm⟩
  rw [map_div₀, div_le_one (u.v.ν.pos p0), u.v.hp.2]
  exact u.aux_sym_4978.1 _ m aux_sym_6691
theorem aux_sym_6988 {u : AuxNs2111.aux_sym_10408 p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {σ : AuxNs2111.aux_sym_5908} (h : σ ∈ aux_sym_5986 u e t) (c : AuxNs2111.complexDef_562 (p := p) σ 1) :
    ∀ a ∈ (e.range ∪ Set.range t ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), σ a = a := by
  rintro a ((⟨f, rfl⟩ | ⟨j, rfl⟩) | ⟨j, z⟩)
  exacts [h.1 f, h.2 j, (c j a z).trans (aux_eq_lem_14003 j a z).symm]

theorem aux_sym_10556 : auxDef_13919 := fun p hp u e t O _ aux_sym_8474 aux_sym_638 u' s b r aux_sym_5818 ht r1 st h hG hχ mv => by
  obtain ⟨y, aux_sym_3129, aux_sym_2778, y2⟩ := aux_decl_321 (C := aux_sym_9538 u') hp.1 (aux_sym_9905 u') (aux_exists_lem_151 u) e t aux_sym_638.1 aux_sym_638.2 s u'.K (aux_lem_30126 u')
    (fun a ha x => (u'.aux_sym_4978.1 a ha x).trans_eq u'.v.hp.2.symm) (fun f => ⟨(u'.hW _).1 (aux_sym_5818 f).1, (aux_sym_5818 f).2⟩) ht aux_sym_8474.alg b r1 h
    (aux_sym_6988 hG hχ) (fun a ha => ⟨st h hG a ha, st h.symm ⟨fun f => h.symm_apply_eq.2 (hG.1 f).symm,
      fun j => h.symm_apply_eq.2 (hG.2 j).symm⟩ a ha⟩) mv
  exact ⟨y, (aux_sym_8474.int y).2 aux_sym_2778, fun σ a c d => (Subfield.closure_le (t := RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ))).2
    (fun z hz => hz.elim (aux_sym_6988 a c z) (d z)) aux_sym_3129, y2⟩
theorem aux_lem_25596 : auxDef_4076 := fun _ _ _ => aux_sym_10556

end aux_sym_6671.AuxNs3605.aux_sym_1455
