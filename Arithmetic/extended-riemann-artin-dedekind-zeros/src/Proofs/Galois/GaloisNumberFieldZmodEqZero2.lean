module
public import Proofs.Galois.GaloisNumberFieldNnreal3
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldNnrealLe2
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldMem2
public import Proofs.Galois.GaloisNumberFieldNnrealEqZero3
public import Proofs.Measure.MeasureGaloisNumberField42
public import Proofs.ZMod.ZmodLogSqrtLe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4356.GaloisNumberFieldNs62

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_16 : ∀ aux_sym_6518 : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ (Θ : ι → aux_sym_4209 L) (s : ℝ≥0), (∀ b, aux_sym_4209.aux_sym_7508 E.g m (Θ b)) → s ≤ 1 →
    ∀ f : κ → AuxNs2220 L, (∀ b τ j, AuxNs3964.finsetSumDef_124 aux_sym_7739 f b τ j ≤ m) →
      (E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894 ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894).aux_sym_181 = 0 ∧
      aux_sym_2804 (E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894 ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ≤ E.Z ^ (aux_sym_6518 + 2) ∧
      (E.finsetDef_88 Θ (fun _ => q') aux_sym_7894 ⊞₂ s • E.auxDef_12045 aux_sym_7739 X aux_sym_7894).aux_sym_181 = 0 ∧
      aux_sym_2804 (E.finsetDef_88 Θ (fun _ => q') aux_sym_7894 ⊞₂ s • E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ≤ E.Z ^ (aux_sym_6518 + 2) := by
  intro aux_sym_6518
  obtain ⟨cn, hn⟩ := card_le_lem_311 (L := L) aux_sym_6518
  refine ⟨cn, ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF Θ s h_step_23016 hs1 f h_step_26231
  have hU := (aux_sym_10207.AuxNs4135.aux_decl_459 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF).1
  obtain ⟨hm1, h_step_38147, -, h_step_44439, -, h_step_7401, -, -, h_step_47823, -, -, -⟩ := id hF
  have hUp : AuxNs2909 (aux_sym_352 (fun o b => aux_sym_7894 b o) (fun o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o)) := hU
  have hUT := AuxNs2909.aux_decl_90 hUp
  have hUT' := AuxNs2909.snd hUp
  have h_step_35108 : ∀ b, AuxNs2909 (aux_sym_7894 b) := fun b => AuxNs2909.aux_sym_62 hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_step_38147.trans E.aux_sym_10437
  have h_step_20452 : ∀ b, E.AuxNs2627 m (E.aux_sym_205 (AuxNs3964.finsetSumDef_124 aux_sym_7739 f b)) q' := fun b =>
    aux_lem_27419 (E := E) (AuxNs3964.finsetSumDef_124 aux_sym_7739 f b) (h_step_26231 b) hm1 hmn h_step_38147 h_step_47823
  have h_step_39657 : ∀ b, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (E.aux_sym_205 (AuxNs3964.finsetSumDef_124 aux_sym_7739 f b)) := fun b =>
    ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, (h_step_20452 b).2.2.2.1⟩
  have h_step_986 : ∀ b, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, h_step_23016 b⟩
  have hloc : Loc (fun o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o) := hUT'.1
  have h_step_35558 : AuxNs3846 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := aux_lem_13361 hloc
  have hNB : AuxNs3846 (E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894) :=
    aux_sym_9833.Field.AuxNs305.MeasureGaloisNs192.aux_lem_13750 E.w Finset.univ _ fun b => E.ℛ.aux_sym_3123 (aux_sym_7894 b) (h_step_39657 b) h_step_47823 (h_step_35108 b)
  have h_step_5841 : AuxNs3846 (E.finsetDef_88 Θ (fun _ => q') aux_sym_7894) :=
    aux_sym_9833.Field.AuxNs305.MeasureGaloisNs192.aux_lem_13750 E.w Finset.univ _ fun b => E.ℛ.aux_sym_3123 (aux_sym_7894 b) (h_step_986 b) h_step_47823 (h_step_35108 b)
  have h_step_52638 := aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206.GaloisNumberFieldNs45.aux_eq_zero_lem_826 E.w.toExt h_step_35558
  have h_step_9677 := aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206.GaloisNumberFieldNs45.aux_eq_zero_lem_826 E.w.toExt hNB
  have h_step_22233 := aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206.GaloisNumberFieldNs45.aux_eq_zero_lem_826 E.w.toExt h_step_5841
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_45489 : (1 : ℝ) ≤ E.Z ^ aux_sym_6518 := one_le_pow₀ aux_sym_1266
  have h_step_24999 : aux_sym_2804 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ^ 2 = E.logCardDef_10 κ q := by
    rw [show E.auxDef_12045 aux_sym_7739 X aux_sym_7894 = aux_sym_9505 E.w.W (fun o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o) from rfl,
      log_card_eq_lem_20 E _ hUT', AuxNs3964.logCardDef_10, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have h_step_44322 : aux_sym_2804 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ≤ E.Z ^ aux_sym_6518 := by
    have h2 : aux_sym_2804 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ^ 2 ≤ (E.Z ^ aux_sym_6518) ^ 2 := by
      rw [h_step_24999]; nlinarith
    nlinarith
  have h_step_260 : aux_sym_2804 (s • E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ≤ E.Z ^ aux_sym_6518 := by
    rw [aux_sym_10020.aux_eq_lem_14871]
    have h0 : 0 ≤ aux_sym_2804 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := aux_sym_6881 _
    calc (s : ℝ) * aux_sym_2804 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ≤ 1 * aux_sym_2804 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) h0
      _ ≤ E.Z ^ aux_sym_6518 := by rw [one_mul]; exact h_step_44322
  have hnB : aux_sym_2804 (E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894) ≤ E.Z ^ (aux_sym_6518 + 1) :=
    hn E hE m (fun b => E.aux_sym_205 (AuxNs3964.finsetSumDef_124 aux_sym_7739 f b)) (fun _ => q') aux_sym_7894 h_step_44439 h_step_20452 h_step_35108
  have h_step_4250 : aux_sym_2804 (E.finsetDef_88 Θ (fun _ => q') aux_sym_7894) ≤ E.Z ^ (aux_sym_6518 + 1) :=
    hn E hE m Θ (fun _ => q') aux_sym_7894 h_step_44439 (fun b => ⟨hm1, hmn, h_step_38147, h_step_23016 b, h_step_47823⟩) h_step_35108
  have hsum : E.Z ^ (aux_sym_6518 + 1) + E.Z ^ aux_sym_6518 ≤ E.Z ^ (aux_sym_6518 + 2) := by
    have e : E.Z ^ (aux_sym_6518 + 2) - (E.Z ^ (aux_sym_6518 + 1) + E.Z ^ aux_sym_6518) = E.Z ^ aux_sym_6518 * (E.Z * (E.Z - 1) - 1) := by ring
    have h_step_40367 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
    have : 0 ≤ E.Z ^ aux_sym_6518 * (E.Z * (E.Z - 1) - 1) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [aux_sym_6440.aux_eq_lem_2289, h_step_9677, h_step_52638, add_zero]
  · exact (aux_sym_9833.AuxNs1673.aux_le_lem_1798 _ _).trans ((add_le_add hnB h_step_44322).trans hsum)
  · rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, h_step_22233, h_step_52638, mul_zero, add_zero]
  · exact (aux_sym_9833.AuxNs1673.aux_le_lem_1798 _ _).trans ((add_le_add h_step_4250 h_step_260).trans hsum)

end aux_sym_10207.AuxNs4356.GaloisNumberFieldNs62

end
