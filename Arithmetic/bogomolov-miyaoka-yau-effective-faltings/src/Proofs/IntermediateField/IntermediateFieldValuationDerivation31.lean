import Proofs.Valuation.ValuationAlgHomSubringEq2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

abbrev valuationLocalRingNnrealDef (w : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField w.valuationSubring

noncomputable def valuationLocalRingNnrealDef_2 (w : Valuation F ℝ≥0) (f : F) : valuationLocalRingNnrealDef w :=
  if h : w f ≤ 1 then IsLocalRing.residue w.valuationSubring ⟨f, h⟩ else 0

noncomputable def valuationRingHomAlgHomDef (b : Valuation Ω ℝ≥0) (hb : AuxNs2722 L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : L →+* w.valuationSubring :=
  ((algebraMap Ω F).comp (algebraMap L Ω)).codRestrict w.valuationSubring fun c => by
    change w _ ≤ 1
    rw [RingHom.comp_apply, hw]
    exact hb.aux_le_lem_15 c

noncomputable def valuationLocalRingAlgHomDef (b : Valuation Ω ℝ≥0) (hb : AuxNs2722 L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : Algebra L (valuationLocalRingNnrealDef w) :=
  ((IsLocalRing.residue w.valuationSubring).comp (valuationRingHomAlgHomDef b hb w hw)).toAlgebra

variable (w : Valuation F ℝ≥0)

theorem local_ring_eq_lem_24 (a : w.valuationSubring) : valuationLocalRingNnrealDef_2 w a = IsLocalRing.residue _ a := by
  rw [valuationLocalRingNnrealDef_2, dif_pos (show w (a : F) ≤ 1 from a.2)]

theorem local_ring_iff_lem_6 (a : w.valuationSubring) :
    a ∈ IsLocalRing.maximalIdeal w.valuationSubring ↔ w a < 1 := by
  rw [ValuationSubring.valuation_lt_one_iff]
  exact (w.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm

theorem aux_eq_lem_7020 {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    valuationLocalRingNnrealDef_2 w (f + f') = valuationLocalRingNnrealDef_2 w f + valuationLocalRingNnrealDef_2 w f' := by
  have h : w (f + f') ≤ 1 := (w.map_add f f').trans (max_le hf hf')
  rw [valuationLocalRingNnrealDef_2, valuationLocalRingNnrealDef_2, valuationLocalRingNnrealDef_2, dif_pos h, dif_pos hf, dif_pos hf', ← map_add]
  rfl

theorem aux_eq_lem_10815 {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    valuationLocalRingNnrealDef_2 w (f * f') = valuationLocalRingNnrealDef_2 w f * valuationLocalRingNnrealDef_2 w f' := by
  have h : w (f * f') ≤ 1 := by rw [map_mul]; exact mul_le_one₀ hf zero_le hf'
  rw [valuationLocalRingNnrealDef_2, valuationLocalRingNnrealDef_2, valuationLocalRingNnrealDef_2, dif_pos h, dif_pos hf, dif_pos hf', ← map_mul]
  rfl

theorem aux_iff_lem_304 {f : F} (hf : w f ≤ 1) : valuationLocalRingNnrealDef_2 w f = 0 ↔ w f < 1 := by
  rw [valuationLocalRingNnrealDef_2, dif_pos hf, IsLocalRing.residue_eq_zero_iff, local_ring_iff_lem_6]

theorem aux_eq_zero_lem_1118 : valuationLocalRingNnrealDef_2 w 0 = 0 :=
  (aux_iff_lem_304 w (by simp)).mpr (by simp)

theorem aux_le_lem_926 (y : valuationLocalRingNnrealDef w) : ∃ f, w f ≤ 1 ∧ valuationLocalRingNnrealDef_2 w f = y := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨a, a.2, local_ring_eq_lem_24 w a⟩

theorem local_ring_alg_hom_eq_of_valuation_lem (b : Valuation Ω ℝ≥0) (hb : AuxNs2722 L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (c : Ω) (l : L) (h : b (c - algebraMap L Ω l) < 1) :
    valuationLocalRingNnrealDef_2 w (algebraMap Ω F c) = IsLocalRing.residue _ (valuationRingHomAlgHomDef b hb w hw l) := by
  have h1 : w (algebraMap Ω F c) ≤ 1 := by rw [hw]; exact hb.aux_le_lem_1249 h
  rw [valuationLocalRingNnrealDef_2, dif_pos h1, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, local_ring_iff_lem_6]
  change w (algebraMap Ω F c - algebraMap Ω F (algebraMap L Ω l)) < 1
  rw [← map_sub, hw]
  exact h

theorem local_ring_aeval_of_valuation_lem (b : Valuation Ω ℝ≥0) (hb : AuxNs2722 L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (hP : ValuationPolyMatrixStruct L b) {z : F} (hz : w z ≤ 1) (P : Polynomial Ω) (p' : Polynomial L) (hr : aux_decl_898 b P p') :
    valuationLocalRingNnrealDef_2 w (aeval z P) =
      eval₂ ((IsLocalRing.residue _).comp (valuationRingHomAlgHomDef b hb w hw)) (valuationLocalRingNnrealDef_2 w z) p' := by
  have hc : ∀ k, w (algebraMap Ω F (P.coeff k)) ≤ 1 := fun k => by
    rw [hw]; exact (hP.coeff P k).trans (hP.size P p' hr).1
  have h1 : aeval z P = ((∑ k ∈ Finset.range (P.natDegree + 1),
      (⟨algebraMap Ω F (P.coeff k), hc k⟩ : w.valuationSubring) * (⟨z, hz⟩ : w.valuationSubring) ^ k :
        w.valuationSubring) : F) := by
    rw [aeval_eq_sum_range]
    simp [Algebra.smul_def]
  have aux_sym_8921 : p'.natDegree < P.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_)
    have h0 := hr N
    rw [coeff_eq_zero_of_natDegree_lt hN, zero_sub, Valuation.map_neg] at h0
    by_contra aux_sym_8036
    rw [hb.const _ aux_sym_8036] at h0
    exact lt_irrefl _ h0
  rw [h1, local_ring_eq_lem_24, map_sum, eval₂_eq_sum_range' _ aux_sym_8921,
    show valuationLocalRingNnrealDef_2 w z = IsLocalRing.residue _ ⟨z, hz⟩ from local_ring_eq_lem_24 w ⟨z, hz⟩]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, RingHom.comp_apply, ← local_ring_eq_lem_24 w ⟨_, hc k⟩]
  exact congrArg (· * _) (local_ring_alg_hom_eq_of_valuation_lem w b hb hw _ _ (hr k))

variable {b : Valuation Ω ℝ≥0}

theorem aux_le_lem_10214 {z : F} (hw : AuxNs4021 b w z) : w z ≤ 1 := by
  have := (hw 0).2
  rw [map_zero, sub_zero, map_zero, max_eq_left zero_le_one] at this
  exact this.le

theorem aux_lem_25792 (hC : AuxNs2638) (hP : ValuationPolyMatrixStruct L b) (h_step_15831 : valuationPolyNnrealDef_2) (hb : AuxNs2722 L b) [AuxNs699 Ω F]
    (z : F) (hw : AuxNs4021 b w z) :
    letI := valuationLocalRingAlgHomDef b hb w (fun c => (hw c).1)
    AuxNs699 L (valuationLocalRingNnrealDef w) ∧ Transcendental L (valuationLocalRingNnrealDef_2 w z) := by
  letI := valuationLocalRingAlgHomDef b hb w (fun c => (hw c).1)
  have aux_sym_9549 : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hw c).1
  have hz := aux_le_lem_10214 w hw
  obtain ⟨h_step_47558, h_step_3318, h_step_3787⟩ := h_step_15831 L Ω F b hb w z hw
  have aux_sym_8854 : ∀ p' : Polynomial L, aeval (valuationLocalRingNnrealDef_2 w z) p' =
      eval₂ ((IsLocalRing.residue _).comp (valuationRingHomAlgHomDef b hb w aux_sym_9549)) (valuationLocalRingNnrealDef_2 w z) p' := fun p' => rfl
  have aux_sym_6778 : Transcendental L (valuationLocalRingNnrealDef_2 w z) := by
    intro halg
    obtain ⟨p', h_step_30657, hp'⟩ := halg
    have hr := hP.lift p'
    have hs := hP.size _ _ hr
    have hg1 : aux_sym_10007 b (p'.map (algebraMap L Ω)) = 1 :=
      le_antisymm hs.1 (not_lt.mp fun h => h_step_30657 (hs.2.mpr h))
    have h1 := h_step_47558 (p'.map (algebraMap L Ω))
    rw [hg1] at h1
    have h2 := local_ring_aeval_of_valuation_lem w b hb aux_sym_9549 hP hz _ _ hr
    rw [← aux_sym_8854, hp'] at h2
    have h3 := (aux_iff_lem_304 w h1.le).mp h2
    rw [h1] at h3
    exact lt_irrefl _ h3
  have hnc : ∀ c : Ω, z ≠ algebraMap Ω F c := fun c h => h_step_3318 (h ▸ isAlgebraic_algebraMap c)
  haveI hfin : FiniteDimensional Ω⟮z⟯ F := (hC.aux_sym_5160 Ω F z hnc).1
  have hind : ∀ s : Finset (valuationLocalRingNnrealDef w),
      LinearIndependent L⟮valuationLocalRingNnrealDef_2 w z⟯ (fun i : s => (i : valuationLocalRingNnrealDef w)) → s.card ≤ finrank Ω⟮z⟯ F := by
    intro s hs
    choose Y h_step_40752 h_step_33477 using fun y : s => aux_le_lem_926 w (y : valuationLocalRingNnrealDef w)
    suffices hli : LinearIndependent Ω⟮z⟯ Y by
      have := hli.fintype_card_le_finrank
      simpa using this
    rw [Fintype.linearIndependent_iff]
    intro g hg aux_sym_3336
    by_contra hj0
    haveI : Nonempty s := ⟨aux_sym_3336⟩
    obtain ⟨p, q, hq, hpq⟩ := h_step_3787 s g
    have hsum : ∑ j, aeval z (p j) * Y j = 0 := by
      have : ∑ j, aeval z (p j) * Y j = aeval z q * ∑ j, g j • Y j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← (hpq j).2, Algebra.smul_def]
        simp only [IntermediateField.algebraMap_apply]
        ring
      rw [this, hg, mul_zero]
    have hp0 : p aux_sym_3336 ≠ 0 := by
      intro h
      apply hj0
      have := (hpq aux_sym_3336).1
      rw [h, (hP.zero 0).mpr rfl] at this
      exact_mod_cast (Valuation.zero_iff w).mp this
    obtain ⟨aux_sym_7167, hj1⟩ := Finite.exists_max fun j => aux_sym_10007 b (p j)
    obtain ⟨k, hk⟩ := hP.aux_sym_6565 (p aux_sym_7167)
    have hc0 : (p aux_sym_7167).coeff k ≠ 0 := by
      intro h0
      apply hp0
      rw [← hP.zero]
      refine le_antisymm ?_ zero_le
      calc aux_sym_10007 b (p aux_sym_3336) ≤ aux_sym_10007 b (p aux_sym_7167) := hj1 aux_sym_3336
        _ = 0 := by rw [hk, h0, map_zero]
    have hbc : b ((p aux_sym_7167).coeff k) ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    let P : s → Polynomial Ω := fun j => C ((p aux_sym_7167).coeff k)⁻¹ * p j
    have h_step_12339 : ∀ j, aux_sym_10007 b (P j) = (b ((p aux_sym_7167).coeff k))⁻¹ * aux_sym_10007 b (p j) := fun j => by
      rw [hP.mul, hP.const, map_inv₀]
    have hP1 : ∀ j, aux_sym_10007 b (P j) ≤ 1 := fun j => by
      rw [h_step_12339]
      calc (b ((p aux_sym_7167).coeff k))⁻¹ * aux_sym_10007 b (p j) ≤ (b ((p aux_sym_7167).coeff k))⁻¹ * b ((p aux_sym_7167).coeff k) := by
            gcongr; rw [← hk]; exact hj1 j
        _ = 1 := inv_mul_cancel₀ hbc
    have h_step_39408 : aux_sym_10007 b (P aux_sym_7167) = 1 := by rw [h_step_12339, ← hk, inv_mul_cancel₀ (by rwa [hk])]
    choose p' hp' using fun j => hP.red (P j) (hP1 j)
    have h_step_54255 : p' aux_sym_7167 ≠ 0 := fun h => by
      have := (hP.size _ _ (hp' aux_sym_7167)).2.mp h
      rw [h_step_39408] at this
      exact lt_irrefl _ this
    have hsum' : ∑ j, aeval z (P j) * Y j = 0 := by
      have : ∀ j, aeval z (P j) * Y j = algebraMap Ω F ((p aux_sym_7167).coeff k)⁻¹ * (aeval z (p j) * Y j) :=
        fun j => by simp only [P, map_mul, aeval_C]; ring
      simp_rw [this, ← Finset.mul_sum, hsum, mul_zero]
    have hwP : ∀ j, w (aeval z (P j)) ≤ 1 := fun j => by rw [h_step_47558]; exact hP1 j
    have h_step_23599 : ∑ j, eval₂ ((IsLocalRing.residue _).comp (valuationRingHomAlgHomDef b hb w aux_sym_9549)) (valuationLocalRingNnrealDef_2 w z) (p' j) *
        (j : valuationLocalRingNnrealDef w) = 0 := by
      have e1 : ∑ j, aeval z (P j) * Y j = ((∑ j, (⟨aeval z (P j), hwP j⟩ : w.valuationSubring) *
          (⟨Y j, h_step_40752 j⟩ : w.valuationSubring) : w.valuationSubring) : F) := by simp
      have e2 := congrArg (valuationLocalRingNnrealDef_2 w) hsum'
      rw [e1, local_ring_eq_lem_24, map_sum, aux_eq_zero_lem_1118] at e2
      rw [← e2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← local_ring_eq_lem_24 w ⟨aeval z (P j), hwP j⟩, ← local_ring_eq_lem_24 w ⟨Y j, h_step_40752 j⟩]
      exact congrArg₂ (· * ·) (local_ring_aeval_of_valuation_lem w b hb aux_sym_9549 hP hz _ _ (hp' j)).symm (h_step_33477 j).symm
    rw [Fintype.linearIndependent_iff] at hs
    have h0 := hs (fun j => aeval (AdjoinSimple.gen L (valuationLocalRingNnrealDef_2 w z)) (p' j)) (by
      rw [← h_step_23599]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      rfl) aux_sym_7167
    apply aux_sym_6778
    refine ⟨p' aux_sym_7167, h_step_54255, ?_⟩
    have := congrArg (algebraMap L⟮valuationLocalRingNnrealDef_2 w z⟯ (valuationLocalRingNnrealDef w)) h0
    rwa [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at this
  have hrank : Module.rank L⟮valuationLocalRingNnrealDef_2 w z⟯ (valuationLocalRingNnrealDef w) ≤ finrank Ω⟮z⟯ F := rank_le hind
  haveI : FiniteDimensional L⟮valuationLocalRingNnrealDef_2 w z⟯ (valuationLocalRingNnrealDef w) :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  exact ⟨⟨hb.fld_2584, hb.char, ⟨_, aux_sym_6778, inferInstance⟩⟩, aux_sym_6778⟩

theorem aux_lem_3810 (hC : AuxNs2638) (hP : ValuationPolyMatrixStruct L b) (h_step_15831 : valuationPolyNnrealDef_2) (hb : AuxNs2722 L b) [AuxNs699 Ω F]
    (z : F) (hw : AuxNs4021 b w z) :
    letI := valuationLocalRingAlgHomDef b hb w (fun c => (hw c).1)
    ∃ D : Derivation L (valuationLocalRingNnrealDef w) (valuationLocalRingNnrealDef w), D (valuationLocalRingNnrealDef_2 w z) = 1 := by
  letI := valuationLocalRingAlgHomDef b hb w (fun c => (hw c).1)
  obtain ⟨h_step_30410, aux_sym_6778⟩ := aux_lem_25792 w hC hP h_step_15831 hb z hw
  exact hC.aux_sym_4124 L (valuationLocalRingNnrealDef w) (valuationLocalRingNnrealDef_2 w z) fun c h => aux_sym_6778 (h ▸ isAlgebraic_algebraMap c)

noncomputable def auxDef_2593 (hC : AuxNs2638) (hP : ValuationPolyMatrixStruct L b) (h_step_15831 : valuationPolyNnrealDef_2) (hb : AuxNs2722 L b) [AuxNs699 Ω F]
    (z : F) (hw : AuxNs4021 b w z) : @Frame L (valuationLocalRingNnrealDef w) _ _ (valuationLocalRingAlgHomDef b hb w (fun c => (hw c).1)) :=
  letI := valuationLocalRingAlgHomDef b hb w (fun c => (hw c).1)
  ⟨valuationLocalRingNnrealDef_2 w z, Classical.choose (aux_lem_3810 w hC hP h_step_15831 hb z hw),
    Classical.choose_spec (aux_lem_3810 w hC hP h_step_15831 hb z hw)⟩

end

theorem aux_lem_22185 : auxDef_4096 := by
  intro hC hP h_step_37741 h_step_15831 L Ω F _ _ _ _ _ b hb _ ι _ _ v z hinj hg
  have hPK := hP L Ω b hb
  have aux_sym_9549 : ∀ i c, v i (algebraMap Ω F c) = b c := fun i c => (hg i c).1
  let S : AuxNs5357 L :=
    { ι := ι
      K := fun i => valuationLocalRingNnrealDef (v i)
      alg := fun i => valuationLocalRingAlgHomDef b hb (v i) (fun c => (hg i c).1)
      aux_sym_5632 := fun i => (aux_lem_25792 (v i) hC hPK h_step_15831 hb (z i) (hg i)).1
      X := fun i => auxDef_2593 (v i) hC hPK h_step_15831 hb (z i) (hg i)
      aux_sym_2786 := id
      pos := inferInstance
      aux_sym_5386 := fun _ => rfl
      fin := by simp
      other := fun β h => (h rfl).elim }
  refine ⟨S, ⟨v, fun i => valuationLocalRingNnrealDef_2 (v i), z⟩, Equiv.refl ι, ?_, fun i => ⟨rfl, rfl⟩⟩
  exact
    { ext := aux_sym_9549
      inj := hinj
      aux_sym_3771 := fun i f f' hf hf' => aux_eq_lem_7020 (v i) hf hf'
      aux_sym_6601 := fun i f f' hf hf' => aux_eq_lem_10815 (v i) hf hf'
      aux_sym_4371 := fun i c => local_ring_eq_lem_24 (v i) (valuationRingHomAlgHomDef b hb (v i) (aux_sym_9549 i) c)
      aux_sym_2057 := fun i f hf => aux_iff_lem_304 (v i) hf
      fld_1338 := fun i y => aux_le_lem_926 (v i) y
      frame := fun i => ⟨aux_le_lem_10214 (v i) (hg i), rfl⟩ }

end aux_sym_5167.AuxNs6291.AuxNs6813
