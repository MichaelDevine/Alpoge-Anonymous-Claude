module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler3
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq17

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956

open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs4495

variable {K : Type} [Field K]

section h_step_15980

variable {k : Type} [Field k] [Algebra k K] {B : Subalgebra k K} {q : PrimeSpectrum B}

private theorem aux_mem_lem_2414 {w : K} (hw : w ∈ B) : w ∈ subalgebraDef_22 B q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hw⟩

private theorem aux_mem_lem_398 {t : B} (ht : t ∉ q.asIdeal) : (t : K)⁻¹ ∈ subalgebraDef_22 B q := by
  have aux_sym_9449 : (t : K) ≠ 0 := fun h => ht (by
    have : t = 0 := Subtype.ext h
    rw [this]; exact q.asIdeal.zero_mem)
  exact ⟨t, ht, by rw [mul_inv_cancel₀ aux_sym_9449]; exact B.one_mem⟩

private theorem aux_mem_lem_218 {a b : K} (ha : a ∈ subalgebraDef_22 B q) (hb : b ∈ subalgebraDef_22 B q) :
    a * b ∈ subalgebraDef_22 B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, aux_sym_8993⟩ := hb
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have := B.mul_mem hsa aux_sym_8993
  simpa [mul_mul_mul_comm] using this

private theorem aux_mem_lem_943 {a b : K} (ha : a ∈ subalgebraDef_22 B q) (hb : b ∈ subalgebraDef_22 B q) :
    a + b ∈ subalgebraDef_22 B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, aux_sym_8993⟩ := hb
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have := B.add_mem (B.mul_mem t.2 hsa) (B.mul_mem s.2 aux_sym_8993)
  convert this using 1
  push_cast
  ring

private theorem aux_mem_lem_1665 {a : K} (ha : a ∈ subalgebraDef_22 B q) : -a ∈ subalgebraDef_22 B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  exact ⟨s, hs, by simpa using B.neg_mem hsa⟩

end h_step_15980

private def subfieldDef_5 {k : Type} [Field k] [Algebra k K] (B : Subalgebra k K) :
    Subfield K where
  carrier := {w | ∃ a s : K, a ∈ B ∧ s ∈ B ∧ s ≠ 0 ∧ w = a / s}
  mul_mem' := by
    rintro _ _ ⟨a, s, ha, hs, hs0, rfl⟩ ⟨b, t, hb, ht, aux_sym_9449, rfl⟩
    exact ⟨a * b, s * t, B.mul_mem ha hb, B.mul_mem hs ht, mul_ne_zero hs0 aux_sym_9449,
      div_mul_div_comm a s b t⟩
  one_mem' := ⟨1, 1, B.one_mem, B.one_mem, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, s, ha, hs, hs0, rfl⟩ ⟨b, t, hb, ht, aux_sym_9449, rfl⟩
    exact ⟨a * t + s * b, s * t, B.add_mem (B.mul_mem ha ht) (B.mul_mem hs hb),
      B.mul_mem hs ht, mul_ne_zero hs0 aux_sym_9449, div_add_div a b hs0 aux_sym_9449⟩
  zero_mem' := ⟨0, 1, B.zero_mem, B.one_mem, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, s, ha, hs, hs0, rfl⟩
    exact ⟨-a, s, B.neg_mem ha, hs, hs0, (neg_div s a).symm⟩
  inv_mem' := by
    rintro _ ⟨a, s, ha, hs, hs0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, 1, B.zero_mem, B.one_mem, one_ne_zero, by simp [ha0]⟩
    · exact ⟨s, a, hs, ha, ha0, inv_div a s⟩

variable [CharZero K] {n : ℕ} {y : Fin 0 → K}


section Differentials

variable {k : Type} [Field k] [Algebra k K]

private theorem kaehler_sum_eq_lem_3 (A : AuxNs4495 y n) {w : K}
    (hw : w ∈ Algebra.adjoin k (Set.range A.x)) :
    ∃ c : Fin n → K, (∀ i, c i ∈ Algebra.adjoin k (Set.range A.x)) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) := by
  classical
  set B := Algebra.adjoin k (Set.range A.x)
  induction hw using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨m, rfl⟩ := hw
    rcases m with l | j
    · refine ⟨Pi.single l 1, fun i => ?_, ?_⟩
      · by_cases h : i = l
        · subst h; simp
        · simp [h]
      · simp [Pi.single_apply]
    · refine ⟨fun l => aeval (Sum.elim y A.x) (mvpolyMatrixSumDef_5 A j l), fun l => ?_,
        aeval_sum_of_derivation_lem _ A j⟩
      refine aeval_mem_of_mvpoly_lem_46 (B := B.toSubring) _ (fun m => ?_) _
      rcases m with i | m
      · exact i.elim0
      · exact Algebra.subset_adjoin ⟨m, rfl⟩
  | algebraMap r => exact ⟨0, fun _ => B.zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc, hca⟩ := ha
    obtain ⟨d, hd, hdb⟩ := hb
    exact ⟨c + d, fun i => B.add_mem (hc i) (hd i), by
      simp [hca, hdb, add_smul, Finset.sum_add_distrib]⟩
  | mul a b ha' hb' ha hb =>
    obtain ⟨c, hc, hca⟩ := ha
    obtain ⟨d, hd, hdb⟩ := hb
    refine ⟨fun i => a * d i + b * c i, fun i => B.add_mem (B.mul_mem ha' (hd i))
      (B.mul_mem hb' (hc i)), ?_⟩
    rw [Derivation.leibniz, hca, hdb]
    simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

private theorem kaehler_sum_eq_lem_2 (A : AuxNs4495 y n)
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range A.x))) {w : K}
    (hw : w ∈ subalgebraDef_22 (Algebra.adjoin k (Set.range A.x)) q) :
    ∃ c : Fin n → K, (∀ i, c i ∈ subalgebraDef_22 (Algebra.adjoin k (Set.range A.x)) q) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) := by
  obtain ⟨t, ht, h_step_50472⟩ := hw
  have aux_sym_9449 : (t : K) ≠ 0 := fun h => ht (by
    have : t = 0 := Subtype.ext h
    rw [this]; exact q.asIdeal.zero_mem)
  obtain ⟨c, hc, hca⟩ := kaehler_sum_eq_lem_3 A h_step_50472
  obtain ⟨d, hd, hdt⟩ := kaehler_sum_eq_lem_3 A t.2
  refine ⟨fun i => (t : K)⁻¹ * (c i - w * d i), fun i => aux_mem_lem_218 (aux_mem_lem_398 ht)
    (by
      rw [sub_eq_add_neg]
      exact aux_mem_lem_943 (aux_mem_lem_2414 (hc i))
        (aux_mem_lem_1665 (aux_mem_lem_218 ⟨t, ht, h_step_50472⟩ (aux_mem_lem_2414 (hd i))))), ?_⟩
  · have h := Derivation.leibniz (KaehlerDifferential.D k K) (t : K) w
    rw [hca, hdt] at h
    have key : KaehlerDifferential.D k K w = (t : K)⁻¹ • ((t : K) • KaehlerDifferential.D k K w) :=
      by rw [smul_smul, inv_mul_cancel₀ aux_sym_9449, one_smul]
    rw [key, eq_sub_of_add_eq h.symm]
    simp only [sub_eq_add_neg, mul_add, add_smul, Finset.sum_add_distrib, smul_add,
      Finset.smul_sum, mul_smul, mul_neg, neg_smul, Finset.sum_neg_distrib, smul_neg]

end Differentials

theorem aux_lem_15677 : numberFieldKaehlerSumDef := by
  classical
  intro k K _ _ _ _ _ n y A aux_sym_6778
  have hloc : ∀ q, ∀ w ∈ subalgebraDef_22 (Algebra.adjoin k (Set.range A.x)) q, ∃ c : Fin n → K,
      (∀ i, c i ∈ subalgebraDef_22 (Algebra.adjoin k (Set.range A.x)) q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) :=
    fun q w hw => kaehler_sum_eq_lem_2 A q hw
  refine ⟨⟨?_, fun w => ?_, fun q => localization_lem_4 k A aux_sym_6778 q, fun q =>
    ⟨fun l => A.x (.inl l), fun l => aux_mem_lem_2414 (Algebra.subset_adjoin ⟨_, rfl⟩),
      hloc q⟩⟩, hloc⟩
  · exact ⟨Finset.univ.image A.x, by simp⟩
  · refine mem_of_subfield_lem A.top (subfieldDef_5 (Algebra.adjoin k (Set.range A.x))) ?_ w
    rintro (i | m)
    · exact i.elim0
    · exact ⟨A.x m, 1, Algebra.subset_adjoin ⟨m, rfl⟩, one_mem _, one_ne_zero, (div_one _).symm⟩

end aux_sym_5167.V.aux_sym_956
