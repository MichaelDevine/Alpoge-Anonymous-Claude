module

public import Proofs.ArtinGalois.SchemeSettingMvpolyPoly54
public import Proofs.SchemesCurves.SchemeSettingIndependentDerivSumEq

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting

open MvPolynomial Arithmetic2.V.EffectiveForm SchemesCurvesNs632

variable {K : Type} [Field K]

section h_step_hyp_18082

variable {k : Type} [Field k] [Algebra k K] {B : Subalgebra k K} {q : PrimeSpectrum B}

private theorem schemes_curves_mem_of_prime_lem_18 {w : K} (hw : w ∈ B) : w ∈ IsIdealAbsPrimeExistsPred B q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hw⟩

private theorem schemes_curves_ne_zero_of_ideal_lem_2 {t : B} (ht : t ∉ q.asIdeal) : (t : K)⁻¹ ∈ IsIdealAbsPrimeExistsPred B q := by
  have matrix_linear_exists_lem_1318 : (t : K) ≠ 0 := fun h => ht (by
    have : t = 0 := Subtype.ext h
    rw [this]; exact q.asIdeal.zero_mem)
  exact ⟨t, ht, by rw [mul_inv_cancel₀ matrix_linear_exists_lem_1318]; exact B.one_mem⟩

private theorem schemes_curves_mem_of_prime_lem {a b : K} (ha : a ∈ IsIdealAbsPrimeExistsPred B q) (hb : b ∈ IsIdealAbsPrimeExistsPred B q) :
    a * b ∈ IsIdealAbsPrimeExistsPred B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, val_prod_le_lem_4⟩ := hb
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have := B.mul_mem hsa val_prod_le_lem_4
  simpa [mul_mul_mul_comm] using this

private theorem schemes_curves_mem_of_prime_lem_8 {a b : K} (ha : a ∈ IsIdealAbsPrimeExistsPred B q) (hb : b ∈ IsIdealAbsPrimeExistsPred B q) :
    a + b ∈ IsIdealAbsPrimeExistsPred B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, val_prod_le_lem_4⟩ := hb
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have := B.add_mem (B.mul_mem t.2 hsa) (B.mul_mem s.2 val_prod_le_lem_4)
  convert this using 1
  push_cast
  ring

private theorem schemes_curves_mem_lem_274 {a : K} (ha : a ∈ IsIdealAbsPrimeExistsPred B q) : -a ∈ IsIdealAbsPrimeExistsPred B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  exact ⟨s, hs, by simpa using B.neg_mem hsa⟩

end h_step_hyp_18082

private def artinGaloisDef_432 {k : Type} [Field k] [Algebra k K] (B : Subalgebra k K) :
    Subfield K where
  carrier := {w | ∃ a s : K, a ∈ B ∧ s ∈ B ∧ s ≠ 0 ∧ w = a / s}
  mul_mem' := by
    rintro _ _ ⟨a, s, ha, hs, hs0, rfl⟩ ⟨b, t, hb, ht, matrix_linear_exists_lem_1318, rfl⟩
    exact ⟨a * b, s * t, B.mul_mem ha hb, B.mul_mem hs ht, mul_ne_zero hs0 matrix_linear_exists_lem_1318,
      div_mul_div_comm a s b t⟩
  one_mem' := ⟨1, 1, B.one_mem, B.one_mem, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, s, ha, hs, hs0, rfl⟩ ⟨b, t, hb, ht, matrix_linear_exists_lem_1318, rfl⟩
    exact ⟨a * t + s * b, s * t, B.add_mem (B.mul_mem ha ht) (B.mul_mem hs hb),
      B.mul_mem hs ht, mul_ne_zero hs0 matrix_linear_exists_lem_1318, div_add_div a b hs0 matrix_linear_exists_lem_1318⟩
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

private theorem sum_mem_lem_1296 (A : SchemesCurvesNs632 y n) {w : K}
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
    · refine ⟨fun l => aeval (Sum.elim y A.x) (mvpolyPolyDef_386 A j l), fun l => ?_,
        sum_eq_lem_1296 _ A j⟩
      refine mvpoly_poly_mem_lem_236 (B := B.toSubring) _ (fun m => ?_) _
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

private theorem sum_mem_of_prime_lem_24 (A : SchemesCurvesNs632 y n)
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range A.x))) {w : K}
    (hw : w ∈ IsIdealAbsPrimeExistsPred (Algebra.adjoin k (Set.range A.x)) q) :
    ∃ c : Fin n → K, (∀ i, c i ∈ IsIdealAbsPrimeExistsPred (Algebra.adjoin k (Set.range A.x)) q) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) := by
  obtain ⟨t, ht, h_step_hyp_57022⟩ := hw
  have matrix_linear_exists_lem_1318 : (t : K) ≠ 0 := fun h => ht (by
    have : t = 0 := Subtype.ext h
    rw [this]; exact q.asIdeal.zero_mem)
  obtain ⟨c, hc, hca⟩ := sum_mem_lem_1296 A h_step_hyp_57022
  obtain ⟨d, hd, hdt⟩ := sum_mem_lem_1296 A t.2
  refine ⟨fun i => (t : K)⁻¹ * (c i - w * d i), fun i => schemes_curves_mem_of_prime_lem (schemes_curves_ne_zero_of_ideal_lem_2 ht)
    (by
      rw [sub_eq_add_neg]
      exact schemes_curves_mem_of_prime_lem_8 (schemes_curves_mem_of_prime_lem_18 (hc i))
        (schemes_curves_mem_lem_274 (schemes_curves_mem_of_prime_lem ⟨t, ht, h_step_hyp_57022⟩ (schemes_curves_mem_of_prime_lem_18 (hd i))))), ?_⟩
  · have h := Derivation.leibniz (KaehlerDifferential.D k K) (t : K) w
    rw [hca, hdt] at h
    have key : KaehlerDifferential.D k K w = (t : K)⁻¹ • ((t : K) • KaehlerDifferential.D k K w) :=
      by rw [smul_smul, inv_mul_cancel₀ matrix_linear_exists_lem_1318, one_smul]
    rw [key, eq_sub_of_add_eq h.symm]
    simp only [sub_eq_add_neg, mul_add, add_smul, Finset.sum_add_distrib, smul_add,
      Finset.smul_sum, mul_smul, mul_neg, neg_smul, Finset.sum_neg_distrib, smul_neg]

end Differentials

theorem sum_exists_lem_162 : SumStruct170 := by
  classical
  intro k K _ _ _ _ _ n y A matrix_linear_mem_lem_1702
  have hloc : ∀ q, ∀ w ∈ IsIdealAbsPrimeExistsPred (Algebra.adjoin k (Set.range A.x)) q, ∃ c : Fin n → K,
      (∀ i, c i ∈ IsIdealAbsPrimeExistsPred (Algebra.adjoin k (Set.range A.x)) q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) :=
    fun q w hw => sum_mem_of_prime_lem_24 A q hw
  refine ⟨⟨?_, fun w => ?_, fun q => ideal_prime_prop_lem_10 k A matrix_linear_mem_lem_1702 q, fun q =>
    ⟨fun l => A.x (.inl l), fun l => schemes_curves_mem_of_prime_lem_18 (Algebra.subset_adjoin ⟨_, rfl⟩),
      hloc q⟩⟩, hloc⟩
  · exact ⟨Finset.univ.image A.x, by simp⟩
  · refine schemes_curves_mem_lem_318 A.top (artinGaloisDef_432 (Algebra.adjoin k (Set.range A.x))) ?_ w
    rintro (i | m)
    · exact i.elim0
    · exact ⟨A.x m, 1, Algebra.subset_adjoin ⟨m, rfl⟩, one_mem _, one_ne_zero, (div_one _).symm⟩

end Arithmetic2.V.SchemeSetting
