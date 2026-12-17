module
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

namespace AuxNs3019

open NumberField IsDedekindDomain aux_sym_4157 Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField F] in
private theorem aux_sym_1031 (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite := by
  have aux_sym_5060 : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ := by
    rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
    exact v.ne_bot
  refine (Ideal.finite_factors aux_sym_5060).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hw]

omit [NumberField F] in
private theorem aux_lem_22786 (S : Finset (HeightOneSpectrum (𝓞 F))) :
    {w : HeightOneSpectrum (𝓞 L) |
      ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite := by
  refine (S.finite_toSet.biUnion fun v _ => aux_sym_1031 (L := L) v).subset fun w hw => ?_
  obtain ⟨v, aux_sym_6589, h⟩ := hw
  exact Set.mem_biUnion aux_sym_6589 h

private noncomputable def aux_sym_234 (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 F) w.ne_bot

private theorem alg_hom_lem_98 (w : HeightOneSpectrum (𝓞 L)) (x : F) :
    w.valuation L (algebraMap F L x) =
      (aux_sym_234 (F := F) w).valuation F x ^ (aux_sym_234 (F := F) w).asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver (aux_sym_234 (F := F) w).asIdeal := ⟨rfl⟩
  exact (HeightOneSpectrum.valuation_liesOver L (aux_sym_234 w) w x).symm

private theorem aux_sym_3025 (T : Finset (HeightOneSpectrum (𝓞 L)))
    (v : HeightOneSpectrum (𝓞 F))
    (hT : ∀ w ∈ T, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) :
    ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank F L * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  classical
  have hdvd : ∏ w ∈ T, w.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [← Finset.prod_image (f := fun I => I) fun a _ b _ h => HeightOneSpectrum.ext h]
    refine Finset.prod_primes_dvd _ ?_ ?_
    · simp only [Finset.mem_image]
      rintro _ ⟨w, -, rfl⟩
      exact w.prime
    · simp only [Finset.mem_image]
      rintro _ ⟨w, hw, rfl⟩
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hT w hw]
  have hpos : ∀ w ∈ T, (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  have hle : ∏ w ∈ T, Ideal.absNorm w.asIdeal ≤ Ideal.absNorm v.asIdeal ^ finrank F L := by
    refine Nat.le_of_dvd
      (pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)) _) ?_
    have := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    rwa [map_prod, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at this
  rw [← Real.log_prod fun w hw => (hpos w hw).ne', ← Real.log_pow]
  exact Real.log_le_log (Finset.prod_pos hpos) (by exact_mod_cast hle)

open Classical in
noncomputable def numberFieldAlgHomFinsetDef_2 (L : Type) [Field L] [NumberField L] [Algebra F L]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Finset (HeightOneSpectrum (𝓞 L)) :=
  if h : {w : HeightOneSpectrum (𝓞 L) |
      ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite then h.toFinset else ∅

omit [NumberField F] in
theorem alg_hom_comap_iff_of_finset_lem {S : Finset (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 L)} :
    w ∈ numberFieldAlgHomFinsetDef_2 L S ↔ ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal := by
  simp [numberFieldAlgHomFinsetDef_2, aux_lem_22786 S]

omit [NumberField F] in
private theorem of_finset_lem_109 {S : Finset (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 L)}
    (hw : w ∉ numberFieldAlgHomFinsetDef_2 L S) : aux_sym_234 w ∉ S :=
  fun h => hw (alg_hom_comap_iff_of_finset_lem.mpr ⟨aux_sym_234 w, h, rfl⟩)

theorem le_of_finset_lem_65 (S : Finset (HeightOneSpectrum (𝓞 F))) :
    aux_decl_841 (numberFieldAlgHomFinsetDef_2 L S) ≤ aux_decl_841 S := by
  classical
  have key : ∑ w ∈ numberFieldAlgHomFinsetDef_2 L S, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank F L * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    have hmaps : ∀ w ∈ numberFieldAlgHomFinsetDef_2 L S,
        w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) ∈ S.image (·.asIdeal) := by
      intro w hw
      obtain ⟨v, aux_sym_6589, h⟩ := alg_hom_comap_iff_of_finset_lem.mp hw
      exact Finset.mem_image.mpr ⟨v, aux_sym_6589, h.symm⟩
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps,
      Finset.sum_image fun a _ b _ h => HeightOneSpectrum.ext h]
    exact Finset.sum_le_sum fun v _ =>
      aux_sym_3025 _ v fun w hw => (Finset.mem_filter.mp hw).2
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have aux_sym_2575 : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have hL : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    rw [← finrank_mul_finrank ℚ F L]
    push_cast
    rfl
  unfold aux_decl_841
  rw [hL, div_le_div_iff₀ (mul_pos hF aux_sym_2575) hF]
  nlinarith [key]

theorem AuxNs6231.alg_hom_of_finset_lem {S : Finset (HeightOneSpectrum (𝓞 F))} {x : F}
    (h : AuxNs6231 S x) : AuxNs6231 (numberFieldAlgHomFinsetDef_2 L S) (algebraMap F L x) := by
  intro w hw
  rw [alg_hom_lem_98]
  exact pow_le_one₀ zero_le (h _ (of_finset_lem_109 hw))

theorem AuxNs3809.alg_hom_of_finset_lem {S : Finset (HeightOneSpectrum (𝓞 F))} {x : F}
    (h : AuxNs3809 S x) : AuxNs3809 (numberFieldAlgHomFinsetDef_2 L S) (algebraMap F L x) := by
  refine ⟨(map_ne_zero _).mpr h.1, fun w hw => ?_⟩
  rw [alg_hom_lem_98, h.2 _ (of_finset_lem_109 hw), one_pow]

theorem AuxNs6262.alg_hom_of_finset_lem {S : Finset (HeightOneSpectrum (𝓞 F))} {r : ℕ} {x : F}
    (h : AuxNs6262 S r x) : AuxNs6262 (numberFieldAlgHomFinsetDef_2 L S) r (algebraMap F L x) := by
  intro w hw
  obtain ⟨y, hy0, hy⟩ := h _ (of_finset_lem_109 hw)
  refine ⟨Algebra.algebraMap F L y, (map_ne_zero _).mpr hy0, ?_⟩
  rw [← map_pow, ← map_div₀, alg_hom_lem_98, hy, one_pow]

end AuxNs3019
