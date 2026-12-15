module
public import Proofs.PolynomialRings.AbelianHeightsNs50PolynomialRingsShift
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs168SumExists262

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50.GoodReduction
open NumberField IsDedekindDomain SchemesCurvesNs210

section WittSubspaceNs360
variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

theorem prime_spectrum_prop_lem_2 (w' : HeightOneSpectrum (𝓞 L')) :
    ∃ w : HeightOneSpectrum (𝓞 L), IsAbovePlace w w' := by
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨w'.asIdeal.under (𝓞 L), inferInstance, Ideal.under_ne_bot (𝓞 L) w'.ne_bot⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  refine ⟨w, fun c => ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver L' w w' c]
  exact pow_lt_one_iff
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

theorem val_eq_of_prime_spectrum_lem_48 {w : HeightOneSpectrum (𝓞 L)}
    {w' : HeightOneSpectrum (𝓞 L')} (h : IsAbovePlace w w') {c : L} (hc : w.valuation L c = 1) :
    w'.valuation L' (algebraMap L L' c) = 1 := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have abs_sum_le_lem_246 : w'.valuation L' (algebraMap L L' c) ≠ 0 := by simpa using hc0
  refine le_antisymm ((val_iff_of_prime_spectrum_lem_18 h c).2 hc.le) ?_
  have hinv := (val_iff_of_prime_spectrum_lem_18 h c⁻¹).2 (by rw [map_inv₀, hc, inv_one])
  rw [map_inv₀, map_inv₀] at hinv
  exact (inv_le_one₀ (zero_lt_iff.2 abs_sum_le_lem_246)).1 hinv

end WittSubspaceNs360

theorem prime_spectrum_val_abs_ne_lem_8 {L : Type} [Field L] [NumberField L] {c : L} (hc : c ≠ 0) :
    {w : HeightOneSpectrum (𝓞 L) | w.valuation L c ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (R := 𝓞 L) c).union
    (HeightOneSpectrum.Support.finite (R := 𝓞 L) c⁻¹)).subset fun w hw => ?_
  rcases lt_or_gt_of_ne hw with h | h
  · have h0 : w.valuation L c ≠ 0 := by simpa using hc
    refine Or.inr ?_
    show 1 < w.valuation L c⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 h0)).2 h
  · exact Or.inl h

theorem mvpoly_poly_eq_lem_186 {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
    [Algebra L' K'] {n : ℕ} (u : Fin n → K) (j : L →+* L') (φ : K →+* K')
    (h : φ.comp (algebraMap L K) = (algebraMap L' K').comp j) :
    (MvPolynomial.aeval (φ ∘ u)).toRingHom.comp (MvPolynomial.map j) =
      φ.comp (MvPolynomial.aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa using (RingHom.congr_fun h a).symm
  · intro i
    simp

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50.GoodReduction

namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50
open NumberField IsDedekindDomain SchemesCurvesNs210 GoodReduction

public theorem mvpoly_poly_exists_lem : GoodReduction := by
  classical
  intro L K _ _ _ _ n u θ f A B D ι κ _ _ s e val_prod_le_lem_4 halg hadj witt_subspace_prop_of_mvpoly_poly_lem_138 hD hint
  choose p matrix_linear_eq_lem_7668 hps using fun i => hint i
  have hsurj : ∀ r : Algebra.adjoin L (Set.range u), ∃ Q : MvPolynomial (Fin n) L,
      MvPolynomial.aeval u Q = (r : K) := by
    intro r
    have hr : (r : K) ∈ (MvPolynomial.aeval (R := L) u).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact r.2
    obtain ⟨Q, hQ⟩ := hr
    exact ⟨Q, hQ⟩
  choose Q hQ using hsurj
  let MatrixLinearNs730 : Finset L := f.support.biUnion fun i => (f.coeff i).coeffs
  let CoreArithmeticNs2008 : Finset L := B.support.biUnion fun i => (B.coeff i).coeffs
  let LinearRecurrenceNs138 : Finset L :=
    Finset.univ.biUnion fun i => (p i).support.biUnion fun k => (Q ((p i).coeff k)).coeffs
  let C : Finset L := MatrixLinearNs730 ∪ CoreArithmeticNs2008 ∪ D.coeffs ∪ Finset.univ.image e ∪ LinearRecurrenceNs138
  have hfin : {w : HeightOneSpectrum (𝓞 L) | ∃ c ∈ C, c ≠ 0 ∧ w.valuation L c ≠ 1}.Finite := by
    have h_closed_hyp_32 : {w : HeightOneSpectrum (𝓞 L) | ∃ c ∈ C, c ≠ 0 ∧ w.valuation L c ≠ 1} =
        ⋃ c ∈ C.filter (· ≠ 0), {w | w.valuation L c ≠ 1} := by
      ext w
      simp [and_assoc]
    rw [h_closed_hyp_32]
    exact Set.Finite.biUnion (Finset.finite_toSet _) fun c hc =>
      prime_spectrum_val_abs_ne_lem_8 (Finset.mem_filter.1 hc).2
  refine ⟨hfin.toFinset, ?_⟩
  intro L' K' _ _ _ _ j φ hc w' hw'
  letI : Algebra L L' := j.toAlgebra
  obtain ⟨w, hw⟩ := prime_spectrum_prop_lem_2 (L := L) w'
  have matrix_linear_le_lem_796 : ∀ c ∈ C, c ≠ 0 → w'.valuation L' (j c) = 1 := by
    intro c h_eq_zero_hyp_128 hc0
    refine val_eq_of_prime_spectrum_lem_48 hw ?_
    by_contra coeff_ne_zero_of_val_lem
    exact hw' w (hfin.mem_toFinset.2 ⟨c, h_eq_zero_hyp_128, hc0, coeff_ne_zero_of_val_lem⟩) hw
  have hle : ∀ c ∈ C, w'.valuation L' (j c) ≤ 1 := by
    intro c h_eq_zero_hyp_128
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · exact (matrix_linear_le_lem_796 c h_eq_zero_hyp_128 hc0).le
  have h_step_hyp_40776 : ∀ P : Polynomial (MvPolynomial (Fin n) L),
      (P.support.biUnion fun i => (P.coeff i).coeffs) ⊆ C →
        ∀ i d, w'.valuation L' (j ((P.coeff i).coeff d)) ≤ 1 := by
    intro P hP i d
    by_cases h : (P.coeff i).coeff d = 0
    · simp [h]
    · refine hle _ (hP (Finset.mem_biUnion.2 ⟨i, ?_, MvPolynomial.coeff_mem_coeffs _ h⟩))
      rw [Polynomial.mem_support_iff]
      rintro h'
      rw [h'] at h
      simp at h
  letI : Algebra K K' := φ.toAlgebra
  letI : Algebra L K' := (φ.comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hc.1 x
  haveI : FiniteDimensional L L' := FiniteDimensional.right ℚ L L'
  have htop := CombinatoricsGraphNs168.combinatorics_graph_eq_lem_6364 j hc
  have h_step_hyp_18522 := ArtinGaloisConstantsNs.artin_galois_prop_lem_506 (K := L) (E := K) (F := L')
    fun x hx => halg x hx.isAlgebraic
  have hinj : Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom L K K') (IsScalarTower.toAlgHom L L' K')) :=
    ArtinGaloisConstantsNs.inj_prop_lem_238 h_step_hyp_18522 (Algebra.TensorProduct.productMap _ _).toRingHom
  have h_eq_hyp_6194 := mvpoly_poly_eq_lem_186 u j φ hc.1
  refine ⟨(schemes_curves_prop_of_inj_lem_4 u val_prod_le_lem_4 hinj htop).1, ?_, ?_, h_step_hyp_40776 f ?_,
    h_step_hyp_40776 B ?_, ?_, ?_, ?_, ?_⟩
  · set E' := IntermediateField.adjoin L' (Set.range (φ ∘ u) ∪ {φ θ})
    have hle' : IntermediateField.adjoin L (Set.range u ∪ {θ}) ≤
        (E'.restrictScalars L).comap (IsScalarTower.toAlgHom L K K') := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨i, rfl⟩ | h)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
      · rw [Set.mem_singleton_iff] at h
        subst h
        exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact hle' (hadj ▸ IntermediateField.mem_top : x ∈ IntermediateField.adjoin L (Set.range u ∪ {θ}))
  · rw [Polynomial.eval₂_map, h_eq_hyp_6194, ← Polynomial.hom_eval₂, witt_subspace_prop_of_mvpoly_poly_lem_138, map_zero]
  · intro x hx; simp only [C, MatrixLinearNs730, Finset.mem_union]; tauto
  · intro x hx; simp only [C, CoreArithmeticNs2008, Finset.mem_union]; tauto
  · intro d
    by_cases h : D.coeff d = 0
    · simp [h]
    · exact hle _ (by simp only [C, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr
        (MvPolynomial.coeff_mem_coeffs _ h))))
  · obtain ⟨d, hd⟩ := (MvPolynomial.ne_zero_iff).1 hD
    exact ⟨d, matrix_linear_le_lem_796 _ (by simp only [C, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr
      (MvPolynomial.coeff_mem_coeffs _ hd)))) hd⟩
  · intro k
    exact hle _ (by simp only [C, Finset.mem_union]; exact Or.inl (Or.inr (Finset.mem_image_of_mem _
      (Finset.mem_univ k))))
  · intro O h_eq_hyp_7290 i
    have hmem : ∀ k, φ ((p i).coeff k : K) ∈ O := by
      intro k
      by_cases hk : k ∈ (p i).support
      · rw [← hQ ((p i).coeff k)]
        have h1 := RingHom.congr_fun h_eq_hyp_6194 (Q ((p i).coeff k))
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
        rw [← h1, h_eq_hyp_7290]
        intro d
        rw [MvPolynomial.coeff_map]
        by_cases hd : (Q ((p i).coeff k)).coeff d = 0
        · simp [hd]
        · refine hle _ ?_
          simp only [C, LinearRecurrenceNs138, Finset.mem_union]
          exact Or.inr (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2
            ⟨k, hk, MvPolynomial.coeff_mem_coeffs _ hd⟩⟩)
      · rw [Polynomial.notMem_support_iff.1 hk]
        simp
    let P' : Polynomial K' := (p i).map (φ.comp (algebraMap (Algebra.adjoin L (Set.range u)) K))
    have hlifts : P' ∈ Polynomial.lifts (algebraMap O K') := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, hmem k⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts ((matrix_linear_eq_lem_7668 i).map _)
    have hI : IsIntegral O (φ (s i)) := by
      refine ⟨q, hqm, ?_⟩
      rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.hom_eval₂, hps i, map_zero]
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K')).1 hI
    rw [← hy]
    exact y.2

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50
