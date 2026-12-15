import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.PolynomialRingsNs1726PolynomialRingsEq

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.WittSubspaceNs640
open Genus IsDedekindDomain HeightOneSpectrum


theorem ideal_prime_iff_of_fin_place_lem_2 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (t : K) :
    t ∈ valuationSubringAtPrime K v.maximalIdeal ↔ v t ≤ 1 := by
  rw [valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
    ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  rw [adicAbv_def]
  simp only [NNReal.coe_le_one]
  exact (WithZeroMulInt.toNNReal_le_one_iff (one_lt_absNorm_nnreal _)).symm

theorem val_iff_lem_2 {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) : IsUnit t ↔ v (t : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (ideal_prime_iff_of_fin_place_lem_2 v _).1 u.1.2
    have h2 := (ideal_prime_iff_of_fin_place_lem_2 v _).1 u.2.2
    have h3 : v ((u.1 : K)) * v ((u.2 : K)) = 1 := by
      rw [← map_mul]
      have : ((u.1 : K)) * (u.2 : K) = 1 := by
        exact_mod_cast congrArg (fun s : valuationSubringAtPrime K v.maximalIdeal => (s : K)) u.val_inv
      rw [this, map_one]
    have h0 : 0 ≤ v ((u.1 : K)) := by positivity
    have h_deriv_hyp_28 : 0 ≤ v ((u.2 : K)) := by positivity
    nlinarith
  · intro h
    have ht : (t : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : (t : K)⁻¹ ∈ valuationSubringAtPrime K v.maximalIdeal := by
      rw [ideal_prime_iff_of_fin_place_lem_2, map_inv₀, h, inv_one]
    refine ⟨⟨t, ⟨_, hinv⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [ht]

theorem ideal_prime_iff_of_fin_place_lem {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) :
    t ∈ IsLocalRing.maximalIdeal (valuationSubringAtPrime K v.maximalIdeal) ↔ v (t : K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, val_iff_lem_2]
  have := (ideal_prime_iff_of_fin_place_lem_2 v _).1 t.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h h'; exact (ne_of_lt h) h'

theorem ideal_prime_prop_of_fin_place_lem {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsDiscreteValuationRing (valuationSubringAtPrime K v.maximalIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v.maximalIdeal.ne_bot _

theorem schemes_curves_finite_of_ideal_lem {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    Finite (IsLocalRing.ResidueField (valuationSubringAtPrime K v.maximalIdeal)) :=
  Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.maximalIdeal.asIdeal
    (valuationSubringAtPrime K v.maximalIdeal)).toEquiv

theorem witt_subspace_prop_lem_984 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : PolynomialRingsNs232 R) (h : IsNodal G) :
    IsNodal (map f G) := by
  intro L _ _ x y i hx hy h0 hg hh
  let _ : Algebra R L := ((algebraMap S L).comp f).toAlgebra
  have key : ∀ p : PolynomialRingsNs232 R, aeval x (map f p) = aeval x p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    rfl
  refine h L x y i hx hy ?_ ?_ ?_
  · rwa [← key]
  · funext j
    have := congrFun hg j
    simp only [deriv_sum_eq_lem_42, Pi.zero_apply] at this ⊢
    rwa [pderiv_map, key] at this
  · intro j hj
    have := hh j hj
    simpa only [pderiv_map, key] using this

theorem witt_subspace_prop_lem_242 {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : ConvexMeasureNs78 (S : Set K) f)
    (hg : ConvexMeasureNs78 (S : Set K) g) : ConvexMeasureNs78 (S : Set K) (f * g) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact S.sum_mem fun mvpolyPolyAbsDef_78 _ => S.mul_mem (hf _) (hg _)

theorem matrix_linear_prop_of_ideal_lem_42 {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : ConvexMeasureNs78 (S : Set K) f)
    (hg : ConvexMeasureNs78 (S : Set K) g) : ConvexMeasureNs78 (S : Set K) (f + g) := by
  intro n
  rw [HahnSeries.coeff_add]
  exact S.add_mem (hf _) (hg _)

theorem witt_subspace_prop_lem_312 {K : Type} [Field K] (S : Subring K) {μ : K} (hμ : μ ∈ S) :
    ConvexMeasureNs78 (S : Set K) (HahnSeries.C μ : K⸨X⸩) := by
  intro n
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs
  · exact hμ
  · exact S.zero_mem

theorem witt_subspace_exists_lem_74 {K : Type} [Field K] (S : Subring K)
    (hS : ∀ r : K, r ∉ S → r⁻¹ ∈ S) {y z : K⸨X⸩} (hy : ConvexMeasureNs78 (S : Set K) y)
    (hz : ConvexMeasureNs78 (S : Set K) z) (f : K⸨X⸩) (hf : f ∈ Algebra.adjoin K {y, z}) :
    ∃ μ ∈ S, μ ≠ 0 ∧ ConvexMeasureNs78 (S : Set K) (HahnSeries.C μ * f) := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    refine ⟨1, S.one_mem, one_ne_zero, ?_⟩
    rw [map_one, one_mul]
    rcases hg with rfl | rfl
    · exact hy
    · exact hz
  | algebraMap r =>
    rw [show algebraMap K K⸨X⸩ r = HahnSeries.C r from LaurentSeries.algebraMap_apply _ _]
    by_cases hr : r ∈ S
    · exact ⟨1, S.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact witt_subspace_prop_lem_312 S hr⟩
    · have hr0 : r ≠ 0 := fun h => hr (h ▸ S.zero_mem)
      refine ⟨r⁻¹, hS r hr, inv_ne_zero hr0, ?_⟩
      rw [← map_mul, inv_mul_cancel₀ hr0]
      exact witt_subspace_prop_lem_312 S S.one_mem
  | add f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, h_lt_hyp_468, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 h_lt_hyp_468, ?_⟩
    have : HahnSeries.C (μ * ν) * (f + g) =
        HahnSeries.C ν * (HahnSeries.C μ * f) + HahnSeries.C μ * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact matrix_linear_prop_of_ideal_lem_42 S (witt_subspace_prop_lem_242 S (witt_subspace_prop_lem_312 S hν) hfμ) (witt_subspace_prop_lem_242 S (witt_subspace_prop_lem_312 S hμ) hgν)
  | mul f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, h_lt_hyp_468, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 h_lt_hyp_468, ?_⟩
    have : HahnSeries.C (μ * ν) * (f * g) = (HahnSeries.C μ * f) * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact witt_subspace_prop_lem_242 S hfμ hgν

theorem witt_subspace_prop_lem_314 {K : Type} [Field K] {G : PolynomialRingsNs232 K} {x : Fin 3 → K} {X : Fin 3 → K⸨X⸩} {ρ : K⸨X⸩}
    (h : IsDerivCoeffEqZeroPred G x X ρ) {b : K} (hb : b ≠ 0) :
    IsDerivCoeffEqZeroPred (C b * G) x X (HahnSeries.C b⁻¹ * ρ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc : ∀ n, (HahnSeries.C b⁻¹ * ρ).coeff n = b⁻¹ * ρ.coeff n := by
    intro n; rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · rw [map_mul, h1, mul_zero]
  · intro n hn; rw [hc, h3 n hn, mul_zero]
  · rw [hc]; exact (isUnit_iff_ne_zero.2 (inv_ne_zero hb)).mul h4
  · rw [h5]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, deriv_sum_eq_lem_42, pderiv_C_mul, map_mul, aeval_C]
    rw [show algebraMap K K⸨X⸩ b = HahnSeries.C b from LaurentSeries.algebraMap_apply _ _]
    rw [mul_comm (HahnSeries.C b⁻¹) ρ, mul_assoc ρ, ← mul_assoc (HahnSeries.C b⁻¹), ← map_mul,
      inv_mul_cancel₀ hb, map_one, one_mul]

theorem artin_galois_eq_of_mvpoly_poly_lem_134 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : PolynomialRingsNs232 R) : φ (value_2 Δ G) = value_2 Δ (map φ G) := by
  simp only [value_2, coeff_map]
  exact MvPolynomial.comp_aeval_apply _ φ.toIntAlgHom Δ

theorem witt_subspace_prop_lem_372 {K L' : Type} [Field K] [Field L'] (φ : K →+* L') {G : PolynomialRingsNs232 K}
    (hs : IsSmoothForm G) {a : K} (ha : a ≠ 0) : IsSmoothForm (map φ (C a * G)) := by
  intro L _ ρ x h1 h2
  have hρ : ρ (φ a) ≠ 0 := by simp [ha]
  apply hs L (ρ.comp φ) x
  · rw [eval₂_map, eval₂_mul, eval₂_C] at h1
    exact (mul_eq_zero.1 h1).resolve_left hρ
  · intro i
    have := h2 i
    rw [pderiv_map, eval₂_map, pderiv_C_mul, eval₂_mul, eval₂_C] at this
    exact (mul_eq_zero.1 this).resolve_left hρ

theorem mvpoly_poly_fin_place_le_lem_2 {K : Type} [Field K] {S T : Set K} {f : K⸨X⸩} (hf : ConvexMeasureNs78 S f) (h : S ⊆ T) : ConvexMeasureNs78 T f :=
  fun n => h (hf n)

theorem witt_subspace_prop_of_mvpoly_poly_lem_206 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : IsSuppCoeffSumIffPred δ Δ)
    (schemes_curves_eq_of_inj_coeff_lem : MatrixLinearNs110.FinPlaceInjStruct4) (fs : PolynomialRingsNs2032) (matrix_linear_eq_lem_7754 : ArtinGaloisNs3152)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) (core_arithmetic_eq_lem_15176 : v ∈ MatrixLinearNs110.InjSurjStruct E {w})
    (G : PolynomialRingsNs232 F) (hG : G.IsHomogeneous δ) (hs : IsSmoothForm G) (a : F) (ha : ∀ m, w (a * G.coeff m) ≤ 1)
    (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (hb : IsDerivCoeffEqZeroPred (map (algebraMap F E) G) x X' ρ') (hc : c ≠ 0)
    (h_subset_hyp_160 : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hy : ConvexMeasureNs78 {t | v t ≤ 1} y)
    (hz : ConvexMeasureNs78 {t | v t ≤ 1} z) :
    ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a)) ^ 2 *
        v (algebraMap F E (value_2 Δ (C a * G))) ≤ 1 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → value_2 Δ (C a * G) ≠ s * t) →
        (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) ≤ 1) := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    simp
  have := ideal_prime_prop_of_fin_place_lem v
  have := ideal_prime_prop_of_fin_place_lem w
  have := schemes_curves_finite_of_ideal_lem w
  set IsValIffPred14 := valuationSubringAtPrime F w.maximalIdeal
  set ArtinGaloisNs2824 := valuationSubringAtPrime E v.maximalIdeal
  have hle : ∀ t : F, v (algebraMap F E t) ≤ 1 ↔ w t ≤ 1 := fun t => ((schemes_curves_eq_of_inj_coeff_lem.2.2.1 F E).2.2 w v core_arithmetic_eq_lem_15176 t).1
  have heq1 : ∀ t : F, v (algebraMap F E t) = 1 ↔ w t = 1 := fun t => ((schemes_curves_eq_of_inj_coeff_lem.2.2.1 F E).2.2 w v core_arithmetic_eq_lem_15176 t).2
  let ι : IsValIffPred14 →+* ArtinGaloisNs2824 := ((algebraMap F E).comp IsValIffPred14.subtype).codRestrict ArtinGaloisNs2824
    (fun t => (ideal_prime_iff_of_fin_place_lem_2 v _).2 ((hle t).2 ((ideal_prime_iff_of_fin_place_lem_2 w _).1 t.2)))
  have hι : ∀ t : IsValIffPred14, ((ι t : ArtinGaloisNs2824) : E) = algebraMap F E t := fun t => rfl
  have : IsLocalHom ι := ⟨fun t ht => by
    rw [val_iff_lem_2 v, hι] at ht
    rw [val_iff_lem_2 w]
    exact (heq1 _).1 ht⟩
  have h_step_hyp_40776 : ∀ m, (C a * G).coeff m ∈ IsValIffPred14 := fun m => by
    rw [coeff_C_mul, ideal_prime_iff_of_fin_place_lem_2]; exact ha m
  let IsNormExistsPred56 : PolynomialRingsNs232 IsValIffPred14 := ∑ m ∈ (C a * G).support, monomial m (⟨(C a * G).coeff m, h_step_hyp_40776 m⟩ : IsValIffPred14)
  have h_step_hyp_32586 : ∀ m, ((IsNormExistsPred56.coeff m : IsValIffPred14) : F) = (C a * G).coeff m := fun m => by
    simp only [IsNormExistsPred56, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff] at h
      simp [h]
  have h_eq_hyp_838 : map (algebraMap IsValIffPred14 F) IsNormExistsPred56 = C a * G := by
    ext m; rw [coeff_map]; exact h_step_hyp_32586 m
  have h_step_hyp_55322 : (C a * G).IsHomogeneous δ := by simpa using (isHomogeneous_C (Fin 3) a).mul hG
  have h_step_hyp_21760 : IsNormExistsPred56.IsHomogeneous δ := by
    intro m hm
    exact h_step_hyp_55322 (fun h0 => hm (Subtype.ext (by rw [h_step_hyp_32586, h0]; rfl)))
  have h_step_hyp_7390 : map (algebraMap ArtinGaloisNs2824 E) (map ι IsNormExistsPred56) = map (algebraMap F E) (C a * G) := by
    rw [map_map, ← h_eq_hyp_838, map_map]; rfl
  have zmodDef_48 : algebraMap ArtinGaloisNs2824 E (value_2 Δ (map ι IsNormExistsPred56)) = algebraMap F E (value_2 Δ (C a * G)) := by
    rw [artin_galois_eq_of_mvpoly_poly_lem_134, h_step_hyp_7390, ← artin_galois_eq_of_mvpoly_poly_lem_134]
  have h_le_hyp_566 : IsSmoothForm (map (algebraMap F E) (C a * G)) := witt_subspace_prop_lem_372 _ hs ha0
  have h_eq_hyp_1824 : (map (algebraMap F E) (C a * G)).IsHomogeneous δ := h_step_hyp_55322.map _
  have coeff_ne_zero_of_val_lem : value_2 Δ (map ι IsNormExistsPred56) ≠ 0 := by
    intro h0
    have h1 := zmodDef_48
    rw [h0, map_zero, artin_galois_eq_of_mvpoly_poly_lem_134] at h1
    exact PolynomialRingsNs1726.polynomial_rings_ne_zero_of_mvpoly_poly_lem_66 (by omega) hΔ _ h_eq_hyp_1824 h_le_hyp_566 h1.symm
  have h_mem_hyp_4078 : algebraMap F E a ≠ 0 := (map_ne_zero _).2 ha0
  have h_step_hyp_47926 : IsDerivCoeffEqZeroPred (map (algebraMap ArtinGaloisNs2824 E) (map ι IsNormExistsPred56)) x X'
      (HahnSeries.C (algebraMap F E a)⁻¹ * ρ') := by
    rw [h_step_hyp_7390, map_mul, map_C]; exact witt_subspace_prop_lem_314 hb h_mem_hyp_4078
  have h_mem_hyp_3180 : ∀ r : E, r ∉ ArtinGaloisNs2824.toSubring → r⁻¹ ∈ ArtinGaloisNs2824.toSubring :=
    fun r hr => (ArtinGaloisNs2824.mem_or_inv_mem r).resolve_left hr
  have hsub : {t : E | v t ≤ 1} ⊆ (ArtinGaloisNs2824.toSubring : Set E) := fun t ht => (ideal_prime_iff_of_fin_place_lem_2 v t).2 ht
  choose μ hμ hμ0 h_step_hyp_18784 using fun j => witt_subspace_exists_lem_74 ArtinGaloisNs2824.toSubring h_mem_hyp_3180 (mvpoly_poly_fin_place_le_lem_2 hy hsub)
    (mvpoly_poly_fin_place_le_lem_2 hz hsub) _ (h_subset_hyp_160 j)
  have hrange : (ArtinGaloisNs2824.toSubring : Set E) ⊆ ((algebraMap ArtinGaloisNs2824 E).range : Set E) := fun t ht => ⟨⟨t, ht⟩, rfl⟩
  have hW : ∀ j, ConvexMeasureNs78 ((algebraMap ArtinGaloisNs2824 E).range : Set E) (HahnSeries.C (∏ k, μ k) * c * X' j) := by
    intro j
    refine mvpoly_poly_fin_place_le_lem_2 ?_ hrange
    have : HahnSeries.C (∏ k, μ k) * c * X' j =
        HahnSeries.C (∏ k ∈ Finset.univ.erase j, μ k) * (HahnSeries.C (μ j) * (c * X' j)) := by
      rw [← Finset.prod_erase_mul Finset.univ μ (Finset.mem_univ j), map_mul]; ring
    rw [this]
    exact witt_subspace_prop_lem_242 _ (witt_subspace_prop_lem_312 _ (ArtinGaloisNs2824.toSubring.prod_mem fun k _ => hμ k)) (h_step_hyp_18784 j)
  have prop_fld_290 : HahnSeries.C (∏ k, μ k) * c ≠ 0 :=
    mul_ne_zero (by simp [Finset.prod_ne_zero_iff, hμ0]) hc
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j => v (x j))
  have key := fs δ Δ hδ hΔ ArtinGaloisNs2824 E (map ι IsNormExistsPred56) x X' (HahnSeries.C (algebraMap F E a)⁻¹ * ρ')
    (HahnSeries.C (∏ k, μ k) * c) i (h_step_hyp_21760.map ι) coeff_ne_zero_of_val_lem hx h_step_hyp_47926 prop_fld_290 hW
  have hR : ∀ t, t ∈ (algebraMap ArtinGaloisNs2824 E).range → v t ≤ 1 := by
    rintro t ⟨s, rfl⟩; exact (ideal_prime_iff_of_fin_place_lem_2 v _).1 s.2
  have h_coeff_eq_hyp_14 : (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0 = (algebraMap F E a)⁻¹ * ρ'.coeff 0 := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have sumDef_264 : v (x i ^ (δ - 3) * (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0) =
      (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) := by
    rw [h_coeff_eq_hyp_14, map_mul, map_pow, map_mul, map_inv₀, ← hi]; ring
  refine ⟨?_, fun h_step_hyp_37360 => ?_⟩
  · have h1 := hR _ key.1
    rwa [zmodDef_48, map_mul, map_pow, sumDef_264] at h1
  · have h_step_hyp_41780 : value_2 Δ IsNormExistsPred56 ∉ IsLocalRing.maximalIdeal IsValIffPred14 ^ 2 := by
      intro hm
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible IsValIffPred14
      have h_ideal_hyp_28 : ϖ ∈ IsLocalRing.maximalIdeal IsValIffPred14 := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
      obtain ⟨u, hu⟩ := hm
      have h_ideal_mem_hyp_22 : ϖ * u ∈ IsLocalRing.maximalIdeal IsValIffPred14 := Ideal.mul_mem_right _ _ h_ideal_hyp_28
      apply h_step_hyp_37360 (ϖ : F) ((ϖ * u : IsValIffPred14) : F) ((ideal_prime_iff_of_fin_place_lem w _).1 h_ideal_hyp_28)
        ((ideal_prime_iff_of_fin_place_lem w _).1 h_ideal_mem_hyp_22)
      have h2 : algebraMap IsValIffPred14 F (value_2 Δ IsNormExistsPred56) = value_2 Δ (C a * G) := by rw [artin_galois_eq_of_mvpoly_poly_lem_134, h_eq_hyp_838]
      rw [← h2, ← hu]
      show (algebraMap IsValIffPred14 F) (u * ϖ ^ 2) = algebraMap IsValIffPred14 F ϖ * algebraMap IsValIffPred14 F (ϖ * u)
      rw [map_mul, map_mul, map_pow]
      ring
    have h_step_hyp_55254 := matrix_linear_eq_lem_7754 δ Δ hδ hΔ IsValIffPred14 IsNormExistsPred56 h_step_hyp_21760 h_step_hyp_41780
    have h_step_hyp_10338 : IsNodal (map (IsLocalRing.residue ArtinGaloisNs2824) (map ι IsNormExistsPred56)) := by
      rw [map_map, ← IsLocalRing.ResidueField.map_comp_residue, ← map_map]
      exact witt_subspace_prop_lem_984 _ _ h_step_hyp_55254
    have h1 := hR _ (key.2 h_step_hyp_10338)
    rwa [sumDef_264] at h1

end Arithmetic2.MilnorWood.PolynomialRingsNs482.WittSubspaceNs640
