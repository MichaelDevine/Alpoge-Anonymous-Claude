import Proofs.General.AuxLemmas912
import Proofs.NumberField.NumberFieldMvpolyLaurentEq2

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3794
open AuxNs3968 IsDedekindDomain HeightOneSpectrum


theorem aux_sym_8543 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (t : K) :
    t ∈ valuationSubringAtPrime K v.maximalIdeal ↔ v t ≤ 1 := by
  rw [valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
    ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  rw [adicAbv_def]
  simp only [NNReal.coe_le_one]
  exact (WithZeroMulInt.toNNReal_le_one_iff (one_lt_absNorm_nnreal _)).symm

theorem aux_iff_lem_14 {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) : IsUnit t ↔ v (t : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (aux_sym_8543 v _).1 u.1.2
    have h2 := (aux_sym_8543 v _).1 u.2.2
    have h3 : v ((u.1 : K)) * v ((u.2 : K)) = 1 := by
      rw [← map_mul]
      have : ((u.1 : K)) * (u.2 : K) = 1 := by
        exact_mod_cast congrArg (fun s : valuationSubringAtPrime K v.maximalIdeal => (s : K)) u.val_inv
      rw [this, map_one]
    have h0 : 0 ≤ v ((u.1 : K)) := by positivity
    have h_step_51736 : 0 ≤ v ((u.2 : K)) := by positivity
    nlinarith
  · intro h
    have ht : (t : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : (t : K)⁻¹ ∈ valuationSubringAtPrime K v.maximalIdeal := by
      rw [aux_sym_8543, map_inv₀, h, inv_one]
    refine ⟨⟨t, ⟨_, hinv⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [ht]

theorem aux_iff_lem_5 {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) :
    t ∈ IsLocalRing.maximalIdeal (valuationSubringAtPrime K v.maximalIdeal) ↔ v (t : K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, aux_iff_lem_14]
  have := (aux_sym_8543 v _).1 t.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h h'; exact (ne_of_lt h) h'

theorem of_number_field_place_lem_20 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsDiscreteValuationRing (valuationSubringAtPrime K v.maximalIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v.maximalIdeal.ne_bot _

theorem aux_lem_1297 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    Finite (IsLocalRing.ResidueField (valuationSubringAtPrime K v.maximalIdeal)) :=
  Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.maximalIdeal.asIdeal
    (valuationSubringAtPrime K v.maximalIdeal)).toEquiv

theorem of_ring_hom_lem_213 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : AuxNs781 R) (h : auxDef_4549 G) :
    auxDef_4549 (map f G) := by
  intro L _ _ x y i hx hy h0 hg hh
  let _ : Algebra R L := ((algebraMap S L).comp f).toAlgebra
  have key : ∀ p : AuxNs781 R, aeval x (map f p) = aeval x p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    rfl
  refine h L x y i hx hy ?_ ?_ ?_
  · rwa [← key]
  · funext j
    have := congrFun hg j
    simp only [aux_sym_5438, Pi.zero_apply] at this ⊢
    rwa [pderiv_map, key] at this
  · intro j hj
    have := hh j hj
    simpa only [pderiv_map, key] using this

theorem of_laurent_subring_lem_2 {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : AuxNs381 (S : Set K) f)
    (hg : AuxNs381 (S : Set K) g) : AuxNs381 (S : Set K) (f * g) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact S.sum_mem fun aux_sym_9412 _ => S.mul_mem (hf _) (hg _)

theorem aux_lem_23324 {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : AuxNs381 (S : Set K) f)
    (hg : AuxNs381 (S : Set K) g) : AuxNs381 (S : Set K) (f + g) := by
  intro n
  rw [HahnSeries.coeff_add]
  exact S.add_mem (hf _) (hg _)

theorem laurent_of_subring_lem {K : Type} [Field K] (S : Subring K) {μ : K} (hμ : μ ∈ S) :
    AuxNs381 (S : Set K) (HahnSeries.C μ : K⸨X⸩) := by
  intro n
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs
  · exact hμ
  · exact S.zero_mem

theorem laurent_ne_zero_of_subring_lem {K : Type} [Field K] (S : Subring K)
    (hS : ∀ r : K, r ∉ S → r⁻¹ ∈ S) {y z : K⸨X⸩} (hy : AuxNs381 (S : Set K) y)
    (hz : AuxNs381 (S : Set K) z) (f : K⸨X⸩) (hf : f ∈ Algebra.adjoin K {y, z}) :
    ∃ μ ∈ S, μ ≠ 0 ∧ AuxNs381 (S : Set K) (HahnSeries.C μ * f) := by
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
    · exact ⟨1, S.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact laurent_of_subring_lem S hr⟩
    · have hr0 : r ≠ 0 := fun h => hr (h ▸ S.zero_mem)
      refine ⟨r⁻¹, hS r hr, inv_ne_zero hr0, ?_⟩
      rw [← map_mul, inv_mul_cancel₀ hr0]
      exact laurent_of_subring_lem S S.one_mem
  | add f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, h_step_12390, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 h_step_12390, ?_⟩
    have : HahnSeries.C (μ * ν) * (f + g) =
        HahnSeries.C ν * (HahnSeries.C μ * f) + HahnSeries.C μ * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact aux_lem_23324 S (of_laurent_subring_lem_2 S (laurent_of_subring_lem S hν) hfμ) (of_laurent_subring_lem_2 S (laurent_of_subring_lem S hμ) hgν)
  | mul f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, h_step_12390, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 h_step_12390, ?_⟩
    have : HahnSeries.C (μ * ν) * (f * g) = (HahnSeries.C μ * f) * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact of_laurent_subring_lem_2 S hfμ hgν

theorem laurent_lem_5 {K : Type} [Field K] {G : AuxNs781 K} {x : Fin 3 → K} {X : Fin 3 → K⸨X⸩} {ρ : K⸨X⸩}
    (h : laurentDef_15 G x X ρ) {b : K} (hb : b ≠ 0) :
    laurentDef_15 (C b * G) x X (HahnSeries.C b⁻¹ * ρ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc : ∀ n, (HahnSeries.C b⁻¹ * ρ).coeff n = b⁻¹ * ρ.coeff n := by
    intro n; rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · rw [map_mul, h1, mul_zero]
  · intro n hn; rw [hc, h3 n hn, mul_zero]
  · rw [hc]; exact (isUnit_iff_ne_zero.2 (inv_ne_zero hb)).mul h4
  · rw [h5]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, aux_sym_5438, pderiv_C_mul, map_mul, aeval_C]
    rw [show algebraMap K K⸨X⸩ b = HahnSeries.C b from LaurentSeries.algebraMap_apply _ _]
    rw [mul_comm (HahnSeries.C b⁻¹) ρ, mul_assoc ρ, ← mul_assoc (HahnSeries.C b⁻¹), ← map_mul,
      inv_mul_cancel₀ hb, map_one, one_mul]

theorem aux_eq_lem_5541 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : AuxNs781 R) : φ (aux_sym_42 Δ G) = aux_sym_42 Δ (map φ G) := by
  simp only [aux_sym_42, coeff_map]
  exact MvPolynomial.comp_aeval_apply _ φ.toIntAlgHom Δ

theorem of_ring_hom_lem_87 {K L' : Type} [Field K] [Field L'] (φ : K →+* L') {G : AuxNs781 K}
    (hs : mvpolyDef_82 G) {a : K} (ha : a ≠ 0) : mvpolyDef_82 (map φ (C a * G)) := by
  intro L _ ρ x h1 h2
  have hρ : ρ (φ a) ≠ 0 := by simp [ha]
  apply hs L (ρ.comp φ) x
  · rw [eval₂_map, eval₂_mul, eval₂_C] at h1
    exact (mul_eq_zero.1 h1).resolve_left hρ
  · intro i
    have := h2 i
    rw [pderiv_map, eval₂_map, pderiv_C_mul, eval₂_mul, eval₂_C] at this
    exact (mul_eq_zero.1 this).resolve_left hρ

theorem of_laurent_lem_29 {K : Type} [Field K] {S T : Set K} {f : K⸨X⸩} (hf : AuxNs381 S f) (h : S ⊆ T) : AuxNs381 T f :=
  fun n => h (hf n)

theorem le_of_number_field_alg_hom_lem_2 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : mvpolyCoeffSumDef_32 δ Δ)
    (aux_sym_7091 : aux_sym_279.numberFieldPlaceAlgHomDef_4) (fs : AuxNs6065) (aux_sym_6153 : AuxNs6813)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) (aux_sym_6589 : v ∈ aux_sym_279.aux_sym_325 E {w})
    (G : AuxNs781 F) (hG : G.IsHomogeneous δ) (hs : mvpolyDef_82 G) (a : F) (ha : ∀ m, w (a * G.coeff m) ≤ 1)
    (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (hb : laurentDef_15 (map (algebraMap F E) G) x X' ρ') (hc : c ≠ 0)
    (h_step_31711 : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hy : AuxNs381 {t | v t ≤ 1} y)
    (hz : AuxNs381 {t | v t ≤ 1} z) :
    ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a)) ^ 2 *
        v (algebraMap F E (aux_sym_42 Δ (C a * G))) ≤ 1 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → aux_sym_42 Δ (C a * G) ≠ s * t) →
        (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) ≤ 1) := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    simp
  have := of_number_field_place_lem_20 v
  have := of_number_field_place_lem_20 w
  have := aux_lem_1297 w
  set aux_sym_3723 := valuationSubringAtPrime F w.maximalIdeal
  set aux_sym_9773 := valuationSubringAtPrime E v.maximalIdeal
  have hle : ∀ t : F, v (algebraMap F E t) ≤ 1 ↔ w t ≤ 1 := fun t => ((aux_sym_7091.2.2.1 F E).2.2 w v aux_sym_6589 t).1
  have heq1 : ∀ t : F, v (algebraMap F E t) = 1 ↔ w t = 1 := fun t => ((aux_sym_7091.2.2.1 F E).2.2 w v aux_sym_6589 t).2
  let ι : aux_sym_3723 →+* aux_sym_9773 := ((algebraMap F E).comp aux_sym_3723.subtype).codRestrict aux_sym_9773
    (fun t => (aux_sym_8543 v _).2 ((hle t).2 ((aux_sym_8543 w _).1 t.2)))
  have hι : ∀ t : aux_sym_3723, ((ι t : aux_sym_9773) : E) = algebraMap F E t := fun t => rfl
  have : IsLocalHom ι := ⟨fun t ht => by
    rw [aux_iff_lem_14 v, hι] at ht
    rw [aux_iff_lem_14 w]
    exact (heq1 _).1 ht⟩
  have h_step_36023 : ∀ m, (C a * G).coeff m ∈ aux_sym_3723 := fun m => by
    rw [coeff_C_mul, aux_sym_8543]; exact ha m
  let aux_sym_5668 : AuxNs781 aux_sym_3723 := ∑ m ∈ (C a * G).support, monomial m (⟨(C a * G).coeff m, h_step_36023 m⟩ : aux_sym_3723)
  have h_step_28717 : ∀ m, ((aux_sym_5668.coeff m : aux_sym_3723) : F) = (C a * G).coeff m := fun m => by
    simp only [aux_sym_5668, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff] at h
      simp [h]
  have h_step_4985 : map (algebraMap aux_sym_3723 F) aux_sym_5668 = C a * G := by
    ext m; rw [coeff_map]; exact h_step_28717 m
  have h_step_48981 : (C a * G).IsHomogeneous δ := by simpa using (isHomogeneous_C (Fin 3) a).mul hG
  have h_step_19256 : aux_sym_5668.IsHomogeneous δ := by
    intro m hm
    exact h_step_48981 (fun h0 => hm (Subtype.ext (by rw [h_step_28717, h0]; rfl)))
  have h_step_6484 : map (algebraMap aux_sym_9773 E) (map ι aux_sym_5668) = map (algebraMap F E) (C a * G) := by
    rw [map_map, ← h_step_4985, map_map]; rfl
  have aux_sym_1515 : algebraMap aux_sym_9773 E (aux_sym_42 Δ (map ι aux_sym_5668)) = algebraMap F E (aux_sym_42 Δ (C a * G)) := by
    rw [aux_eq_lem_5541, h_step_6484, ← aux_eq_lem_5541]
  have h_step_2048 : mvpolyDef_82 (map (algebraMap F E) (C a * G)) := of_ring_hom_lem_87 _ hs ha0
  have h_step_10390 : (map (algebraMap F E) (C a * G)).IsHomogeneous δ := h_step_48981.map _
  have aux_sym_8036 : aux_sym_42 Δ (map ι aux_sym_5668) ≠ 0 := by
    intro h0
    have h1 := aux_sym_1515
    rw [h0, map_zero, aux_eq_lem_5541] at h1
    exact NumberFieldMvpolyNs28.ne_zero_of_mvpoly_lem_23 (by omega) hΔ _ h_step_10390 h_step_2048 h1.symm
  have h_step_52434 : algebraMap F E a ≠ 0 := (map_ne_zero _).2 ha0
  have h_step_42392 : laurentDef_15 (map (algebraMap aux_sym_9773 E) (map ι aux_sym_5668)) x X'
      (HahnSeries.C (algebraMap F E a)⁻¹ * ρ') := by
    rw [h_step_6484, map_mul, map_C]; exact laurent_lem_5 hb h_step_52434
  have h_step_41095 : ∀ r : E, r ∉ aux_sym_9773.toSubring → r⁻¹ ∈ aux_sym_9773.toSubring :=
    fun r hr => (aux_sym_9773.mem_or_inv_mem r).resolve_left hr
  have hsub : {t : E | v t ≤ 1} ⊆ (aux_sym_9773.toSubring : Set E) := fun t ht => (aux_sym_8543 v t).2 ht
  choose μ hμ hμ0 h_step_16591 using fun j => laurent_ne_zero_of_subring_lem aux_sym_9773.toSubring h_step_41095 (of_laurent_lem_29 hy hsub)
    (of_laurent_lem_29 hz hsub) _ (h_step_31711 j)
  have hrange : (aux_sym_9773.toSubring : Set E) ⊆ ((algebraMap aux_sym_9773 E).range : Set E) := fun t ht => ⟨⟨t, ht⟩, rfl⟩
  have hW : ∀ j, AuxNs381 ((algebraMap aux_sym_9773 E).range : Set E) (HahnSeries.C (∏ k, μ k) * c * X' j) := by
    intro j
    refine of_laurent_lem_29 ?_ hrange
    have : HahnSeries.C (∏ k, μ k) * c * X' j =
        HahnSeries.C (∏ k ∈ Finset.univ.erase j, μ k) * (HahnSeries.C (μ j) * (c * X' j)) := by
      rw [← Finset.prod_erase_mul Finset.univ μ (Finset.mem_univ j), map_mul]; ring
    rw [this]
    exact of_laurent_subring_lem_2 _ (laurent_of_subring_lem _ (aux_sym_9773.toSubring.prod_mem fun k _ => hμ k)) (h_step_16591 j)
  have aux_sym_1661 : HahnSeries.C (∏ k, μ k) * c ≠ 0 :=
    mul_ne_zero (by simp [Finset.prod_ne_zero_iff, hμ0]) hc
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j => v (x j))
  have key := fs δ Δ hδ hΔ aux_sym_9773 E (map ι aux_sym_5668) x X' (HahnSeries.C (algebraMap F E a)⁻¹ * ρ')
    (HahnSeries.C (∏ k, μ k) * c) i (h_step_19256.map ι) aux_sym_8036 hx h_step_42392 aux_sym_1661 hW
  have hR : ∀ t, t ∈ (algebraMap aux_sym_9773 E).range → v t ≤ 1 := by
    rintro t ⟨s, rfl⟩; exact (aux_sym_8543 v _).1 s.2
  have h_step_8365 : (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0 = (algebraMap F E a)⁻¹ * ρ'.coeff 0 := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have aux_sym_4336 : v (x i ^ (δ - 3) * (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0) =
      (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) := by
    rw [h_step_8365, map_mul, map_pow, map_mul, map_inv₀, ← hi]; ring
  refine ⟨?_, fun h_step_32982 => ?_⟩
  · have h1 := hR _ key.1
    rwa [aux_sym_1515, map_mul, map_pow, aux_sym_4336] at h1
  · have h_step_36865 : aux_sym_42 Δ aux_sym_5668 ∉ IsLocalRing.maximalIdeal aux_sym_3723 ^ 2 := by
      intro hm
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible aux_sym_3723
      have h_step_9465 : ϖ ∈ IsLocalRing.maximalIdeal aux_sym_3723 := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
      obtain ⟨u, hu⟩ := hm
      have h_step_14813 : ϖ * u ∈ IsLocalRing.maximalIdeal aux_sym_3723 := Ideal.mul_mem_right _ _ h_step_9465
      apply h_step_32982 (ϖ : F) ((ϖ * u : aux_sym_3723) : F) ((aux_iff_lem_5 w _).1 h_step_9465)
        ((aux_iff_lem_5 w _).1 h_step_14813)
      have h2 : algebraMap aux_sym_3723 F (aux_sym_42 Δ aux_sym_5668) = aux_sym_42 Δ (C a * G) := by rw [aux_eq_lem_5541, h_step_4985]
      rw [← h2, ← hu]
      show (algebraMap aux_sym_3723 F) (u * ϖ ^ 2) = algebraMap aux_sym_3723 F ϖ * algebraMap aux_sym_3723 F (ϖ * u)
      rw [map_mul, map_mul, map_pow]
      ring
    have h_step_48930 := aux_sym_6153 δ Δ hδ hΔ aux_sym_3723 aux_sym_5668 h_step_19256 h_step_36865
    have h_step_9090 : auxDef_4549 (map (IsLocalRing.residue aux_sym_9773) (map ι aux_sym_5668)) := by
      rw [map_map, ← IsLocalRing.ResidueField.map_comp_residue, ← map_map]
      exact of_ring_hom_lem_213 _ _ h_step_48930
    have h1 := hR _ (key.2 h_step_9090)
    rwa [aux_sym_4336] at h1

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3794
