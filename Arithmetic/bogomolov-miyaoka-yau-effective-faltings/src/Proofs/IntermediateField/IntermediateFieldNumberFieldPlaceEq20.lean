import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs676

open Polynomial IntermediateField

theorem eq_of_poly_ring_hom_lem_47 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {h : R[X]} (hh : h.Monic) : (h.map φ).discr = φ h.discr := by
  by_cases h0 : h.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hh h0, Polynomial.map_one,
      show (1 : S[X]) = C 1 from C_1.symm, show (1 : R[X]) = C 1 from C_1.symm, discr_C,
      discr_C, map_one]
  · have hpos : 0 < h.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)
    have aux_sym_8921 : (h.map φ).natDegree = h.natDegree := hh.natDegree_map φ
    have h_step_47541 : 0 < (h.map φ).degree := natDegree_pos_iff_degree_pos.mp (by omega)
    have e1 := resultant_deriv hpos
    have e2 := resultant_deriv h_step_47541
    rw [derivative_map, aux_sym_8921, resultant_map_map, e1, (hh.map φ).leadingCoeff,
      hh.leadingCoeff] at e2
    simp only [map_mul, map_pow, map_neg, map_one, mul_one] at e2
    have hu : IsUnit ((-1 : S) ^ (h.natDegree * (h.natDegree - 1) / 2)) :=
      isUnit_one.neg.pow _
    exact (hu.mul_left_cancel e2).symm

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem alg_hom_iff_of_poly_lem_2 (O : ValuationSubring F) {h p : O[X]} (hh : h.Monic) :
    h ∣ p ↔ h.map (algebraMap O F) ∣ p.map (algebraMap O F) := by
  rw [← modByMonic_eq_zero_iff_dvd hh, ← modByMonic_eq_zero_iff_dvd (hh.map _),
    ← map_modByMonic _ hh, Polynomial.map_eq_zero_iff (IsFractionRing.injective O F)]

theorem alg_hom_iff_of_aeval_lem (h_step_33883 : polyLocalRingDef) (O : ValuationSubring F) (T : Set (ValuationSubring K))
    {y : K} (hy : Transcendental F y) {g : F[X]} (hg : g.Monic)
    (hT : ∀ p : F[X], g ∣ p ↔ ∀ P ∈ T, P.valuation (aeval y p) < 1) :
    idealSubalgebraDef_8 (Algebra.adjoin O {y}) T ↔
      ∃ h : O[X], h.Monic ∧ h.map (algebraMap O F) = g ∧ IsUnit h.discr := by
  have hinj : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  have h_step_33697 : Transcendental O y := fun H => hy (H.extendScalars hinj)
  obtain ⟨e, he⟩ : ∃ e : O[X] ≃ₐ[O] Algebra.adjoin O {y},
      ∀ p : O[X], ((e p : Algebra.adjoin O {y}) : K) = aeval y (p.map (algebraMap O F)) :=
    ⟨algEquivOfTranscendental O y h_step_33697, fun p => by
      rw [aeval_map_algebraMap, algEquivOfTranscendental_apply, aeval_subalgebra_coe]⟩
  have key : ∀ (J : Ideal (Algebra.adjoin O {y})),
      (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) →
        ∀ p : O[X], e p ∈ J ↔ g ∣ p.map (algebraMap O F) := by
    intro J aux_sym_5952 p
    rw [aux_sym_5952, hT, he]
  have quot : ∀ (h : O[X]) (J : Ideal (Algebra.adjoin O {y})), h.Monic →
      h.map (algebraMap O F) = g → (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) →
        J = Ideal.map e (Ideal.span {h}) := by
    intro h J hh h_step_51965 aux_sym_5952
    have hc : Ideal.comap e J = Ideal.span {h} := by
      ext p
      rw [Ideal.mem_comap, key J aux_sym_5952, Ideal.mem_span_singleton, alg_hom_iff_of_poly_lem_2 O hh, h_step_51965]
    rw [← hc, Ideal.map_comap_of_surjective _ e.surjective]
  constructor
  · rintro ⟨J, aux_sym_5952, hfin, h_step_51652⟩
    obtain ⟨q, hq, aux_sym_2439⟩ : ∃ q : O[X], q.Monic ∧ e q ∈ J := by
      have hint := Algebra.IsIntegral.of_finite O (Algebra.adjoin O {y} ⧸ J)
      obtain ⟨q, hq, aux_sym_2439⟩ :=
        hint.isIntegral (((Ideal.Quotient.mkₐ O J).comp (e : O[X] →ₐ[O] _)) Polynomial.X)
      refine ⟨q, hq, ?_⟩
      rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, aeval_X_left_apply] at aux_sym_2439
      exact Ideal.Quotient.eq_zero_iff_mem.mp aux_sym_2439
    have hdvd : g ∣ q.map (algebraMap O F) := (key J aux_sym_5952 q).mp aux_sym_2439
    obtain ⟨h, hh⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F hq hdvd
    rw [hg.leadingCoeff, C_1, mul_one] at hh
    have h_step_47644 : h.Monic := monic_of_injective hinj (hh ▸ hg)
    refine ⟨h, h_step_47644, hh, ?_⟩
    have aux_sym_8398 : AdjoinRoot h ≃ₐ[O] Algebra.adjoin O {y} ⧸ J :=
      Ideal.quotientEquivAlg _ _ e (quot h J h_step_47644 hh aux_sym_5952)
    have : Algebra.FormallyUnramified O (AdjoinRoot h) :=
      Algebra.FormallyUnramified.of_equiv aux_sym_8398.symm
    exact (h_step_33883 O h h_step_47644).mp this
  · rintro ⟨h, h_step_47644, h_step_51965, hdisc⟩
    have aux_sym_5952 : ∀ f, f ∈ Ideal.comap (e.symm : Algebra.adjoin O {y} →ₐ[O] O[X]) (Ideal.span {h}) ↔
        ∀ P ∈ T, P.valuation f.1 < 1 := by
      intro f
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, alg_hom_iff_of_poly_lem_2 O h_step_47644, h_step_51965, hT, ← he]
      simp
    have aux_sym_8398 : AdjoinRoot h ≃ₐ[O] Algebra.adjoin O {y} ⧸ Ideal.comap
        (e.symm : Algebra.adjoin O {y} →ₐ[O] O[X]) (Ideal.span {h}) :=
      Ideal.quotientEquivAlg _ _ e (quot h _ h_step_47644 h_step_51965 aux_sym_5952)
    have : Algebra.FormallyUnramified O (AdjoinRoot h) := (h_step_33883 O h h_step_47644).mpr hdisc
    have : Module.Finite O (AdjoinRoot h) := h_step_47644.finite_adjoinRoot
    exact ⟨_, aux_sym_5952, Module.Finite.equiv aux_sym_8398.toLinearEquiv, Algebra.FormallyUnramified.of_equiv aux_sym_8398⟩

theorem shift {T : Set (ValuationSubring K)} {u y : K} {a b c : F} (ha : a ≠ 0) (hc : c ≠ 0)
    (huy : u = algebraMap F K a * y + algebraMap F K b) {f : F[X]}
    (hT : ∀ p : F[X], f ∣ p ↔ ∀ P ∈ T, P.valuation (aeval u p) < 1) :
    ∀ p : F[X], C c * f.comp (C a * Polynomial.X + C b) ∣ p ↔
      ∀ P ∈ T, P.valuation (aeval y p) < 1 := by
  have h1 : (C a * Polynomial.X + C b).comp (C a⁻¹ * (Polynomial.X - C b)) = Polynomial.X := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_add_cancel]
  have h2 : (C a⁻¹ * (Polynomial.X - C b)).comp (C a * Polynomial.X + C b) = Polynomial.X := by
    simp only [mul_comp, sub_comp, C_comp, X_comp]
    rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
  obtain ⟨σ, hσ⟩ : ∃ σ : F[X] ≃ₐ[F] F[X], ∀ q, σ q = q.comp (C a * Polynomial.X + C b) :=
    ⟨algEquivOfCompEqX _ _ h1 h2, fun q => by rw [algEquivOfCompEqX_apply, comp_eq_aeval]⟩
  have hy : aeval u (C a⁻¹ * (Polynomial.X - C b)) = y := by
    simp only [map_mul, map_sub, aeval_C, aeval_X, huy]
    rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  intro p
  have hp : p = σ (p.comp (C a⁻¹ * (Polynomial.X - C b))) := by
    rw [hσ, comp_assoc, h2, comp_X]
  rw [(isUnit_C.mpr (Ne.isUnit hc)).mul_left_dvd, ← hσ]
  conv_lhs => rw [hp]
  rw [map_dvd_iff, hT, aeval_comp, hy]

end AuxNs676

namespace AuxNs676

open Polynomial IntermediateField
open scoped LaurentSeries

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem alg_hom_coeff_eq_lem_8 (r : F) (x : F⸨X⸩) (n : ℤ) :
    (algebraMap F F⸨X⸩ r * x).coeff n = r * x.coeff n := by
  rw [AuxNs3968.laurent_alg_hom_eq_lem_28, HahnSeries.coeff_single_zero_mul]

theorem aux_sym_172 [NumberField F] (hB : AuxStruct230) (h_step_22934 : laurentAlgHomDef_10) {j : K →ₐ[F] F⸨X⸩}
    (hg : auxDef_11259 F K 0) (ht : ∃ t, (j t).order = 1) {u y : K} (hu : F⟮u⟯ = ⊤)
    (h_step_47659 : (j u).order < 0) (hy : F⟮y⟯ = ⊤) (h_step_22707 : (j y).order < 0) :
    ∃ a b : F, a ≠ 0 ∧ u = algebraMap F K a * y + algebraMap F K b := by
  obtain ⟨aux_sym_1189, hu1⟩ := ((h_step_22934 F K).2 j hg ht).2 u hu h_step_47659
  obtain ⟨h_step_29871, hy1⟩ := ((h_step_22934 F K).2 j hg ht).2 y hy h_step_22707
  have hu0 : j u ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at h_step_47659; exact lt_irrefl _ h_step_47659
  have hy0 : j y ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at h_step_22707; exact lt_irrefl _ h_step_22707
  have hβ : (j u).coeff (-1) ≠ 0 := by simpa [hu1] using HahnSeries.coeff_order_eq_zero.not.mpr hu0
  have hα : (j y).coeff (-1) ≠ 0 := by simpa [hy1] using HahnSeries.coeff_order_eq_zero.not.mpr hy0
  obtain ⟨a, h_step_6211⟩ : ∃ a, a = (j u).coeff (-1) / (j y).coeff (-1) := ⟨_, rfl⟩
  have ha : a ≠ 0 := by rw [h_step_6211]; exact div_ne_zero hβ hα
  obtain ⟨z, hz⟩ : ∃ z, z = u - algebraMap F K a * y := ⟨_, rfl⟩
  have h_step_14654 : j z = j u - algebraMap F F⸨X⸩ a * j y := by
    rw [hz, map_sub, map_mul, AlgHom.commutes]
  have h_step_49849 : 0 ≤ (j z).order := by
    by_cases h_step_18726 : j z = 0
    · rw [h_step_18726, HahnSeries.order_zero]
    by_contra hneg
    push Not at hneg
    obtain ⟨n, hn⟩ : ∃ n, (j z).order = n := ⟨_, rfl⟩
    have hc := HahnSeries.coeff_order_eq_zero.not.mpr h_step_18726
    rw [hn, h_step_14654, HahnSeries.coeff_sub, alg_hom_coeff_eq_lem_8] at hc
    rw [hn] at hneg
    apply hc
    rcases lt_or_eq_of_le (show n ≤ -1 by omega) with hl | he
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [hu1]; exact hl),
        HahnSeries.coeff_eq_zero_of_lt_order (by rw [hy1]; exact hl), mul_zero, sub_zero]
    · rw [he, h_step_6211, div_mul_cancel₀ _ hα, sub_self]
  have aux_sym_3246 : ∀ W : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ W) → z ∈ W := by
    intro W hW
    by_cases hex : ∃ x ∈ W, (j x).order < 0
    · rw [hz]
      exact sub_mem (aux_sym_1189 W hW hex) (mul_mem (hW a) (h_step_29871 W hW hex))
    · push Not at hex
      exact (hB.aux_sym_2113 F K 0 j hg ht).2 W hW hex z h_step_49849
  have h_step_28077 : auxDef_145 F K := by
    obtain ⟨φ, hφ⟩ := hg.1
    exact ⟨φ, (hg.2 φ hφ).1, (hg.2 φ hφ).2.1⟩
  have halg : IsAlgebraic F z := ((hB.aux_sym_9854 F K h_step_28077).2.1 z).mp aux_sym_3246
  obtain ⟨b, hb⟩ : z ∈ (algebraMap F K).range := by
    by_contra hz'
    exact (hg.2 z hz').1 halg
  refine ⟨a, b, ha, ?_⟩
  rw [hb, hz]
  ring

theorem lt_of_laurent_lem {j : K →ₐ[F] F⸨X⸩} {u : K} (h_step_47659 : (j u).order < 0) (a b : F) (ha : a ≠ 0) :
    (j (algebraMap F K a⁻¹ * (u - algebraMap F K b))).order < 0 := by
  have hu0 : j u ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at h_step_47659; exact lt_irrefl _ h_step_47659
  refine lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero (g := (j u).order) ?_) h_step_47659
  rw [map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, alg_hom_coeff_eq_lem_8,
    HahnSeries.coeff_sub]
  have h0 : (algebraMap F F⸨X⸩ b).coeff (j u).order = 0 := by
    rw [AuxNs3968.laurent_alg_hom_eq_lem_28, HahnSeries.coeff_single_of_ne h_step_47659.ne]
  rw [h0, sub_zero]
  exact mul_ne_zero (inv_ne_zero ha) (HahnSeries.coeff_order_eq_zero.not.mpr hu0)

theorem aux_iff_lem_14 [NumberField F] {w : NumberField.FinitePlace F} {O : ValuationSubring F}
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (x : O) : IsUnit x ↔ w (x : F) = 1 := by
  have hmul : ∀ a b : F, w (a * b) = w a * w b := fun a b => by
    rw [NumberField.FinitePlace.coe_apply, NumberField.FinitePlace.coe_apply,
      NumberField.FinitePlace.coe_apply, map_mul]
  have aux_sym_3753 : w (1 : F) = 1 := by rw [NumberField.FinitePlace.coe_apply, map_one]
  have hnn : ∀ a : F, 0 ≤ w a := fun a => by
    rw [NumberField.FinitePlace.coe_apply]; exact AbsoluteValue.nonneg _ _
  constructor
  · rintro ⟨v, rfl⟩
    have hm : ((v : O) : F) * ((v⁻¹ : Oˣ) : O) = 1 := congrArg Subtype.val v.mul_inv
    have h1 := (hO _).mp (v : O).2
    have h2 := (hO _).mp ((v⁻¹ : Oˣ) : O).2
    have h3 := hmul ((v : O) : F) ((v⁻¹ : Oˣ) : O)
    rw [hm, aux_sym_3753] at h3
    have := hnn ((v : O) : F)
    have := hnn (((v⁻¹ : Oˣ) : O) : F)
    exact le_antisymm h1 (by nlinarith)
  · intro hx
    have aux_sym_8036 : (x : F) ≠ 0 := by
      intro h0
      rw [h0, NumberField.FinitePlace.coe_apply, map_zero] at hx
      exact zero_ne_one hx
    have hmem : (x : F)⁻¹ ∈ O := by
      rw [hO]
      have h3 := hmul (x : F) (x : F)⁻¹
      rw [mul_inv_cancel₀ aux_sym_8036, aux_sym_3753, hx, one_mul] at h3
      rw [← h3]
    exact IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext (by simp [mul_inv_cancel₀ aux_sym_8036]))

end AuxNs676

theorem AuxNs676 : auxDef_11715 := by
  intro hB h_step_22934 h_step_33883 h_step_53199 F K _ _ _ _ g w O j hO hg ht hg0 T u f hu h_step_47659 hf hT
  subst hg0
  have h_step_47020 := h_step_53199 F K 0 w O j hO hg ht rfl
  have aux_sym_6778 : ∀ y : K, (j y).order < 0 → Transcendental F y := by
    intro y hy aux_sym_8854
    have hmem : y ∈ (algebraMap F K).range := by
      by_contra hn
      exact (hg.2 y hn).1 aux_sym_8854
    obtain ⟨c, rfl⟩ := hmem
    rw [AlgHom.commutes, AuxNs3968.laurent_alg_hom_eq_lem_28] at hy
    by_cases hc0 : c = 0
    · subst hc0
      simp at hy
    · rw [HahnSeries.order_single hc0] at hy
      exact lt_irrefl _ hy
  constructor
  · rintro ⟨V, φ, hfoc, het⟩
    obtain ⟨y, hy, h_step_22707, aux_sym_446⟩ := h_step_47020.2 V φ hfoc
    rw [aux_sym_446] at het
    obtain ⟨a, b, ha, huy⟩ := AuxNs676.aux_sym_172 hB h_step_22934 hg ht hu h_step_47659 hy h_step_22707
    have hc : ((a ^ f.natDegree)⁻¹ : F) ≠ 0 := inv_ne_zero (pow_ne_zero _ ha)
    have hgm : (Polynomial.C (a ^ f.natDegree)⁻¹ *
        f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_linear ha]; exact one_ne_zero),
        hf.leadingCoeff, Polynomial.leadingCoeff_linear ha, one_mul,
        inv_mul_cancel₀ (pow_ne_zero _ ha)]
    obtain ⟨h, h_step_47644, h_step_51965, hdisc⟩ := (AuxNs676.alg_hom_iff_of_aeval_lem h_step_33883 O T (aux_sym_6778 y h_step_22707) hgm
      (AuxNs676.shift ha hc huy hT)).mp het
    refine ⟨a, b, (a ^ f.natDegree)⁻¹, _, ha, rfl, hgm, ?_, ?_⟩
    · intro i
      rw [← h_step_51965, Polynomial.coeff_map]
      exact (hO _).mp (h.coeff i).2
    · rw [← h_step_51965, AuxNs676.eq_of_poly_ring_hom_lem_47 _ h_step_47644]
      exact (AuxNs676.aux_iff_lem_14 hO h.discr).mp hdisc
  · rintro ⟨a, b, c, g, ha, rfl, hgm, h_step_36023, hdisc⟩
    have hc : c ≠ 0 := by
      rintro rfl
      simp at hgm
    obtain ⟨y, h_step_54288⟩ : ∃ y, y = algebraMap F K a⁻¹ * (u - algebraMap F K b) := ⟨_, rfl⟩
    have huy : u = algebraMap F K a * y + algebraMap F K b := by
      rw [h_step_54288, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
    have hy : IntermediateField.adjoin F {y} = ⊤ := by
      rw [eq_top_iff, ← hu, IntermediateField.adjoin_simple_le_iff, huy]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ a)
        (IntermediateField.mem_adjoin_simple_self F y)) (IntermediateField.algebraMap_mem _ b)
    have h_step_22707 : (j y).order < 0 := by
      rw [h_step_54288]
      exact AuxNs676.lt_of_laurent_lem h_step_47659 a b ha
    obtain ⟨V, φ, hφ, hfoc, aux_sym_446⟩ := h_step_47020.1 y hy h_step_22707
    refine ⟨V, φ, hfoc, ?_⟩
    rw [hφ, aux_sym_446]
    refine (AuxNs676.alg_hom_iff_of_aeval_lem h_step_33883 O T (aux_sym_6778 y h_step_22707) hgm
      (AuxNs676.shift ha hc huy hT)).mpr ?_
    have hlift : Polynomial.C c * f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b) ∈
        Polynomial.lifts (algebraMap O F) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨_, (hO _).mpr (h_step_36023 n)⟩, rfl⟩
    obtain ⟨h, h_step_51965, -, h_step_47644⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hgm
    refine ⟨h, h_step_47644, h_step_51965, ?_⟩
    rw [← h_step_51965, AuxNs676.eq_of_poly_ring_hom_lem_47 _ h_step_47644] at hdisc
    exact (AuxNs676.aux_iff_lem_14 hO h.discr).mpr hdisc

end aux_sym_5167.AuxNs2369
