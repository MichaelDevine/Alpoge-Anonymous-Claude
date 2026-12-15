import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs190

open Polynomial IntermediateField

theorem discr_eq_lem_74 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {h : R[X]} (hh : h.Monic) : (h.map φ).discr = φ h.discr := by
  by_cases h0 : h.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hh h0, Polynomial.map_one,
      show (1 : S[X]) = C 1 from C_1.symm, show (1 : R[X]) = C 1 from C_1.symm, discr_C,
      discr_C, map_one]
  · have hpos : 0 < h.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)
    have IsPolyCoeffNatDegLePred6 : (h.map φ).natDegree = h.natDegree := hh.natDegree_map φ
    have h_lt_hyp_1972 : 0 < (h.map φ).degree := natDegree_pos_iff_degree_pos.mp (by omega)
    have e1 := resultant_deriv hpos
    have e2 := resultant_deriv h_lt_hyp_1972
    rw [derivative_map, IsPolyCoeffNatDegLePred6, resultant_map_map, e1, (hh.map φ).leadingCoeff,
      hh.leadingCoeff] at e2
    simp only [map_mul, map_pow, map_neg, map_one, mul_one] at e2
    have hu : IsUnit ((-1 : S) ^ (h.natDegree * (h.natDegree - 1) / 2)) :=
      isUnit_one.neg.pow _
    exact (hu.mul_left_cancel e2).symm

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem artin_galois_iff_lem_768 (O : ValuationSubring F) {h p : O[X]} (hh : h.Monic) :
    h ∣ p ↔ h.map (algebraMap O F) ∣ p.map (algebraMap O F) := by
  rw [← modByMonic_eq_zero_iff_dvd hh, ← modByMonic_eq_zero_iff_dvd (hh.map _),
    ← map_modByMonic _ hh, Polynomial.map_eq_zero_iff (IsFractionRing.injective O F)]

theorem mvpoly_poly_ideal_iff_lem_28 (h_le_hyp_9524 : DiscrStruct) (O : ValuationSubring F) (T : Set (ValuationSubring K))
    {y : K} (hy : Transcendental F y) {g : F[X]} (hg : g.Monic)
    (hT : ∀ p : F[X], g ∣ p ↔ ∀ P ∈ T, P.valuation (aeval y p) < 1) :
    IsIdealValIffPred6 (Algebra.adjoin O {y}) T ↔
      ∃ h : O[X], h.Monic ∧ h.map (algebraMap O F) = g ∧ IsUnit h.discr := by
  have hinj : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  have h_mem_hyp_2612 : Transcendental O y := fun H => hy (H.extendScalars hinj)
  obtain ⟨e, he⟩ : ∃ e : O[X] ≃ₐ[O] Algebra.adjoin O {y},
      ∀ p : O[X], ((e p : Algebra.adjoin O {y}) : K) = aeval y (p.map (algebraMap O F)) :=
    ⟨algEquivOfTranscendental O y h_mem_hyp_2612, fun p => by
      rw [aeval_map_algebraMap, algEquivOfTranscendental_apply, aeval_subalgebra_coe]⟩
  have key : ∀ (J : Ideal (Algebra.adjoin O {y})),
      (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) →
        ∀ p : O[X], e p ∈ J ↔ g ∣ p.map (algebraMap O F) := by
    intro J matrix_eq_zero_lem_168 p
    rw [matrix_eq_zero_lem_168, hT, he]
  have quot : ∀ (h : O[X]) (J : Ideal (Algebra.adjoin O {y})), h.Monic →
      h.map (algebraMap O F) = g → (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) →
        J = Ideal.map e (Ideal.span {h}) := by
    intro h J hh h_eq_hyp_9086 matrix_eq_zero_lem_168
    have hc : Ideal.comap e J = Ideal.span {h} := by
      ext p
      rw [Ideal.mem_comap, key J matrix_eq_zero_lem_168, Ideal.mem_span_singleton, artin_galois_iff_lem_768 O hh, h_eq_hyp_9086]
    rw [← hc, Ideal.map_comap_of_surjective _ e.surjective]
  constructor
  · rintro ⟨J, matrix_eq_zero_lem_168, hfin, h_nat_deg_hyp_74⟩
    obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ : ∃ q : O[X], q.Monic ∧ e q ∈ J := by
      have hint := Algebra.IsIntegral.of_finite O (Algebra.adjoin O {y} ⧸ J)
      obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ :=
        hint.isIntegral (((Ideal.Quotient.mkₐ O J).comp (e : O[X] →ₐ[O] _)) Polynomial.X)
      refine ⟨q, hq, ?_⟩
      rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, aeval_X_left_apply] at polynomial_rings_eq_lem_1442
      exact Ideal.Quotient.eq_zero_iff_mem.mp polynomial_rings_eq_lem_1442
    have hdvd : g ∣ q.map (algebraMap O F) := (key J matrix_eq_zero_lem_168 q).mp polynomial_rings_eq_lem_1442
    obtain ⟨h, hh⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F hq hdvd
    rw [hg.leadingCoeff, C_1, mul_one] at hh
    have h_step_hyp_53824 : h.Monic := monic_of_injective hinj (hh ▸ hg)
    refine ⟨h, h_step_hyp_53824, hh, ?_⟩
    have polynomial_rings_eq_lem_5644 : AdjoinRoot h ≃ₐ[O] Algebra.adjoin O {y} ⧸ J :=
      Ideal.quotientEquivAlg _ _ e (quot h J h_step_hyp_53824 hh matrix_eq_zero_lem_168)
    have : Algebra.FormallyUnramified O (AdjoinRoot h) :=
      Algebra.FormallyUnramified.of_equiv polynomial_rings_eq_lem_5644.symm
    exact (h_le_hyp_9524 O h h_step_hyp_53824).mp this
  · rintro ⟨h, h_step_hyp_53824, h_eq_hyp_9086, hdisc⟩
    have matrix_eq_zero_lem_168 : ∀ f, f ∈ Ideal.comap (e.symm : Algebra.adjoin O {y} →ₐ[O] O[X]) (Ideal.span {h}) ↔
        ∀ P ∈ T, P.valuation f.1 < 1 := by
      intro f
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, artin_galois_iff_lem_768 O h_step_hyp_53824, h_eq_hyp_9086, hT, ← he]
      simp
    have polynomial_rings_eq_lem_5644 : AdjoinRoot h ≃ₐ[O] Algebra.adjoin O {y} ⧸ Ideal.comap
        (e.symm : Algebra.adjoin O {y} →ₐ[O] O[X]) (Ideal.span {h}) :=
      Ideal.quotientEquivAlg _ _ e (quot h _ h_step_hyp_53824 h_eq_hyp_9086 matrix_eq_zero_lem_168)
    have : Algebra.FormallyUnramified O (AdjoinRoot h) := (h_le_hyp_9524 O h h_step_hyp_53824).mpr hdisc
    have : Module.Finite O (AdjoinRoot h) := h_step_hyp_53824.finite_adjoinRoot
    exact ⟨_, matrix_eq_zero_lem_168, Module.Finite.equiv polynomial_rings_eq_lem_5644.toLinearEquiv, Algebra.FormallyUnramified.of_equiv polynomial_rings_eq_lem_5644⟩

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

end ArtinGaloisNs190

namespace ArtinGaloisNs190

open Polynomial IntermediateField
open scoped LaurentSeries

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem coeff_eq_lem_786 (r : F) (x : F⸨X⸩) (n : ℤ) :
    (algebraMap F F⸨X⸩ r * x).coeff n = r * x.coeff n := by
  rw [Genus.matrix_linear_le_lem_1900, HahnSeries.coeff_single_zero_mul]

theorem mvpoly_poly_finrank_eq_zero_lem [NumberField F] (hB : CoreArithmeticStruct334) (h_eq_hyp_4060 : SchemesCurvesStruct136) {j : K →ₐ[F] F⸨X⸩}
    (hg : IsFinrankEventuallyPred F K 0) (ht : ∃ t, (j t).order = 1) {u y : K} (hu : F⟮u⟯ = ⊤)
    (h_step_hyp_53842 : (j u).order < 0) (hy : F⟮y⟯ = ⊤) (h_step_hyp_25694 : (j y).order < 0) :
    ∃ a b : F, a ≠ 0 ∧ u = algebraMap F K a * y + algebraMap F K b := by
  obtain ⟨finrank_le_lem_38, hu1⟩ := ((h_eq_hyp_4060 F K).2 j hg ht).2 u hu h_step_hyp_53842
  obtain ⟨h_le_hyp_8346, hy1⟩ := ((h_eq_hyp_4060 F K).2 j hg ht).2 y hy h_step_hyp_25694
  have hu0 : j u ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at h_step_hyp_53842; exact lt_irrefl _ h_step_hyp_53842
  have hy0 : j y ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at h_step_hyp_25694; exact lt_irrefl _ h_step_hyp_25694
  have hβ : (j u).coeff (-1) ≠ 0 := by simpa [hu1] using HahnSeries.coeff_order_eq_zero.not.mpr hu0
  have hα : (j y).coeff (-1) ≠ 0 := by simpa [hy1] using HahnSeries.coeff_order_eq_zero.not.mpr hy0
  obtain ⟨a, h_step_hyp_7092⟩ : ∃ a, a = (j u).coeff (-1) / (j y).coeff (-1) := ⟨_, rfl⟩
  have ha : a ≠ 0 := by rw [h_step_hyp_7092]; exact div_ne_zero hβ hα
  obtain ⟨z, hz⟩ : ∃ z, z = u - algebraMap F K a * y := ⟨_, rfl⟩
  have h_step_hyp_16642 : j z = j u - algebraMap F F⸨X⸩ a * j y := by
    rw [hz, map_sub, map_mul, AlgHom.commutes]
  have h_coeff_ne_hyp : 0 ≤ (j z).order := by
    by_cases h_step_hyp_21172 : j z = 0
    · rw [h_step_hyp_21172, HahnSeries.order_zero]
    by_contra hneg
    push Not at hneg
    obtain ⟨n, hn⟩ : ∃ n, (j z).order = n := ⟨_, rfl⟩
    have hc := HahnSeries.coeff_order_eq_zero.not.mpr h_step_hyp_21172
    rw [hn, h_step_hyp_16642, HahnSeries.coeff_sub, coeff_eq_lem_786] at hc
    rw [hn] at hneg
    apply hc
    rcases lt_or_eq_of_le (show n ≤ -1 by omega) with hl | he
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [hu1]; exact hl),
        HahnSeries.coeff_eq_zero_of_lt_order (by rw [hy1]; exact hl), mul_zero, sub_zero]
    · rw [he, h_step_hyp_7092, div_mul_cancel₀ _ hα, sub_self]
  have core_arithmetic_eq_lem_7230 : ∀ W : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ W) → z ∈ W := by
    intro W hW
    by_cases hex : ∃ x ∈ W, (j x).order < 0
    · rw [hz]
      exact sub_mem (finrank_le_lem_38 W hW hex) (mul_mem (hW a) (h_le_hyp_8346 W hW hex))
    · push Not at hex
      exact (hB.prime_abs_eq_lem F K 0 j hg ht).2 W hW hex z h_coeff_ne_hyp
  have h_step_hyp_31830 : IsArtinGaloisExistsPred16 F K := by
    obtain ⟨φ, hφ⟩ := hg.1
    exact ⟨φ, (hg.2 φ hφ).1, (hg.2 φ hφ).2.1⟩
  have halg : IsAlgebraic F z := ((hB.val_fld_6026 F K h_step_hyp_31830).2.1 z).mp core_arithmetic_eq_lem_7230
  obtain ⟨b, hb⟩ : z ∈ (algebraMap F K).range := by
    by_contra hz'
    exact (hg.2 z hz').1 halg
  refine ⟨a, b, ha, ?_⟩
  rw [hb, hz]
  ring

theorem artin_galois_lt_lem_2 {j : K →ₐ[F] F⸨X⸩} {u : K} (h_step_hyp_53842 : (j u).order < 0) (a b : F) (ha : a ≠ 0) :
    (j (algebraMap F K a⁻¹ * (u - algebraMap F K b))).order < 0 := by
  have hu0 : j u ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at h_step_hyp_53842; exact lt_irrefl _ h_step_hyp_53842
  refine lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero (g := (j u).order) ?_) h_step_hyp_53842
  rw [map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, coeff_eq_lem_786,
    HahnSeries.coeff_sub]
  have h0 : (algebraMap F F⸨X⸩ b).coeff (j u).order = 0 := by
    rw [Genus.matrix_linear_le_lem_1900, HahnSeries.coeff_single_of_ne h_step_hyp_53842.ne]
  rw [h0, sub_zero]
  exact mul_ne_zero (inv_ne_zero ha) (HahnSeries.coeff_order_eq_zero.not.mpr hu0)

theorem val_iff_lem_2 [NumberField F] {w : NumberField.FinitePlace F} {O : ValuationSubring F}
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (x : O) : IsUnit x ↔ w (x : F) = 1 := by
  have hmul : ∀ a b : F, w (a * b) = w a * w b := fun a b => by
    rw [NumberField.FinitePlace.coe_apply, NumberField.FinitePlace.coe_apply,
      NumberField.FinitePlace.coe_apply, map_mul]
  have matrix_linear_le_lem_796 : w (1 : F) = 1 := by rw [NumberField.FinitePlace.coe_apply, map_one]
  have hnn : ∀ a : F, 0 ≤ w a := fun a => by
    rw [NumberField.FinitePlace.coe_apply]; exact AbsoluteValue.nonneg _ _
  constructor
  · rintro ⟨v, rfl⟩
    have hm : ((v : O) : F) * ((v⁻¹ : Oˣ) : O) = 1 := congrArg Subtype.val v.mul_inv
    have h1 := (hO _).mp (v : O).2
    have h2 := (hO _).mp ((v⁻¹ : Oˣ) : O).2
    have h3 := hmul ((v : O) : F) ((v⁻¹ : Oˣ) : O)
    rw [hm, matrix_linear_le_lem_796] at h3
    have := hnn ((v : O) : F)
    have := hnn (((v⁻¹ : Oˣ) : O) : F)
    exact le_antisymm h1 (by nlinarith)
  · intro hx
    have coeff_ne_zero_of_val_lem : (x : F) ≠ 0 := by
      intro h0
      rw [h0, NumberField.FinitePlace.coe_apply, map_zero] at hx
      exact zero_ne_one hx
    have hmem : (x : F)⁻¹ ∈ O := by
      rw [hO]
      have h3 := hmul (x : F) (x : F)⁻¹
      rw [mul_inv_cancel₀ coeff_ne_zero_of_val_lem, matrix_linear_le_lem_796, hx, one_mul] at h3
      rw [← h3]
    exact IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext (by simp [mul_inv_cancel₀ coeff_ne_zero_of_val_lem]))

end ArtinGaloisNs190

theorem ArtinGaloisNs190 : IsCoreArithmeticEqPred2490 := by
  intro hB h_eq_hyp_4060 h_le_hyp_9524 h_eq_hyp_9294 F K _ _ _ _ g w O j hO hg ht hg0 T u f hu h_step_hyp_53842 hf hT
  subst hg0
  have h_eq_hyp_8196 := h_eq_hyp_9294 F K 0 w O j hO hg ht rfl
  have matrix_linear_mem_lem_1702 : ∀ y : K, (j y).order < 0 → Transcendental F y := by
    intro y hy matrix_linear_ne_zero_lem_686
    have hmem : y ∈ (algebraMap F K).range := by
      by_contra hn
      exact (hg.2 y hn).1 matrix_linear_ne_zero_lem_686
    obtain ⟨c, rfl⟩ := hmem
    rw [AlgHom.commutes, Genus.matrix_linear_le_lem_1900] at hy
    by_cases hc0 : c = 0
    · subst hc0
      simp at hy
    · rw [HahnSeries.order_single hc0] at hy
      exact lt_irrefl _ hy
  constructor
  · rintro ⟨V, φ, hfoc, het⟩
    obtain ⟨y, hy, h_step_hyp_25694, polynomial_rings_eq_lem_148⟩ := h_eq_hyp_8196.2 V φ hfoc
    rw [polynomial_rings_eq_lem_148] at het
    obtain ⟨a, b, ha, huy⟩ := ArtinGaloisNs190.mvpoly_poly_finrank_eq_zero_lem hB h_eq_hyp_4060 hg ht hu h_step_hyp_53842 hy h_step_hyp_25694
    have hc : ((a ^ f.natDegree)⁻¹ : F) ≠ 0 := inv_ne_zero (pow_ne_zero _ ha)
    have hgm : (Polynomial.C (a ^ f.natDegree)⁻¹ *
        f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_linear ha]; exact one_ne_zero),
        hf.leadingCoeff, Polynomial.leadingCoeff_linear ha, one_mul,
        inv_mul_cancel₀ (pow_ne_zero _ ha)]
    obtain ⟨h, h_step_hyp_53824, h_eq_hyp_9086, hdisc⟩ := (ArtinGaloisNs190.mvpoly_poly_ideal_iff_lem_28 h_le_hyp_9524 O T (matrix_linear_mem_lem_1702 y h_step_hyp_25694) hgm
      (ArtinGaloisNs190.shift ha hc huy hT)).mp het
    refine ⟨a, b, (a ^ f.natDegree)⁻¹, _, ha, rfl, hgm, ?_, ?_⟩
    · intro i
      rw [← h_eq_hyp_9086, Polynomial.coeff_map]
      exact (hO _).mp (h.coeff i).2
    · rw [← h_eq_hyp_9086, ArtinGaloisNs190.discr_eq_lem_74 _ h_step_hyp_53824]
      exact (ArtinGaloisNs190.val_iff_lem_2 hO h.discr).mp hdisc
  · rintro ⟨a, b, c, g, ha, rfl, hgm, h_step_hyp_40776, hdisc⟩
    have hc : c ≠ 0 := by
      rintro rfl
      simp at hgm
    obtain ⟨y, h_step_hyp_61354⟩ : ∃ y, y = algebraMap F K a⁻¹ * (u - algebraMap F K b) := ⟨_, rfl⟩
    have huy : u = algebraMap F K a * y + algebraMap F K b := by
      rw [h_step_hyp_61354, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
    have hy : IntermediateField.adjoin F {y} = ⊤ := by
      rw [eq_top_iff, ← hu, IntermediateField.adjoin_simple_le_iff, huy]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ a)
        (IntermediateField.mem_adjoin_simple_self F y)) (IntermediateField.algebraMap_mem _ b)
    have h_step_hyp_25694 : (j y).order < 0 := by
      rw [h_step_hyp_61354]
      exact ArtinGaloisNs190.artin_galois_lt_lem_2 h_step_hyp_53842 a b ha
    obtain ⟨V, φ, hφ, hfoc, polynomial_rings_eq_lem_148⟩ := h_eq_hyp_8196.1 y hy h_step_hyp_25694
    refine ⟨V, φ, hfoc, ?_⟩
    rw [hφ, polynomial_rings_eq_lem_148]
    refine (ArtinGaloisNs190.mvpoly_poly_ideal_iff_lem_28 h_le_hyp_9524 O T (matrix_linear_mem_lem_1702 y h_step_hyp_25694) hgm
      (ArtinGaloisNs190.shift ha hc huy hT)).mpr ?_
    have hlift : Polynomial.C c * f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b) ∈
        Polynomial.lifts (algebraMap O F) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨_, (hO _).mpr (h_step_hyp_40776 n)⟩, rfl⟩
    obtain ⟨h, h_eq_hyp_9086, -, h_step_hyp_53824⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hgm
    refine ⟨h, h_step_hyp_53824, h_eq_hyp_9086, ?_⟩
    rw [← h_eq_hyp_9086, ArtinGaloisNs190.discr_eq_lem_74 _ h_step_hyp_53824] at hdisc
    exact (ArtinGaloisNs190.val_iff_lem_2 hO h.discr).mpr hdisc

end Arithmetic2.SmoothCurve
