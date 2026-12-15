import Proofs.WittSubspace.ArtinGaloisNs490FinrankEq

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace ArtinGaloisNs2650

def abelian_heights_le_lem_14 {R : Type} [CommRing R] (t x y : R) : R :=
  (5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
    (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 -
      ((2 * t - 2) * x - 2 * t) * y

def den {R : Type} [CommRing R] (t x : R) : R := (t - 3) ^ 2 * x ^ 4

theorem schemes_curves_eq_lem_2768 {K : Type} [Field K] (t x y : K) : SchemesCurvesNs32 t x y = abelian_heights_le_lem_14 t x y / den t x := rfl

theorem artin_galois_eq_lem_38 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x y : R) :
    φ (abelian_heights_le_lem_14 t x y) = abelian_heights_le_lem_14 (φ t) (φ x) (φ y) := by
  simp only [abelian_heights_le_lem_14, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem artin_galois_eq_lem_52 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x : R) :
    φ (den t x) = den (φ t) (φ x) := by
  simp only [den, map_sub, map_mul, map_pow, map_ofNat]

theorem artin_galois_eq_lem_2092 (κ : Type) [Field κ] (t : ℕ) :
    (mvpolyPolyAbsDef (t : ℤ)).map (Int.castRingHom κ) = mvpolyPolyAbsDef (t : κ) := by
  simp [mvpolyPolyAbsDef]

theorem coeff_eq_zero_lem_4 {k : Type} [Field k] (q : PowerSeries k) (n : ℤ) (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, rfl⟩
  simp at hn
  omega

theorem coeff_eq_of_mvpoly_poly_lem_16 {k : Type} [Field k] (q : PowerSeries k) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff 0 = PowerSeries.constantCoeff q := by
  have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) q 0
  simp only [Nat.cast_zero] at h0
  rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem fin_place_eq_zero_lem {k : Type} [Field k] (q : PowerSeries k)
    (hq : PowerSeries.constantCoeff q ≠ 0) : (HahnSeries.ofPowerSeries ℤ k q).order = 0 := by
  have h0 : (HahnSeries.ofPowerSeries ℤ k q).coeff 0 ≠ 0 := by rw [coeff_eq_of_mvpoly_poly_lem_16]; exact hq
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 := coeff_eq_zero_lem_4 q _ hlt
  rw [HahnSeries.coeff_order_eq_zero] at h1
  exact h0 (by rw [h1]; rfl)

theorem core_arithmetic_eq_lem_24118 {K : Type} [Field K] [Algebra ℚ K] (t : ℕ) (x y : K) (a b : ℚ)
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (h : IsCoeffNeZeroPred4 j x y a b) (hd : den (t : ℚ) a ≠ 0)
    (hn : abelian_heights_le_lem_14 (t : ℚ) a b ≠ 0) :
    (j (SchemesCurvesNs32 (algebraMap ℚ K t) x y)).order = 0 ∧
      (j (SchemesCurvesNs32 (algebraMap ℚ K t) x y)).coeff 0 = abelian_heights_le_lem_14 (t : ℚ) a b / den (t : ℚ) a := by
  obtain ⟨hx, hy0, hyb, hb⟩ := h
  set ι := HahnSeries.ofPowerSeries ℤ ℚ
  set w := (j y).powerSeriesPart with hw
  have hwy : ι w = j y := by
    rw [hw, LaurentSeries.ofPowerSeries_powerSeriesPart, hy0, neg_zero, HahnSeries.single_zero_one,
      one_mul]
  have hw0 : PowerSeries.constantCoeff w = b := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, LaurentSeries.powerSeriesPart_coeff,
      hy0]
    simpa using hyb
  have hxs : j x = ι (PowerSeries.C a + PowerSeries.X) := by
    rw [hx, map_add, HahnSeries.ofPowerSeries_X]
    rfl
  have primeSpectrumIdealPrimeDef : j (algebraMap ℚ K t) = ι (t : PowerSeries ℚ) := by
    simp only [map_natCast]
  have hc0 : PowerSeries.constantCoeff (PowerSeries.C a + PowerSeries.X) = a := by simp
  set P := abelian_heights_le_lem_14 (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X) w
  set Q := den (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X)
  have hP : PowerSeries.constantCoeff P = abelian_heights_le_lem_14 (t : ℚ) a b := by
    rw [artin_galois_eq_lem_38, map_natCast, hc0, hw0]
  have hQ : PowerSeries.constantCoeff Q = den (t : ℚ) a := by
    rw [artin_galois_eq_lem_52, map_natCast, hc0]
  have h_ne_zero_hyp_604 : PowerSeries.constantCoeff Q ≠ 0 := hQ ▸ hd
  have h_le_hyp_15252 : j (SchemesCurvesNs32 (algebraMap ℚ K t) x y) = ι (P * Q⁻¹) := by
    rw [schemes_curves_eq_lem_2768, map_div₀, artin_galois_eq_lem_38 j, artin_galois_eq_lem_52 j, primeSpectrumIdealPrimeDef, hxs, ← hwy, ← artin_galois_eq_lem_38 ι, ← artin_galois_eq_lem_52 ι,
      map_mul, div_eq_mul_inv]
    congr 1
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel _ h_ne_zero_hyp_604, map_one]
  have hPQ : PowerSeries.constantCoeff (P * Q⁻¹) = abelian_heights_le_lem_14 (t : ℚ) a b / den (t : ℚ) a := by
    rw [map_mul, PowerSeries.constantCoeff_inv, hP, hQ, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · rw [h_le_hyp_15252]
    apply fin_place_eq_zero_lem
    rw [hPQ]
    exact div_ne_zero hn hd
  · rw [h_le_hyp_15252, coeff_eq_of_mvpoly_poly_lem_16, hPQ]

theorem convex_measure_mem_lem_6 {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (hρ : Function.Surjective ρ) (z : V) (hz : ρ z ≠ 0) : (z : K)⁻¹ ∈ V := by
  have det_exists_lem_30 : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  have hu : IsUnit z := by
    by_contra hu
    apply hz
    rw [← RingHom.mem_ker, det_exists_lem_30, IsLocalRing.mem_maximalIdeal]
    exact hu
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hu.exists_right_inv
  have hv' : (z : K) * (v : K) = 1 := by
    have := congrArg Subtype.val core_arithmetic_eq_lem_15176
    simpa using this
  rw [← eq_inv_of_mul_eq_one_right hv']
  exact v.2

theorem finrank_eq_lem_328 {K K' : Type} [Field K] [Field K'] [Algebra ℚ K] [Algebra K K']
    [Algebra ℚ K'] [IsScalarTower ℚ K K'] (x : K) (d n : ℕ) (hx : finrank ℚ⟮x⟯ K = d)
    (hd : 0 < d) (hK : finrank K K' = n) (hn : 0 < n) :
    finrank ℚ⟮algebraMap K K' x⟯ K' = d * n := by
  set E := ℚ⟮x⟯
  haveI : FiniteDimensional E K := Module.finite_of_finrank_pos (by omega)
  haveI : FiniteDimensional K K' := Module.finite_of_finrank_pos (by omega)
  have h1 : finrank E K' = d * n := by rw [← Module.finrank_mul_finrank E K K', hx, hK]
  set ι := IsScalarTower.toAlgHom ℚ K K'
  have mvpoly_poly_coeff_eq_lem_106 : E.map ι = ℚ⟮algebraMap K K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let f : E →+* ↥(E.map ι) := (ι.toRingHom.comp (algebraMap E K)).codRestrict
    (E.map ι).toSubring (fun z => ⟨z, z.2, rfl⟩)
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun ⟨z, hz⟩ => ?_⟩
    · apply Subtype.ext
      have := congrArg Subtype.val h
      exact ι.toRingHom.injective this
    · obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨⟨y, hy⟩, rfl⟩
  have h2 : finrank (E.map ι) K' = d * n := by
    rw [← h1]
    symm
    refine Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective f hf) (RingEquiv.refl K') ?_
    ext z
    rfl
  rw [mvpoly_poly_coeff_eq_lem_106] at h2
  exact h2

theorem core_arithmetic_le_lem_82 (b : CoreArithmeticStruct334) (h_step_hyp_2038 : WittSubspaceStruct160) (hyp : FinPlaceSeparableNatDegStruct) (red : IsWittSubspaceLtPred58)
    (h_step_hyp_13430 : IsWittSubspaceNeZeroPred12) (n t : ℕ) (hn : 0 < n) {K0 K' : Type} [Field K0] [Field K']
    [Algebra ℚ K0] [Algebra K0 K'] [Algebra ℚ K'] [IsScalarTower ℚ K0 K'] {x y : K0}
    (hH : WittSubspaceNs232 (mvpolyPolyAbsDef (t : ℚ)) x y) {w : K'}
    (hw : IsFinrankEqPred n (SchemesCurvesNs32 (algebraMap ℚ K0 t) x y) w) (v : FinitePlace ℚ)
    (core_arithmetic_eq_lem_15176 : v (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1) :
    IsFinrankSurjAbsIffPred K' (2 * n + 1 - n.gcd 4) v.1 := by
  set N : ℤ := 6 * n * ((t : ℤ) * (t + 1) * (3 * t - 1) * (t - 3)) with hN
  have h_card_hyp_180 : v (N : ℚ) = 1 := by
    rw [hN]
    push_cast
    exact core_arithmetic_eq_lem_15176
  have hfac : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (6 : κ) ≠ 0 ∧ (n : κ) ≠ 0 ∧
      (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := by
    intro κ _ h
    rw [hN] at h
    push_cast at h
    obtain ⟨h', hP⟩ := mul_ne_zero_iff.mp h
    obtain ⟨core_arithmetic_eq_lem_23628, hn'⟩ := mul_ne_zero_iff.mp h'
    exact ⟨core_arithmetic_eq_lem_23628, hn', hP⟩
  have h_step_hyp_58940 : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → ArtinGaloisNs20 2 (mvpolyPolyAbsDef (t : κ)) := by
    intro κ _ h
    obtain ⟨core_arithmetic_eq_lem_23628, -, hP⟩ := hfac κ h
    exact (b.val_fld_2098 κ t core_arithmetic_eq_lem_23628).1 hP
  have h_mem_hyp_2262 : WittSubspaceNs232 ((mvpolyPolyAbsDef (t : ℤ)).map (Int.castRingHom ℚ)) x y := by
    rw [artin_galois_eq_lem_2092]
    exact hH
  obtain ⟨V, κ, L, _, _, _, ρ, hxV, hyV, hfin, h_ne_zero_hyp_710, h_step_hyp_26672, h_step_hyp_8414⟩ :=
    hyp ℚ K0 (mvpolyPolyAbsDef (t : ℤ)) N x y v (fun κ _ h => by
      have hg := h_step_hyp_58940 κ h
      rw [artin_galois_eq_lem_2092]
      exact ⟨hg.1, hg.2.1, by rw [hg.2.2.1]; norm_num⟩) h_card_hyp_180 h_mem_hyp_2262
  rw [artin_galois_eq_lem_2092] at h_step_hyp_8414
  obtain ⟨h_ne_zero_hyp_708, h_le_hyp_4190, h_step_hyp_34086⟩ := hfac κ h_ne_zero_hyp_710
  haveI := hfin
  set xV : V := ⟨x, hxV⟩
  set polynomial_rings_mem_lem_236 : V := ⟨y, hyV⟩
  have h_step_hyp_63056 : ρ xV ≠ 0 := fun h0 => h_step_hyp_26672.2.2.2.1 (RingHom.mem_range.mpr ⟨0, by rw [map_zero, h0]⟩)
  have h_eq_hyp_5982 : (t : L) - 3 ≠ 0 := by
    have e : (t : L) - 3 = algebraMap κ L ((t : κ) - 3) := by
      simp only [map_sub, map_natCast, map_ofNat]
    rw [e]
    exact (_root_.map_ne_zero _).mpr (right_ne_zero_of_mul h_step_hyp_34086)
  set IsMvpolyPolyDerivEqPred2 : V := den (t : V) xV
  have h_step_hyp_29196 : ρ IsMvpolyPolyDerivEqPred2 = den (t : L) (ρ xV) := by
    rw [artin_galois_eq_lem_52]
    simp only [map_natCast]
  have h_ne_zero_hyp_1536 : ρ IsMvpolyPolyDerivEqPred2 ≠ 0 := by
    rw [h_step_hyp_29196]
    exact mul_ne_zero (pow_ne_zero _ h_eq_hyp_5982) (pow_ne_zero _ h_step_hyp_63056)
  have hinv := convex_measure_mem_lem_6 ρ h_step_hyp_26672.2.1 IsMvpolyPolyDerivEqPred2 h_ne_zero_hyp_1536
  set polynomial_rings_eq_lem_1896 : V := abelian_heights_le_lem_14 (t : V) xV polynomial_rings_mem_lem_236 * ⟨(IsMvpolyPolyDerivEqPred2 : K0)⁻¹, hinv⟩
  have h_eq_hyp_6056 : ((abelian_heights_le_lem_14 (t : V) xV polynomial_rings_mem_lem_236 : V) : K0) = abelian_heights_le_lem_14 (t : K0) x y := by
    have e := artin_galois_eq_lem_38 V.subtype (t : V) xV polynomial_rings_mem_lem_236
    simp only [map_natCast] at e
    exact e
  have h_eq_hyp_6216 : (IsMvpolyPolyDerivEqPred2 : K0) = den (t : K0) x := by
    have e := artin_galois_eq_lem_52 V.subtype (t : V) xV
    simp only [map_natCast] at e
    exact e
  have core_arithmetic_exists_lem_828 : (IsMvpolyPolyDerivEqPred2 : K0) ≠ 0 := fun h0 => h_ne_zero_hyp_1536 (by rw [show IsMvpolyPolyDerivEqPred2 = 0 from Subtype.ext h0, map_zero])
  have h_cont_hyp_40 : (polynomial_rings_eq_lem_1896 : K0) = SchemesCurvesNs32 (algebraMap ℚ K0 t) x y := by
    show ((abelian_heights_le_lem_14 (t : V) xV polynomial_rings_mem_lem_236 : V) : K0) * (IsMvpolyPolyDerivEqPred2 : K0)⁻¹ = _
    rw [h_eq_hyp_6056, schemes_curves_eq_lem_2768, map_natCast, ← h_eq_hyp_6216, div_eq_mul_inv]
  have h_step_hyp_8116 : ρ polynomial_rings_eq_lem_1896 = SchemesCurvesNs32 (algebraMap κ L t) (ρ xV) (ρ polynomial_rings_mem_lem_236) := by
    have hmul : polynomial_rings_eq_lem_1896 * IsMvpolyPolyDerivEqPred2 = abelian_heights_le_lem_14 (t : V) xV polynomial_rings_mem_lem_236 := Subtype.ext (by
      show ((abelian_heights_le_lem_14 (t : V) xV polynomial_rings_mem_lem_236 : V) : K0) * (IsMvpolyPolyDerivEqPred2 : K0)⁻¹ * IsMvpolyPolyDerivEqPred2 = _
      rw [inv_mul_cancel_right₀ core_arithmetic_exists_lem_828])
    have e : ρ polynomial_rings_eq_lem_1896 = ρ (abelian_heights_le_lem_14 (t : V) xV polynomial_rings_mem_lem_236) / ρ IsMvpolyPolyDerivEqPred2 := by
      rw [eq_div_iff h_ne_zero_hyp_1536, ← map_mul, hmul]
    rw [e, artin_galois_eq_lem_38, h_step_hyp_29196, schemes_curves_eq_lem_2768]
    simp only [map_natCast]
  have h_ne_zero_hyp_922 : 6 * ((t : κ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 := mul_ne_zero h_ne_zero_hyp_708 h_step_hyp_34086
  have h_eq_hyp_4740 := h_step_hyp_13430 κ L L n (t : κ) (ρ xV) (ρ polynomial_rings_mem_lem_236) inferInstance h_le_hyp_4190 h_ne_zero_hyp_922 h_step_hyp_8414
  obtain ⟨L', _, _, w', hw'⟩ := h_step_hyp_2038 L n (ρ polynomial_rings_eq_lem_1896) hn (by rw [h_step_hyp_8116]; exact h_eq_hyp_4740.1)
  letI : Algebra κ L' := ((algebraMap L L').comp (algebraMap κ L)).toAlgebra
  haveI : IsScalarTower κ L L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h_eq_hyp_6856 := (h_step_hyp_13430 κ L L' n (t : κ) (ρ xV) (ρ polynomial_rings_mem_lem_236) inferInstance h_le_hyp_4190 h_ne_zero_hyp_922 h_step_hyp_8414).2 w'
    (by rw [← h_step_hyp_8116]; exact hw')
  exact red ℚ K0 K' κ L L' v.1 V ρ xV polynomial_rings_eq_lem_1896 _ n w w' hn h_step_hyp_26672 (by rw [h_cont_hyp_40]; exact hw) hw' h_eq_hyp_6856

end ArtinGaloisNs2650

theorem artin_galois_le_lem_2972 : IsWittSubspaceEqPred304 := by
  intro b h_step_hyp_2038 sumDef_340 hyp red h_step_hyp_13430 n t a hn ht ha
  have ht' : (13 : ℚ) ≤ t := by exact_mod_cast ht
  set matrix_det_ne_zero_of_lin_indep_lem_4 : ℚ := (3 * (t : ℚ) ^ 2 - 10 * t - 1) * (3 * (t : ℚ) ^ 2 + 2 * t + 3) *
    ((t : ℚ) ^ 2 + 10 * t - 3) / (32 * ((t : ℚ) - 1) ^ 3 * ((t : ℚ) + 1) ^ 2) with h_ne_zero_hyp_1932
  have h1 : (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have h2 : (t : ℚ) + 1 ≠ 0 := by intro h; linarith
  have h3 : (t : ℚ) - 3 ≠ 0 := by intro h; linarith
  have h4 : (t : ℚ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have h5 : 3 * (t : ℚ) ^ 2 + 6 * t - 1 ≠ 0 := by intro h; nlinarith
  have core_arithmetic_eq_lem_23628 : 3 * (t : ℚ) ^ 2 - 10 * t - 1 ≠ 0 := by intro h; nlinarith
  have h7 : 3 * (t : ℚ) ^ 2 + 2 * t + 3 ≠ 0 := by intro h; nlinarith
  have h_dvd_hyp_98 : (t : ℚ) ^ 2 + 10 * t - 3 ≠ 0 := by intro h; nlinarith
  have h_eq_hyp_32 : (t : ℚ) ≠ 0 := by intro h; linarith
  have h_step_hyp_48100 : 3 * (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have h_step_hyp_9938 : matrix_det_ne_zero_of_lin_indep_lem_4 ≠ 0 := by
    rw [h_ne_zero_hyp_1932]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero core_arithmetic_eq_lem_23628 h7) h_dvd_hyp_98)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h1)) (pow_ne_zero _ h2))
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact div_ne_zero h5 (mul_ne_zero four_ne_zero h4)
  have hden : ArtinGaloisNs2650.den (t : ℚ) a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ ha0)
  have hcov : ArtinGaloisNs2650.abelian_heights_le_lem_14 (t : ℚ) a matrix_det_ne_zero_of_lin_indep_lem_4 = ArtinGaloisNs2650.den (t : ℚ) a := by
    rw [ha, h_ne_zero_hyp_1932]
    unfold ArtinGaloisNs2650.abelian_heights_le_lem_14 ArtinGaloisNs2650.den
    field_simp
    ring
  have hb2 : matrix_det_ne_zero_of_lin_indep_lem_4 ^ 2 = (mvpolyPolyAbsDef (t : ℚ)).eval a := by
    rw [ha, h_ne_zero_hyp_1932]
    simp only [mvpolyPolyAbsDef, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat, eval_one]
    field_simp
    ring
  have h_ne_zero_hyp_1728 : (t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h_eq_hyp_32 h2) h_step_hyp_48100) h3
  obtain ⟨K0, _, _, x, y, hH⟩ := b.val_fld_3602 ℚ (mvpolyPolyAbsDef (t : ℚ))
  have h_step_hyp_39562 : ArtinGaloisNs20 2 (mvpolyPolyAbsDef (t : ℚ)) := (b.val_fld_2098 ℚ (t : ℚ) (by norm_num)).1 h_ne_zero_hyp_1728
  have IsPolyCoeffNatDegLePred6 : 0 < (mvpolyPolyAbsDef (t : ℚ)).natDegree := by rw [h_step_hyp_39562.2.2.1]; norm_num
  have hnorm : finrank ℚ⟮x⟯ K0 = 2 :=
    (b.normal ℚ K0 (mvpolyPolyAbsDef (t : ℚ)) x y h_step_hyp_39562.1 h_step_hyp_39562.2.1 IsPolyCoeffNatDegLePred6 hH).1
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ :=
    b.val_fld_1300 ℚ K0 (mvpolyPolyAbsDef (t : ℚ)) x y h_step_hyp_39562.1 h_step_hyp_39562.2.1 IsPolyCoeffNatDegLePred6 hH a matrix_det_ne_zero_of_lin_indep_lem_4 h_step_hyp_9938 hb2
  have h_le_hyp_4534 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_step_hyp_19116 : 6 * ((t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 :=
    mul_ne_zero (by norm_num) h_ne_zero_hyp_1728
  have h_le_hyp_3618 := h_step_hyp_13430 ℚ K0 K0 n (t : ℚ) x y inferInstance h_le_hyp_4534 h_step_hyp_19116 hH
  obtain ⟨K', _, _, w, hw⟩ := h_step_hyp_2038 K0 n _ hn h_le_hyp_3618.1
  letI : Algebra ℚ K' := ((algebraMap K0 K').comp (algebraMap ℚ K0)).toAlgebra
  haveI : IsScalarTower ℚ K0 K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcg := h_step_hyp_13430 ℚ K0 K' n (t : ℚ) x y inferInstance h_le_hyp_4534 h_step_hyp_19116 hH
  obtain ⟨h_step_hyp_30152, matrix_linear_eq_lem_10524⟩ := ArtinGaloisNs2650.core_arithmetic_eq_lem_24118 t x y a matrix_det_ne_zero_of_lin_indep_lem_4 ideal_zmod_eventually_lem hj0 hden (hcov ▸ hden)
  obtain ⟨j', hj', -, -⟩ := sumDef_340 ℚ K0 K' n _ w ideal_zmod_eventually_lem 1 h_le_hyp_4534 hw one_ne_zero h_step_hyp_30152
    (by rw [matrix_linear_eq_lem_10524, hcov, div_self hden, one_pow])
  refine ⟨K', inferInstance, inferInstance, algebraMap K0 K' x, algebraMap K0 K' y, j', matrix_det_ne_zero_of_lin_indep_lem_4,
    ?_, ?_, ?_, hcg.2 w hw, ?_⟩
  · have hy := hH.2.1
    rw [← ArtinGaloisNs2650.artin_galois_eq_lem_2092 ℚ t, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap] at hy
    rw [← map_pow, hy, Polynomial.aeval_algebraMap_apply]
  · refine ⟨?_, ?_, ?_, h_step_hyp_9938⟩ <;> rw [hj']
    exacts [hj0.1, hj0.2.1, hj0.2.2.1]
  · exact ArtinGaloisNs2650.finrank_eq_lem_328 x 2 n hnorm two_pos hw.2.2 hn
  · intro v core_arithmetic_eq_lem_15176
    exact ArtinGaloisNs2650.core_arithmetic_le_lem_82 b h_step_hyp_2038 hyp red h_step_hyp_13430 n t hn hH hw v core_arithmetic_eq_lem_15176

end Arithmetic2.MilnorWood.ArtinGaloisNs490
