module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPrimePart2
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart14
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticDvdPart4

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private theorem abelian_heights_eq_lem_1762 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (abelianHeightsDef_358 j₀ t).map f = abelianHeightsDef_358 j₀ (f t) := by
  unfold abelianHeightsDef_358
  split_ifs <;> ext <;> simp [WeierstrassCurve.map, map_ofNat]

private theorem abelian_heights_eq_lem_168 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) (n : ℤ) :
    ((abelianHeightsDef_358 j₀ t).preΨ n).map f = (abelianHeightsDef_358 j₀ (f t)).preΨ n := by
  rw [← WeierstrassCurve.map_preΨ, abelian_heights_eq_lem_1762]

private def abelianHeightsDef_760 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) : R :=
  if j₀ = 1728 then 1 - t ^ 2 else t ^ 3 - 1

private def abelianHeightsDef_564 (j₀ : ℤ) : ℕ := if j₀ = 1728 then 2 else 3

private theorem abelian_heights_eq_lem_2934 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) : f (abelianHeightsDef_760 j₀ t) = abelianHeightsDef_760 j₀ (f t) := by
  unfold abelianHeightsDef_760
  split_ifs <;> simp

private theorem abelian_heights_eq_lem_2216 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (abelianHeightsDef_358 j₀ t).Δ = 1259712 * abelianHeightsDef_760 j₀ t := by
  unfold abelianHeightsDef_358 abelianHeightsDef_760
  split_ifs <;> simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

private theorem abelian_heights_eq_lem_1084 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (abelianHeightsDef_358 j₀ t).c₄ = if j₀ = 1728 then 1296 else 1296 * t := by
  unfold abelianHeightsDef_358
  split_ifs <;> simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring

private theorem coeff_eq_lem_942 {K : Type} [Field K] (j₀ : ℤ) (t : K)
    (hj : j₀ = 0 ∨ j₀ = 1728) (hd : abelianHeightsDef_760 j₀ t ≠ 0) (hΔ : (abelianHeightsDef_358 j₀ t).Δ ≠ 0) :
    jInv (abelianHeightsDef_358 j₀ t) - j₀ = 1728 * t ^ abelianHeightsDef_564 j₀ / abelianHeightsDef_760 j₀ t := by
  rw [jInv, div_sub' hΔ, div_eq_div_iff hΔ hd, abelian_heights_eq_lem_2216, abelian_heights_eq_lem_1084]
  rcases hj with rfl | rfl <;> simp [abelianHeightsDef_564, abelianHeightsDef_760] <;> ring

private def abelianHeightsDef_114 {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    (x : ℕ → R) : R :=
  (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, twoCubic W (x k)) ^ 2

private theorem abelian_heights_eq_lem_1492 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (p : ℕ) (x : ℕ → R) :
    f (abelianHeightsDef_114 W p x) = abelianHeightsDef_114 (W.map f) p (fun k => f (x k)) := by
  simp [abelianHeightsDef_114, twoCubic, map_sum, map_prod, map_ofNat]

private theorem abelian_heights_eq_lem_108 {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    {x y : ℕ → R} (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    abelianHeightsDef_114 W p x = abelianHeightsDef_114 W p y := by
  unfold abelianHeightsDef_114
  rw [Finset.sum_congr rfl fun k hk => by rw [h k hk],
    Finset.prod_congr rfl fun k hk => by rw [h k hk]]

private theorem abelian_heights_eq_of_prod_lem {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (hp : 1 ≤ p) (T : W.toAffine.Point) :
    abelianHeightsDef_226 W p T = abelianHeightsDef_114 W p (fun k => (k • T).xRep 0) / W.Δ ^ p := by
  unfold abelianHeightsDef_226 abelianHeightsDef_502 abelianHeightsDef_114
  rw [mul_div_assoc', div_div, ← pow_succ, Nat.sub_add_cancel hp]

private theorem abelian_heights_prop_lem_412 {R : Type} [CommRing R] (j₀ : ℤ) (core_arithmetic_eq_lem_23628 : IsUnit (6 : R)) :
    IsUnit (abelianHeightsDef_760 j₀ (X : R⟦X⟧)) ∧ IsUnit (abelianHeightsDef_358 j₀ (X : R⟦X⟧)).Δ := by
  have h2 : IsUnit (2 : R) :=
    isUnit_of_mul_isUnit_left (by norm_num; exact core_arithmetic_eq_lem_23628 : IsUnit ((2 : R) * 3))
  have h3 : IsUnit (3 : R) :=
    isUnit_of_mul_isUnit_right (by norm_num; exact core_arithmetic_eq_lem_23628 : IsUnit ((2 : R) * 3))
  have hc : IsUnit (1259712 : R) := by
    rw [show (1259712 : R) = 2 ^ 6 * 3 ^ 9 by norm_num]; exact (h2.pow 6).mul (h3.pow 9)
  have h_sum_le_hyp_20 : IsUnit (abelianHeightsDef_760 j₀ (X : R⟦X⟧)) := by
    rw [isUnit_iff_constantCoeff, abelian_heights_eq_lem_2934, constantCoeff_X]
    unfold abelianHeightsDef_760
    split_ifs <;> simp
  exact ⟨h_sum_le_hyp_20, by rw [abelian_heights_eq_lem_2216]; exact (hc.map (PowerSeries.C (R := R))).mul h_sum_le_hyp_20⟩

private theorem ideal_val_mem_lem {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (a : v.valuationSubring) (h : v a < 1) :
    a ∈ IsLocalRing.maximalIdeal v.valuationSubring := by
  rintro ⟨u, rfl⟩
  have h1 : v ((u : v.valuationSubring) : L) *
      v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) = 1 := by
    have e : ((u : v.valuationSubring) : L) *
        (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) = 1 :=
      congrArg (fun x : v.valuationSubring => (x : L)) u.mul_inv
    rw [← map_mul, e, map_one]
  have h2 : v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) ≤ 1 :=
    (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring)).2
  exact absurd h1 (lt_of_le_of_lt (mul_le_of_le_one_right' h2) h).ne

private theorem abelian_heights_prop_of_val_lem {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (a : v.valuationSubring)
    (h : v a = 1) : IsUnit a := by
  have ha : (a : L) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
  have hinv : (a : L)⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, h, inv_one]
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  simp [ha]

private noncomputable def polyDef {L : Type} [Field L] (A : ValuationSubring L) :
    A⟦X⟧ →+* LaurentSeries L :=
  (HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map (algebraMap A L))

private theorem poly_inj_eq_lem {L : Type} [Field L] (A : ValuationSubring L) :
    Function.Injective (polyDef A) := by
  intro a b h
  unfold polyDef at h
  rw [RingHom.comp_apply, RingHom.comp_apply] at h
  exact PowerSeries.map_injective _ (fun x y hxy => Subtype.ext hxy)
    (HahnSeries.ofPowerSeries_injective h)

private theorem artin_galois_eq_lem_74 {L : Type} [Field L] (A : ValuationSubring L) :
    polyDef A X = HahnSeries.single 1 1 := by
  simp [polyDef, HahnSeries.ofPowerSeries_X]

private theorem abelian_heights_ne_zero_lem_240 {G : Type} [AddCommGroup G] {P : G} {p k : ℕ} (hP : addOrderOf P = p)
    (hk : 0 < k) (hkp : k < p) : k • P ≠ 0 ∧ p • (k • P) = 0 := by
  refine ⟨nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP ▸ hkp), ?_⟩
  rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP, addOrderOf_nsmul_eq_zero, nsmul_zero]

private theorem abelian_heights_prop_of_ideal_prime_lem {L : Type} [Field L] [CharZero L]
    (A : ValuationSubring L) (hDiv : AbelianHeightsStruct80)
    (j₀ : ℤ) (p : ℕ) (hp : p.Prime) (prop_fld_1748 : 5 ≤ p) (t₀ : A)
    (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (h_step_hyp_52592 : (abelianHeightsDef_358 j₀ (t₀ : L)).Δ ≠ 0)
    (h_ne_zero_hyp_1772 : (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0)
    (MatrixLinearNs948 : (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (h_supp_finite_hyp_2 : addOrderOf MatrixLinearNs948 = p) (T : (abelianHeightsDef_358 j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (k : ℕ) (hk : 0 < k) (hkp : k < p) (ξ : A⟦X⟧)
    (hξ : (k • MatrixLinearNs948).xRep 0 = polyDef A ξ) (y : A)
    (hy : (k • T).xRep 0 = y)
    (hya : y - constantCoeff ξ ∈ IsLocalRing.maximalIdeal A)
    (diff_deriv_eq_lem_12 : IsUnit (((abelianHeightsDef_358 j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff ξ))) (n : ℕ) :
    t₀ ^ n ∣ y - (trunc n ξ).eval t₀ := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨h_step_hyp_61586, h_step_hyp_36802⟩ := abelian_heights_ne_zero_lem_240 h_supp_finite_hyp_2 hk hkp
  obtain ⟨h_mem_hyp_2636, hpT⟩ := abelian_heights_ne_zero_lem_240 hT hk hkp
  set f := (abelianHeightsDef_358 j₀ (Polynomial.X : Polynomial A)).preΨ p with hf
  refine polynomial_rings_dvd_of_poly_ideal_lem f (constantCoeff ξ) ?_ rfl ?_ ht₀ hya ?_ n
  · rw [hf, abelian_heights_eq_lem_168, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    exact diff_deriv_eq_lem_12
  · apply poly_inj_eq_lem
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, abelian_heights_eq_lem_168]
    have hX : ((polyDef A).comp Polynomial.coeToPowerSeries.ringHom)
        Polynomial.X = HahnSeries.single 1 1 := by
      rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        artin_galois_eq_lem_74]
    rw [hX, ← hξ]
    have hpf : ((p : ℕ) : LaurentSeries L) ≠ 0 := by
      rw [← map_natCast (HahnSeries.C : L →+* LaurentSeries L)]
      exact (map_ne_zero_iff _ HahnSeries.C_injective).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact (hDiv _ _ (k • MatrixLinearNs948) p h_ne_zero_hyp_1772 hodd hpf h_step_hyp_61586).mp h_step_hyp_36802
  · apply (fun a b (h : algebraMap A L a = algebraMap A L b) =>
      Subtype.ext h)
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, abelian_heights_eq_lem_168]
    have hX : ((algebraMap A L).comp (Polynomial.evalRingHom t₀))
        Polynomial.X = (t₀ : L) := by simp
    rw [hX, show algebraMap A L y = (k • T).xRep 0 from hy.symm]
    exact (hDiv _ _ (k • T) p h_step_hyp_52592 hodd (Nat.cast_ne_zero.mpr hp.ne_zero) h_mem_hyp_2636).mp hpT

private theorem abelian_heights_prop_of_prime_lem_46 {L : Type} [Field L] (A : ValuationSubring L)
    (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (core_arithmetic_eq_lem_23628 : IsUnit (6 : A))
    (MatrixLinearNs948 : (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (ξ : ℕ → A⟦X⟧) (hξ : ∀ k, 0 < k → k < p → (k • MatrixLinearNs948).xRep 0 = polyDef A (ξ k))
    (complex_analytic_eq_lem_248 : A⟦X⟧) (hDA : complex_analytic_eq_lem_248 * abelianHeightsDef_760 j₀ (X : A⟦X⟧) = 1728 * X ^ abelianHeightsDef_564 j₀)
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : abelianHeightsDef_226 (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p MatrixLinearNs948 - j₀ -
        Polynomial.aeval (jInv (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (jInv (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∀ i < abelianHeightsDef_564 j₀ * μ, coeff i (abelianHeightsDef_114 (abelianHeightsDef_358 j₀ (X : A⟦X⟧)) p ξ -
      (abelianHeightsDef_358 j₀ (X : A⟦X⟧)).Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C complex_analytic_eq_lem_248)) =
        0 := by
  intro i hi
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨h_sum_le_hyp_20, h_le_hyp_11824⟩ := abelian_heights_prop_lem_412 j₀ core_arithmetic_eq_lem_23628
  obtain ⟨CoreArithmeticNs2938, h_step_hyp_45492⟩ : ∃ W : WeierstrassCurve A⟦X⟧, W = abelianHeightsDef_358 j₀ (X : A⟦X⟧) := ⟨_, rfl⟩
  rw [← h_step_hyp_45492]
  rw [← h_step_hyp_45492] at h_le_hyp_11824
  have h_step_hyp_38992 : CoreArithmeticNs2938.map (polyDef A) = abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L) := by
    rw [h_step_hyp_45492, abelian_heights_eq_lem_1762, artin_galois_eq_lem_74]
  have h_ne_zero_hyp_1772 : (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ = polyDef A CoreArithmeticNs2938.Δ := by
    rw [← WeierstrassCurve.map_Δ, h_step_hyp_38992]
  have h_ne_zero_hyp_1528 : (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [h_ne_zero_hyp_1772]; exact (map_ne_zero_iff _ (poly_inj_eq_lem A)).mpr h_le_hyp_11824.ne_zero
  have hsF : abelianHeightsDef_760 j₀ (HahnSeries.single 1 1 : LaurentSeries L) =
      polyDef A (abelianHeightsDef_760 j₀ (X : A⟦X⟧)) := by
    rw [abelian_heights_eq_lem_2934, artin_galois_eq_lem_74]
  have h_ne_zero_hyp_998 : abelianHeightsDef_760 j₀ (HahnSeries.single 1 1 : LaurentSeries L) ≠ 0 := by
    rw [hsF]; exact (map_ne_zero_iff _ (poly_inj_eq_lem A)).mpr h_sum_le_hyp_20.ne_zero
  have h_ne_zero_hyp_1870 : jInv (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀ =
      polyDef A complex_analytic_eq_lem_248 := by
    rw [coeff_eq_lem_942 j₀ _ hj h_ne_zero_hyp_998 h_ne_zero_hyp_1528, div_eq_iff h_ne_zero_hyp_998, hsF, ← map_mul, hDA, map_mul,
      map_pow, artin_galois_eq_lem_74, map_ofNat]
  have hQ : abelianHeightsDef_226 (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p MatrixLinearNs948 *
      (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p =
        polyDef A (abelianHeightsDef_114 CoreArithmeticNs2938 p ξ) := by
    rw [abelian_heights_eq_of_prod_lem _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_hyp_1528), abelian_heights_eq_lem_1492,
      h_step_hyp_38992]
    exact abelian_heights_eq_lem_108 _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact hξ k (by omega) hk.2
  have hE : Polynomial.aeval (polyDef A complex_analytic_eq_lem_248) (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      polyDef A ((trunc μ ψ).eval₂ PowerSeries.C complex_analytic_eq_lem_248) := by
    rw [trunc_map, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    refine RingHom.ext fun a => ?_
    simp only [polyDef, RingHom.comp_apply, PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
    simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]
  rw [h_ne_zero_hyp_1870, hE] at hg
  obtain ⟨matrix_linear_eq_lem_1834, hdU⟩ := h_sum_le_hyp_20
  have h_step_hyp_53558 : complex_analytic_eq_lem_248 = 1728 * X ^ abelianHeightsDef_564 j₀ * ((matrix_linear_eq_lem_1834⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := by
    rw [← hDA, ← hdU, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨V, hV⟩ : ∃ V : A⟦X⟧, V = (1728 * ((matrix_linear_eq_lem_1834⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧)) ^ μ * CoreArithmeticNs2938.Δ ^ p :=
    ⟨_, rfl⟩
  have h_step_hyp_29136 : complex_analytic_eq_lem_248 ^ μ * CoreArithmeticNs2938.Δ ^ p = X ^ (abelianHeightsDef_564 j₀ * μ) * V := by
    rw [hV, h_step_hyp_53558, pow_mul]; ring
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B : A⟦X⟧, B = abelianHeightsDef_114 CoreArithmeticNs2938 p ξ -
      CoreArithmeticNs2938.Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C complex_analytic_eq_lem_248) := ⟨_, rfl⟩
  rw [← h_step_hyp_21066]
  have hB : polyDef A B = polyDef A (complex_analytic_eq_lem_248 ^ μ * CoreArithmeticNs2938.Δ ^ p) * HahnSeries.ofPowerSeries ℤ L g := by
    rw [h_step_hyp_21066, map_sub, map_mul, map_pow, map_add, map_intCast, ← hQ, ← h_ne_zero_hyp_1772, map_mul, map_pow,
      map_pow, ← h_ne_zero_hyp_1772]
    linear_combination ((abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p) * hg
  have mvpoly_poly_coeff_eq_lem_106 : PowerSeries.map (algebraMap A L) B =
      X ^ (abelianHeightsDef_564 j₀ * μ) * (PowerSeries.map (algebraMap A L) V * g) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [h_step_hyp_29136] at hB
    change HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) B) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) (X ^ (abelianHeightsDef_564 j₀ * μ) * V)) *
        HahnSeries.ofPowerSeries ℤ L g at hB
    rw [hB, ← map_mul]
    congr 1
    rw [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
  have hdvd : (X : L⟦X⟧) ^ (abelianHeightsDef_564 j₀ * μ) ∣ PowerSeries.map (algebraMap A L) B := ⟨_, mvpoly_poly_coeff_eq_lem_106⟩
  have h0 := PowerSeries.X_pow_dvd_iff.mp hdvd i hi
  rw [coeff_map] at h0
  exact hinj (by rw [h0, map_zero])

private theorem abelian_heights_prop_of_coeff_lem {R : Type} [CommRing R] (j₀ : ℤ) (p : ℕ) (t₀ : R)
    (ξ : ℕ → R⟦X⟧) (y : ℕ → R)
    (hy : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀)
    (complex_analytic_eq_lem_248 : R⟦X⟧) (hDA : complex_analytic_eq_lem_248 * abelianHeightsDef_760 j₀ (X : R⟦X⟧) = 1728 * X ^ abelianHeightsDef_564 j₀)
    (D₀ : R) (h_eq_hyp_3386 : D₀ * abelianHeightsDef_760 j₀ t₀ = 1728 * t₀ ^ abelianHeightsDef_564 j₀)
    (hd₀ : IsUnit (abelianHeightsDef_760 j₀ t₀)) (ψ : R⟦X⟧) (μ : ℕ)
    (hB : ∀ i < abelianHeightsDef_564 j₀ * μ, coeff i (abelianHeightsDef_114 (abelianHeightsDef_358 j₀ (X : R⟦X⟧)) p ξ -
      (abelianHeightsDef_358 j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C complex_analytic_eq_lem_248)) = 0) :
    t₀ ^ (abelianHeightsDef_564 j₀ * μ) ∣ abelianHeightsDef_114 (abelianHeightsDef_358 j₀ t₀) p y -
      (abelianHeightsDef_358 j₀ t₀).Δ ^ p * ((j₀ : R) + (trunc μ ψ).eval D₀) := by
  obtain ⟨n, hn⟩ : ∃ n, n = abelianHeightsDef_564 j₀ * μ := ⟨_, rfl⟩
  rw [← hn] at hB ⊢
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B, B = abelianHeightsDef_114 (abelianHeightsDef_358 j₀ (X : R⟦X⟧)) p ξ -
      (abelianHeightsDef_358 j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C complex_analytic_eq_lem_248) :=
    ⟨_, rfl⟩
  rw [← h_step_hyp_21066] at hB
  have hB0 : wittDef_48 t₀ n B = 0 := by
    have matrix_linear_mem_lem_1702 : trunc n B = 0 := by
      ext i
      rw [coeff_trunc, Polynomial.coeff_zero]
      split_ifs with hi
      · exact hB i hi
      · rfl
    rw [ideal_eq_lem_324, matrix_linear_mem_lem_1702, Polynomial.eval_zero, map_zero]
  have h_mem_hyp_2010 : (abelianHeightsDef_358 j₀ (X : R⟦X⟧)).map (wittDef_48 t₀ n) =
      (abelianHeightsDef_358 j₀ t₀).map (Ideal.Quotient.mk (Ideal.span {t₀ ^ n})) := by
    rw [abelian_heights_eq_lem_1762, abelian_heights_eq_lem_1762, poly_ideal_dvd_lem]
  have h_step_hyp_26002 : wittDef_48 t₀ n (abelianHeightsDef_114 (abelianHeightsDef_358 j₀ (X : R⟦X⟧)) p ξ) =
      Ideal.Quotient.mk _ (abelianHeightsDef_114 (abelianHeightsDef_358 j₀ t₀) p y) := by
    rw [abelian_heights_eq_lem_1492, h_mem_hyp_2010, abelian_heights_eq_lem_1492]
    refine abelian_heights_eq_lem_108 _ _ fun k hk => ?_
    obtain ⟨schemes_curves_mem_lem_272, hkp⟩ := Finset.mem_Ico.mp hk
    rw [ideal_eq_lem_324]
    exact ideal_eq_lem_168 (dvd_sub_comm.mp (hy k schemes_curves_mem_lem_272 hkp n))
  have hΔ : wittDef_48 t₀ n (abelianHeightsDef_358 j₀ (X : R⟦X⟧)).Δ =
      Ideal.Quotient.mk _ (abelianHeightsDef_358 j₀ t₀).Δ := by
    rw [← WeierstrassCurve.map_Δ, h_mem_hyp_2010, WeierstrassCurve.map_Δ]
  have hden : wittDef_48 t₀ n (abelianHeightsDef_760 j₀ (X : R⟦X⟧)) =
      Ideal.Quotient.mk _ (abelianHeightsDef_760 j₀ t₀) := by
    rw [abelian_heights_eq_lem_2934, abelian_heights_eq_lem_2934, poly_ideal_dvd_lem]
  have h_step_hyp_14058 : wittDef_48 t₀ n complex_analytic_eq_lem_248 = Ideal.Quotient.mk _ D₀ := by
    have h1 : wittDef_48 t₀ n complex_analytic_eq_lem_248 * wittDef_48 t₀ n (abelianHeightsDef_760 j₀ (X : R⟦X⟧)) =
        Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) D₀ *
          Ideal.Quotient.mk _ (abelianHeightsDef_760 j₀ t₀) := by
      rw [← map_mul, hDA, ← map_mul, h_eq_hyp_3386, map_mul, map_mul, map_pow, map_pow,
        poly_ideal_dvd_lem, map_ofNat, map_ofNat]
    rw [hden] at h1
    exact (hd₀.map _).mul_left_inj.mp h1
  have hC : (wittDef_48 t₀ n).comp (PowerSeries.C (R := R)) =
      Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) := RingHom.ext (ideal_eq_lem_340 t₀ n)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : wittDef_48 t₀ n ((trunc μ ψ).eval₂ PowerSeries.C complex_analytic_eq_lem_248) =
      Ideal.Quotient.mk _ ((trunc μ ψ).eval D₀) := by
    rw [Polynomial.hom_eval₂, h_step_hyp_14058, hC, Polynomial.eval₂_at_apply]
  rw [h_step_hyp_21066, map_sub, map_mul, map_pow, map_add, map_intCast, h_step_hyp_26002, hΔ, matrix_linear_eq_of_mvpoly_poly_lem_12] at hB0
  apply core_arithmetic_dvd_of_ideal_lem_2
  rw [map_mul, map_pow, map_add, map_intCast]
  exact sub_eq_zero.mp hB0

private theorem abelian_heights_prop_of_ideal_prime_lem_2 {L : Type} [Field L] [CharZero L] (A : ValuationSubring L)
    (hDiv : AbelianHeightsStruct80) (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (prop_fld_1748 : 5 ≤ p) (core_arithmetic_eq_lem_23628 : IsUnit (6 : A)) (t₀ : A) (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (MatrixLinearNs948 : (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (h_supp_finite_hyp_2 : addOrderOf MatrixLinearNs948 = p) (T : (abelianHeightsDef_358 j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (ξ : ℕ → A⟦X⟧) (y : ℕ → A)
    (hξ : ∀ k, 0 < k → k < p → (k • MatrixLinearNs948).xRep 0 = polyDef A (ξ k))
    (hy : ∀ k, 0 < k → k < p → (k • T).xRep 0 = y k)
    (hya : ∀ k, 0 < k → k < p → y k - constantCoeff (ξ k) ∈ IsLocalRing.maximalIdeal A)
    (diff_deriv_eq_lem_12 : ∀ k, 0 < k → k < p → IsUnit (((abelianHeightsDef_358 j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff (ξ k))))
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : abelianHeightsDef_226 (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p MatrixLinearNs948 - j₀ -
        Polynomial.aeval (jInv (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (jInv (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∃ c : A, (abelianHeightsDef_358 j₀ (t₀ : L)).Δ ^ p * (abelianHeightsDef_226 (abelianHeightsDef_358 j₀ (t₀ : L)) p T - j₀ -
      (trunc μ (PowerSeries.map (algebraMap A L) ψ)).eval (jInv (abelianHeightsDef_358 j₀ (t₀ : L)) - j₀)) =
      (t₀ : L) ^ (abelianHeightsDef_564 j₀ * μ) * c := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨h_sum_le_hyp_20, h_le_hyp_11824⟩ := abelian_heights_prop_lem_412 j₀ core_arithmetic_eq_lem_23628
  obtain ⟨matrix_linear_eq_lem_1834, hdU⟩ := h_sum_le_hyp_20
  have hd₀ : IsUnit (abelianHeightsDef_760 j₀ t₀) := by
    have hm : ∀ n : ℕ, 0 < n → t₀ ^ n ∈ nonunits A := fun n hn =>
      (IsLocalRing.mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ ht₀ n hn)
    unfold abelianHeightsDef_760
    split_ifs
    · exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 2 two_pos)
    · rw [← neg_sub]
      exact (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 3 three_pos)).neg
  obtain ⟨h_step_hyp_2254, h_step_hyp_33232⟩ := id hd₀
  obtain ⟨complex_analytic_eq_lem_248, hDA⟩ : ∃ D : A⟦X⟧,
      D = (1728 : A⟦X⟧) * X ^ abelianHeightsDef_564 j₀ * ((matrix_linear_eq_lem_1834⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := ⟨_, rfl⟩
  have h_step_hyp_43870 : complex_analytic_eq_lem_248 * abelianHeightsDef_760 j₀ (X : A⟦X⟧) = 1728 * X ^ abelianHeightsDef_564 j₀ := by
    rw [hDA, ← hdU, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨D₀, h_eq_hyp_3386⟩ : ∃ D : A, D = (1728 : A) * t₀ ^ abelianHeightsDef_564 j₀ * ((h_step_hyp_2254⁻¹ : Aˣ) : A) :=
    ⟨_, rfl⟩
  have h_step_hyp_42238 : D₀ * abelianHeightsDef_760 j₀ t₀ = 1728 * t₀ ^ abelianHeightsDef_564 j₀ := by
    rw [h_eq_hyp_3386, ← h_step_hyp_33232, mul_assoc, Units.inv_mul, mul_one]
  have hB := abelian_heights_prop_of_prime_lem_46 A j₀ hj p hp core_arithmetic_eq_lem_23628 MatrixLinearNs948 ξ hξ complex_analytic_eq_lem_248 h_step_hyp_43870 ψ μ g hg
  have h_finrank_le_hyp_120 : abelianHeightsDef_760 j₀ (t₀ : L) = algebraMap A L (abelianHeightsDef_760 j₀ t₀) :=
    (abelian_heights_eq_lem_2934 (algebraMap A L) j₀ t₀).symm
  have h_eq_hyp_350 : abelianHeightsDef_760 j₀ (t₀ : L) ≠ 0 := by
    rw [h_finrank_le_hyp_120]; exact (map_ne_zero_iff _ hinj).mpr hd₀.ne_zero
  have h_step_hyp_52592 : (abelianHeightsDef_358 j₀ (t₀ : L)).Δ ≠ 0 := by
    rw [abelian_heights_eq_lem_2216]; exact mul_ne_zero (by norm_num) h_eq_hyp_350
  have h_ne_zero_hyp_1528 : (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [← artin_galois_eq_lem_74, ← abelian_heights_eq_lem_1762, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (poly_inj_eq_lem A)).mpr h_le_hyp_11824.ne_zero
  have hy' : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀ :=
    fun k hk hkp n => abelian_heights_prop_of_ideal_prime_lem A hDiv j₀ p hp prop_fld_1748 t₀ ht₀ h_step_hyp_52592 h_ne_zero_hyp_1528 MatrixLinearNs948 h_supp_finite_hyp_2 T hT k hk
      hkp (ξ k) (hξ k hk hkp) (y k) (hy k hk hkp) (hya k hk hkp) (diff_deriv_eq_lem_12 k hk hkp) n
  obtain ⟨c, hc'⟩ := abelian_heights_prop_of_coeff_lem j₀ p t₀ ξ y hy' complex_analytic_eq_lem_248 h_step_hyp_43870 D₀ h_step_hyp_42238 hd₀ ψ μ hB
  refine ⟨c, ?_⟩
  have h_eq_hyp_8970 := congrArg (algebraMap A L) hc'
  rw [map_sub, map_mul, map_pow, map_add, map_intCast, abelian_heights_eq_lem_1492, abelian_heights_eq_lem_1762,
    ← WeierstrassCurve.map_Δ, abelian_heights_eq_lem_1762, ← Polynomial.eval_map_apply, map_mul, map_pow]
    at h_eq_hyp_8970
  have h_step_hyp_54974 : abelianHeightsDef_114 (abelianHeightsDef_358 j₀ (algebraMap A L t₀)) p (fun k => algebraMap A L (y k)) =
      abelianHeightsDef_226 (abelianHeightsDef_358 j₀ (t₀ : L)) p T * (abelianHeightsDef_358 j₀ (t₀ : L)).Δ ^ p := by
    rw [abelian_heights_eq_of_prod_lem _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ h_step_hyp_52592)]
    exact abelian_heights_eq_lem_108 _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact (hy k (by omega) hk.2).symm
  have h_step_hyp_46758 : algebraMap A L D₀ = jInv (abelianHeightsDef_358 j₀ (t₀ : L)) - j₀ := by
    rw [coeff_eq_lem_942 j₀ _ hj h_eq_hyp_350 h_step_hyp_52592, eq_div_iff h_eq_hyp_350, h_finrank_le_hyp_120, ← map_mul, h_step_hyp_42238, map_mul,
      map_pow, map_ofNat]
    rfl
  rw [trunc_map, ← h_step_hyp_46758]
  simp only [ValuationSubring.algebraMap_apply] at h_eq_hyp_8970 h_step_hyp_54974 ⊢
  linear_combination h_eq_hyp_8970 - h_step_hyp_54974

private theorem artin_galois_eq_lem_7778 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem val_le_lem_128 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem val_eq_of_prime_spectrum_lem_52 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L 1728 = 1 ∧ w.valuation L 1259712 = 1 := by
  have core_arithmetic_eq_lem_23628 := val_le_lem_128 w 6
  push_cast at core_arithmetic_eq_lem_23628
  have core_arithmetic_eq_lem_18972 := (artin_galois_eq_lem_7778 core_arithmetic_eq_lem_23628 (val_le_lem_128 w p) (by rw [← map_mul, h])).1
  have h2 := val_le_lem_128 w 2
  have h3 := val_le_lem_128 w 3
  push_cast at h2 h3
  obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_7778 h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, core_arithmetic_eq_lem_18972])
  refine ⟨core_arithmetic_eq_lem_18972, ?_, ?_⟩
  · rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, matrix_linear_eq_lem_9940]; simp
  · rw [show (1259712 : L) = 2 ^ 6 * 3 ^ 9 by norm_num, map_mul, map_pow, map_pow, e2, matrix_linear_eq_lem_9940]; simp

private theorem val_eq_of_prime_spectrum_lem_78 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (ht : w.valuation L t₀ < 1) :
    w.valuation L (abelianHeightsDef_760 j₀ t₀) = 1 := by
  unfold abelianHeightsDef_760
  split_ifs
  · exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))
  · rw [← neg_sub, Valuation.map_neg]
    exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))

private theorem val_eq_of_coeff_lem_14 {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (φ : L⟦X⟧)
    (h : ∀ n, v (coeff n φ) ≤ 1) :
    ∃ ψ : v.valuationSubring⟦X⟧, PowerSeries.map (algebraMap v.valuationSubring L) ψ = φ := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n φ, h n⟩, ?_⟩
  ext n
  simp [coeff_map]

theorem abelian_heights_eq_zero_lem_22 : IsAbelianHeightsEqPred658 := by
  intro hDiv h_le_hyp_9538 h_step_hyp_13640 hInt L _ _ w j₀ a b l θ t₀ p T P₀ hp prop_fld_1748 hprime h_step_hyp_16442 ht₀ hT hP₀ h_step_hyp_53306
    h_eq_hyp_3334 diff_deriv_eq_lem_12
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨core_arithmetic_eq_lem_23628, h1728, h_step_hyp_60062⟩ := val_eq_of_prime_spectrum_lem_52 w p h_step_hyp_16442
  obtain ⟨MatrixLinearNs948, x, h_supp_finite_hyp_2, hx⟩ := h_le_hyp_9538 L j₀ p P₀ hj hp prop_fld_1748 hP₀
  have matrix_linear_eq_lem_8968 : ¬ (p : ℤ) ∣ (l : ℤ) := by
    intro hdvd
    have hp1 : (p : ℤ) ∣ 1 := by
      rcases hprime.1 with h | h
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_pow hdvd two_ne_zero))] at this
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_add (dvd_pow hdvd two_ne_zero) hdvd))] at this
    have := Int.eq_one_of_dvd_one (by positivity) hp1
    exact hp.one_lt.ne' (by exact_mod_cast this)
  obtain ⟨m, hm⟩ : ∃ m, m = l % p := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    intro h
    rw [hm] at h
    exact matrix_linear_eq_lem_8968 (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := hm ▸ Nat.mod_lt _ hp.pos
  have h_step_hyp_32332 : l • MatrixLinearNs948 = m • MatrixLinearNs948 := by rw [hm, ← h_supp_finite_hyp_2, mod_addOrderOf_nsmul]
  have h_le_hyp_7330 : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  obtain ⟨hx1, hc1, -⟩ := hx 1 one_pos hp.one_lt
  obtain ⟨hxm, abs_eq_lem_1044, -⟩ := hx m (Nat.pos_of_ne_zero hm0) hmp
  obtain ⟨u, φ, hu, hφ, hg⟩ := h_step_hyp_13640 L p j₀ a b l θ MatrixLinearNs948 (x 1) (x m) hp prop_fld_1748 hprime h_supp_finite_hyp_2
    (by rw [← hx1, one_nsmul]) (by rw [h_step_hyp_32332, hxm]) (by rw [abs_eq_lem_1044, hc1, ← h_le_hyp_7330, h_step_hyp_53306, one_nsmul])
  have h_log_norm_eq_hyp_4 := hInt L w p j₀ u φ hp prop_fld_1748 h_step_hyp_16442 hu hφ
  refine ⟨u, φ, hu, hφ, fun μ => ⟨h_log_norm_eq_hyp_4 μ, ?_⟩⟩
  obtain ⟨g, hg⟩ := hg μ
  have h_step_hyp_19872 : ∀ k, 0 < k → k < p → ∀ n, w.valuation L (coeff n (x k)) ≤ 1 := fun k hk hkp =>
    (hx k hk hkp).2.2 inferInstance w h_step_hyp_16442 (fun i hi hip => (h_eq_hyp_3334 i hi hip).1)
  have hlift : ∀ k, ∃ ξ : (w.valuation L).valuationSubring⟦X⟧, 0 < k → k < p →
      PowerSeries.map (algebraMap (w.valuation L).valuationSubring L) ξ = x k := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨ξ, hξ⟩ := val_eq_of_coeff_lem_14 _ (x k) (h_step_hyp_19872 k h.1 h.2)
      exact ⟨ξ, fun _ _ => hξ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ξ hξ using hlift
  have h_exists_hyp_256 : ∀ k, ∃ y : (w.valuation L).valuationSubring, 0 < k → k < p →
      (y : L) = (k • T).xRep 0 := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨h1, h2⟩ := h_eq_hyp_3334 k h.1 h.2
      have core_arithmetic_eq_lem_15176 : w.valuation L ((k • T).xRep 0) ≤ 1 := by
        rw [show (k • T).xRep 0 = ((k • T).xRep 0 - (k • P₀).xRep 0) + (k • P₀).xRep 0 by ring]
        exact (Valuation.map_add _ _ _).trans (max_le h2.le h1)
      exact ⟨⟨_, core_arithmetic_eq_lem_15176⟩, fun _ _ => rfl⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose y hy using h_exists_hyp_256
  obtain ⟨ψ, hψ⟩ := val_eq_of_coeff_lem_14 _ φ h_log_norm_eq_hyp_4
  rw [← hψ] at hg
  have hcc : ∀ k, 0 < k → k < p →
      ((constantCoeff (ξ k) : (w.valuation L).valuationSubring) : L) = (k • P₀).xRep 0 := by
    intro k hk hkp
    rw [← (hx k hk hkp).2.1, ← hξ k hk hkp, polynomial_rings_eq_lem_2476]
    rfl
  have h_step_hyp_11204 : IsUnit (6 : (w.valuation L).valuationSubring) := by
    refine abelian_heights_prop_of_val_lem _ _ ?_
    rw [← ValuationSubring.algebraMap_apply, map_ofNat, core_arithmetic_eq_lem_23628]
  obtain ⟨c, hc⟩ := abelian_heights_prop_of_ideal_prime_lem_2 (w.valuation L).valuationSubring hDiv j₀ hj p hp prop_fld_1748 h_step_hyp_11204
    ⟨t₀, ht₀.le⟩ (ideal_val_mem_lem _ _ ht₀) MatrixLinearNs948 h_supp_finite_hyp_2 T hT ξ y
    (fun k hk hkp => by
      simp only [polyDef, RingHom.comp_apply, hξ k hk hkp]
      exact (hx k hk hkp).1)
    (fun k hk hkp => (hy k hk hkp).symm)
    (fun k hk hkp => by
      refine ideal_val_mem_lem _ _ ?_
      have e : (((y k - constantCoeff (ξ k) : (w.valuation L).valuationSubring)) : L) =
          (k • T).xRep 0 - (k • P₀).xRep 0 := by
        rw [← hy k hk hkp, ← hcc k hk hkp]
        rfl
      rw [e]
      exact (h_eq_hyp_3334 k hk hkp).2)
    (fun k hk hkp => by
      refine abelian_heights_prop_of_val_lem _ _ ?_
      rw [← ValuationSubring.algebraMap_apply, ← Polynomial.eval_map_apply,
        ← Polynomial.derivative_map, abelian_heights_eq_lem_168, map_zero,
        ValuationSubring.algebraMap_apply, hcc k hk hkp]
      exact diff_deriv_eq_lem_12 k hk hkp)
    ψ μ g hg
  have hd := val_eq_of_prime_spectrum_lem_78 w j₀ t₀ ht₀
  have core_arithmetic_exists_lem_828 : abelianHeightsDef_760 j₀ t₀ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hd; exact zero_ne_one hd
  have h_step_hyp_44362 : w.valuation L (abelianHeightsDef_358 j₀ t₀).Δ = 1 := by
    rw [abelian_heights_eq_lem_2216, map_mul, h_step_hyp_60062, hd, one_mul]
  have h_le_hyp_10234 : (abelianHeightsDef_358 j₀ t₀).Δ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_step_hyp_44362; exact zero_ne_one h_step_hyp_44362
  have h_lt_hyp_794 : w.valuation L (jInv (abelianHeightsDef_358 j₀ t₀) - j₀) = w.valuation L t₀ ^ abelianHeightsDef_564 j₀ := by
    rw [coeff_eq_lem_942 j₀ t₀ hj core_arithmetic_exists_lem_828 h_le_hyp_10234, map_div₀, map_mul, h1728, hd, map_pow]
    simp
  have core_arithmetic_eq_lem_15176 := congrArg (w.valuation L) hc
  rw [map_mul, map_mul, map_pow, map_pow, h_step_hyp_44362, one_pow, one_mul] at core_arithmetic_eq_lem_15176
  rw [← hψ]
  refine (le_of_eq core_arithmetic_eq_lem_15176).trans ?_
  change w.valuation L t₀ ^ (abelianHeightsDef_564 j₀ * μ) * w.valuation L (c : L) ≤ _
  rw [h_lt_hyp_794, ← pow_mul]
  calc w.valuation L t₀ ^ (abelianHeightsDef_564 j₀ * μ) * w.valuation L (c : L)
      ≤ w.valuation L t₀ ^ (abelianHeightsDef_564 j₀ * μ) * 1 := by gcongr; exact c.2
    _ = _ := mul_one _

end Corollaries
