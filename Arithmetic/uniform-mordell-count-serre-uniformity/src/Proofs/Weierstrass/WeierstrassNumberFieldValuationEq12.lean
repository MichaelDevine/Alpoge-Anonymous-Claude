module
public import Proofs.Weierstrass.WeierstrassNumberFieldPowerSeries
public import Proofs.Polynomial.PolyPowerSeriesIdealEq2
public import Proofs.Polynomial.PolyPowerSeriesIdeal4

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private theorem eq_of_ring_hom_lem_251 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (aux_sym_4300 j₀ t).map f = aux_sym_4300 j₀ (f t) := by
  unfold aux_sym_4300
  split_ifs <;> ext <;> simp [WeierstrassCurve.map, map_ofNat]

private theorem eq_of_ring_hom_lem_26 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) (n : ℤ) :
    ((aux_sym_4300 j₀ t).preΨ n).map f = (aux_sym_4300 j₀ (f t)).preΨ n := by
  rw [← WeierstrassCurve.map_preΨ, eq_of_ring_hom_lem_251]

private def aux_sym_9840 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) : R :=
  if j₀ = 1728 then 1 - t ^ 2 else t ^ 3 - 1

private def aux_sym_7190 (j₀ : ℤ) : ℕ := if j₀ = 1728 then 2 else 3

private theorem eq_of_ring_hom_lem_410 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) : f (aux_sym_9840 j₀ t) = aux_sym_9840 j₀ (f t) := by
  unfold aux_sym_9840
  split_ifs <;> simp

private theorem aux_eq_lem_11407 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (aux_sym_4300 j₀ t).Δ = 1259712 * aux_sym_9840 j₀ t := by
  unfold aux_sym_4300 aux_sym_9840
  split_ifs <;> simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

private theorem aux_eq_lem_5462 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (aux_sym_4300 j₀ t).c₄ = if j₀ = 1728 then 1296 else 1296 * t := by
  unfold aux_sym_4300
  split_ifs <;> simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring

private theorem aux_eq_lem_15433 {K : Type} [Field K] (j₀ : ℤ) (t : K)
    (hj : j₀ = 0 ∨ j₀ = 1728) (hd : aux_sym_9840 j₀ t ≠ 0) (hΔ : (aux_sym_4300 j₀ t).Δ ≠ 0) :
    aux_sym_4971 (aux_sym_4300 j₀ t) - j₀ = 1728 * t ^ aux_sym_7190 j₀ / aux_sym_9840 j₀ t := by
  rw [aux_sym_4971, div_sub' hΔ, div_eq_div_iff hΔ hd, aux_eq_lem_11407, aux_eq_lem_5462]
  rcases hj with rfl | rfl <;> simp [aux_sym_7190, aux_sym_9840] <;> ring

private def weierstrassFinsetSumDef {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    (x : ℕ → R) : R :=
  (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, aux_sym_6085 W (x k)) ^ 2

private theorem eq_of_weierstrass_ring_hom_lem_14 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (p : ℕ) (x : ℕ → R) :
    f (weierstrassFinsetSumDef W p x) = weierstrassFinsetSumDef (W.map f) p (fun k => f (x k)) := by
  simp [weierstrassFinsetSumDef, aux_sym_6085, map_sum, map_prod, map_ofNat]

private theorem eq_of_weierstrass_finset_lem {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    {x y : ℕ → R} (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    weierstrassFinsetSumDef W p x = weierstrassFinsetSumDef W p y := by
  unfold weierstrassFinsetSumDef
  rw [Finset.sum_congr rfl fun k hk => by rw [h k hk],
    Finset.prod_congr rfl fun k hk => by rw [h k hk]]

private theorem eq_of_weierstrass_lem_52 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (hp : 1 ≤ p) (T : W.toAffine.Point) :
    weierstrassFinsetSumDef_2 W p T = weierstrassFinsetSumDef W p (fun k => (k • T).xRep 0) / W.Δ ^ p := by
  unfold weierstrassFinsetSumDef_2 weierstrassFinsetProdDef weierstrassFinsetSumDef
  rw [mul_div_assoc', div_div, ← pow_succ, Nat.sub_add_cancel hp]

private theorem power_series_lem_7 {R : Type} [CommRing R] (j₀ : ℤ) (aux_sym_10106 : IsUnit (6 : R)) :
    IsUnit (aux_sym_9840 j₀ (X : R⟦X⟧)) ∧ IsUnit (aux_sym_4300 j₀ (X : R⟦X⟧)).Δ := by
  have h2 : IsUnit (2 : R) :=
    isUnit_of_mul_isUnit_left (by norm_num; exact aux_sym_10106 : IsUnit ((2 : R) * 3))
  have h3 : IsUnit (3 : R) :=
    isUnit_of_mul_isUnit_right (by norm_num; exact aux_sym_10106 : IsUnit ((2 : R) * 3))
  have hc : IsUnit (1259712 : R) := by
    rw [show (1259712 : R) = 2 ^ 6 * 3 ^ 9 by norm_num]; exact (h2.pow 6).mul (h3.pow 9)
  have h_step_8017 : IsUnit (aux_sym_9840 j₀ (X : R⟦X⟧)) := by
    rw [isUnit_iff_constantCoeff, eq_of_ring_hom_lem_410, constantCoeff_X]
    unfold aux_sym_9840
    split_ifs <;> simp
  exact ⟨h_step_8017, by rw [aux_eq_lem_11407]; exact (hc.map (PowerSeries.C (R := R))).mul h_step_8017⟩

private theorem local_ring_mem_of_valuation_lem {L : Type} [Field L] {Γ : Type}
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

private theorem aux_lem_1965 {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (a : v.valuationSubring)
    (h : v a = 1) : IsUnit a := by
  have ha : (a : L) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
  have hinv : (a : L)⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, h, inv_one]
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  simp [ha]

private noncomputable def laurentAlgHomDef_2 {L : Type} [Field L] (A : ValuationSubring L) :
    A⟦X⟧ →+* LaurentSeries L :=
  (HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map (algebraMap A L))

private theorem aux_injective_lem {L : Type} [Field L] (A : ValuationSubring L) :
    Function.Injective (laurentAlgHomDef_2 A) := by
  intro a b h
  unfold laurentAlgHomDef_2 at h
  rw [RingHom.comp_apply, RingHom.comp_apply] at h
  exact PowerSeries.map_injective _ (fun x y hxy => Subtype.ext hxy)
    (HahnSeries.ofPowerSeries_injective h)

private theorem laurent_eq_lem {L : Type} [Field L] (A : ValuationSubring L) :
    laurentAlgHomDef_2 A X = HahnSeries.single 1 1 := by
  simp [laurentAlgHomDef_2, HahnSeries.ofPowerSeries_X]

private theorem aux_ne_zero_lem_756 {G : Type} [AddCommGroup G] {P : G} {p k : ℕ} (hP : addOrderOf P = p)
    (hk : 0 < k) (hkp : k < p) : k • P ≠ 0 ∧ p • (k • P) = 0 := by
  refine ⟨nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP ▸ hkp), ?_⟩
  rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP, addOrderOf_nsmul_eq_zero, nsmul_zero]

private theorem eval_of_power_series_laurent_lem {L : Type} [Field L] [CharZero L]
    (A : ValuationSubring L) (hDiv : weierstrassEvalDef_2)
    (j₀ : ℤ) (p : ℕ) (hp : p.Prime) (aux_sym_8215 : 5 ≤ p) (t₀ : A)
    (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (h_step_46560 : (aux_sym_4300 j₀ (t₀ : L)).Δ ≠ 0)
    (h_step_47578 : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0)
    (aux_sym_3548 : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (h_step_16102 : addOrderOf aux_sym_3548 = p) (T : (aux_sym_4300 j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (k : ℕ) (hk : 0 < k) (hkp : k < p) (ξ : A⟦X⟧)
    (hξ : (k • aux_sym_3548).xRep 0 = laurentAlgHomDef_2 A ξ) (y : A)
    (hy : (k • T).xRep 0 = y)
    (hya : y - constantCoeff ξ ∈ IsLocalRing.maximalIdeal A)
    (aux_sym_2511 : IsUnit (((aux_sym_4300 j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff ξ))) (n : ℕ) :
    t₀ ^ n ∣ y - (trunc n ξ).eval t₀ := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨h_step_54497, h_step_32483⟩ := aux_ne_zero_lem_756 h_step_16102 hk hkp
  obtain ⟨h_step_33949, hpT⟩ := aux_ne_zero_lem_756 hT hk hkp
  set f := (aux_sym_4300 j₀ (Polynomial.X : Polynomial A)).preΨ p with hf
  refine eval_of_poly_power_series_lem f (constantCoeff ξ) ?_ rfl ?_ ht₀ hya ?_ n
  · rw [hf, eq_of_ring_hom_lem_26, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    exact aux_sym_2511
  · apply aux_injective_lem
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, eq_of_ring_hom_lem_26]
    have hX : ((laurentAlgHomDef_2 A).comp Polynomial.coeToPowerSeries.ringHom)
        Polynomial.X = HahnSeries.single 1 1 := by
      rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        laurent_eq_lem]
    rw [hX, ← hξ]
    have hpf : ((p : ℕ) : LaurentSeries L) ≠ 0 := by
      rw [← map_natCast (HahnSeries.C : L →+* LaurentSeries L)]
      exact (map_ne_zero_iff _ HahnSeries.C_injective).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact (hDiv _ _ (k • aux_sym_3548) p h_step_47578 hodd hpf h_step_54497).mp h_step_32483
  · apply (fun a b (h : algebraMap A L a = algebraMap A L b) =>
      Subtype.ext h)
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, eq_of_ring_hom_lem_26]
    have hX : ((algebraMap A L).comp (Polynomial.evalRingHom t₀))
        Polynomial.X = (t₀ : L) := by simp
    rw [hX, show algebraMap A L y = (k • T).xRep 0 from hy.symm]
    exact (hDiv _ _ (k • T) p h_step_46560 hodd (Nat.cast_ne_zero.mpr hp.ne_zero) h_step_33949).mp hpT

private theorem power_series_coeff_lt_of_poly_lem {L : Type} [Field L] (A : ValuationSubring L)
    (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (aux_sym_10106 : IsUnit (6 : A))
    (aux_sym_3548 : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (ξ : ℕ → A⟦X⟧) (hξ : ∀ k, 0 < k → k < p → (k • aux_sym_3548).xRep 0 = laurentAlgHomDef_2 A (ξ k))
    (aux_sym_2868 : A⟦X⟧) (hDA : aux_sym_2868 * aux_sym_9840 j₀ (X : A⟦X⟧) = 1728 * X ^ aux_sym_7190 j₀)
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : weierstrassFinsetSumDef_2 (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p aux_sym_3548 - j₀ -
        Polynomial.aeval (aux_sym_4971 (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (aux_sym_4971 (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∀ i < aux_sym_7190 j₀ * μ, coeff i (weierstrassFinsetSumDef (aux_sym_4300 j₀ (X : A⟦X⟧)) p ξ -
      (aux_sym_4300 j₀ (X : A⟦X⟧)).Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C aux_sym_2868)) =
        0 := by
  intro i hi
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨h_step_8017, h_step_42466⟩ := power_series_lem_7 j₀ aux_sym_10106
  obtain ⟨aux_sym_7915, h_step_40153⟩ : ∃ W : WeierstrassCurve A⟦X⟧, W = aux_sym_4300 j₀ (X : A⟦X⟧) := ⟨_, rfl⟩
  rw [← h_step_40153]
  rw [← h_step_40153] at h_step_42466
  have h_step_34458 : aux_sym_7915.map (laurentAlgHomDef_2 A) = aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L) := by
    rw [h_step_40153, eq_of_ring_hom_lem_251, laurent_eq_lem]
  have h_step_47578 : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ = laurentAlgHomDef_2 A aux_sym_7915.Δ := by
    rw [← WeierstrassCurve.map_Δ, h_step_34458]
  have h_step_41921 : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [h_step_47578]; exact (map_ne_zero_iff _ (aux_injective_lem A)).mpr h_step_42466.ne_zero
  have hsF : aux_sym_9840 j₀ (HahnSeries.single 1 1 : LaurentSeries L) =
      laurentAlgHomDef_2 A (aux_sym_9840 j₀ (X : A⟦X⟧)) := by
    rw [eq_of_ring_hom_lem_410, laurent_eq_lem]
  have h_step_27719 : aux_sym_9840 j₀ (HahnSeries.single 1 1 : LaurentSeries L) ≠ 0 := by
    rw [hsF]; exact (map_ne_zero_iff _ (aux_injective_lem A)).mpr h_step_8017.ne_zero
  have h_step_49881 : aux_sym_4971 (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀ =
      laurentAlgHomDef_2 A aux_sym_2868 := by
    rw [aux_eq_lem_15433 j₀ _ hj h_step_27719 h_step_41921, div_eq_iff h_step_27719, hsF, ← map_mul, hDA, map_mul,
      map_pow, laurent_eq_lem, map_ofNat]
  have hQ : weierstrassFinsetSumDef_2 (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p aux_sym_3548 *
      (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p =
        laurentAlgHomDef_2 A (weierstrassFinsetSumDef aux_sym_7915 p ξ) := by
    rw [eq_of_weierstrass_lem_52 _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ h_step_41921), eq_of_weierstrass_ring_hom_lem_14,
      h_step_34458]
    exact eq_of_weierstrass_finset_lem _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact hξ k (by omega) hk.2
  have hE : Polynomial.aeval (laurentAlgHomDef_2 A aux_sym_2868) (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      laurentAlgHomDef_2 A ((trunc μ ψ).eval₂ PowerSeries.C aux_sym_2868) := by
    rw [trunc_map, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    refine RingHom.ext fun a => ?_
    simp only [laurentAlgHomDef_2, RingHom.comp_apply, PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
    simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]
  rw [h_step_49881, hE] at hg
  obtain ⟨aux_sym_1596, hdU⟩ := h_step_8017
  have h_step_47407 : aux_sym_2868 = 1728 * X ^ aux_sym_7190 j₀ * ((aux_sym_1596⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := by
    rw [← hDA, ← hdU, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨V, hV⟩ : ∃ V : A⟦X⟧, V = (1728 * ((aux_sym_1596⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧)) ^ μ * aux_sym_7915.Δ ^ p :=
    ⟨_, rfl⟩
  have h_step_25749 : aux_sym_2868 ^ μ * aux_sym_7915.Δ ^ p = X ^ (aux_sym_7190 j₀ * μ) * V := by
    rw [hV, h_step_47407, pow_mul]; ring
  obtain ⟨B, h_step_18648⟩ : ∃ B : A⟦X⟧, B = weierstrassFinsetSumDef aux_sym_7915 p ξ -
      aux_sym_7915.Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C aux_sym_2868) := ⟨_, rfl⟩
  rw [← h_step_18648]
  have hB : laurentAlgHomDef_2 A B = laurentAlgHomDef_2 A (aux_sym_2868 ^ μ * aux_sym_7915.Δ ^ p) * HahnSeries.ofPowerSeries ℤ L g := by
    rw [h_step_18648, map_sub, map_mul, map_pow, map_add, map_intCast, ← hQ, ← h_step_47578, map_mul, map_pow,
      map_pow, ← h_step_47578]
    linear_combination ((aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p) * hg
  have aux_sym_5060 : PowerSeries.map (algebraMap A L) B =
      X ^ (aux_sym_7190 j₀ * μ) * (PowerSeries.map (algebraMap A L) V * g) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [h_step_25749] at hB
    change HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) B) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) (X ^ (aux_sym_7190 j₀ * μ) * V)) *
        HahnSeries.ofPowerSeries ℤ L g at hB
    rw [hB, ← map_mul]
    congr 1
    rw [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
  have hdvd : (X : L⟦X⟧) ^ (aux_sym_7190 j₀ * μ) ∣ PowerSeries.map (algebraMap A L) B := ⟨_, aux_sym_5060⟩
  have h0 := PowerSeries.X_pow_dvd_iff.mp hdvd i hi
  rw [coeff_map] at h0
  exact hinj (by rw [h0, map_zero])

private theorem eval_of_power_series_coeff_lem {R : Type} [CommRing R] (j₀ : ℤ) (p : ℕ) (t₀ : R)
    (ξ : ℕ → R⟦X⟧) (y : ℕ → R)
    (hy : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀)
    (aux_sym_2868 : R⟦X⟧) (hDA : aux_sym_2868 * aux_sym_9840 j₀ (X : R⟦X⟧) = 1728 * X ^ aux_sym_7190 j₀)
    (D₀ : R) (h_step_19176 : D₀ * aux_sym_9840 j₀ t₀ = 1728 * t₀ ^ aux_sym_7190 j₀)
    (hd₀ : IsUnit (aux_sym_9840 j₀ t₀)) (ψ : R⟦X⟧) (μ : ℕ)
    (hB : ∀ i < aux_sym_7190 j₀ * μ, coeff i (weierstrassFinsetSumDef (aux_sym_4300 j₀ (X : R⟦X⟧)) p ξ -
      (aux_sym_4300 j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C aux_sym_2868)) = 0) :
    t₀ ^ (aux_sym_7190 j₀ * μ) ∣ weierstrassFinsetSumDef (aux_sym_4300 j₀ t₀) p y -
      (aux_sym_4300 j₀ t₀).Δ ^ p * ((j₀ : R) + (trunc μ ψ).eval D₀) := by
  obtain ⟨n, hn⟩ : ∃ n, n = aux_sym_7190 j₀ * μ := ⟨_, rfl⟩
  rw [← hn] at hB ⊢
  obtain ⟨B, h_step_18648⟩ : ∃ B, B = weierstrassFinsetSumDef (aux_sym_4300 j₀ (X : R⟦X⟧)) p ξ -
      (aux_sym_4300 j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C aux_sym_2868) :=
    ⟨_, rfl⟩
  rw [← h_step_18648] at hB
  have hB0 : idealDef_59 t₀ n B = 0 := by
    have aux_sym_6778 : trunc n B = 0 := by
      ext i
      rw [coeff_trunc, Polynomial.coeff_zero]
      split_ifs with hi
      · exact hB i hi
      · rfl
    rw [ideal_eval_eq_of_power_series_lem, aux_sym_6778, Polynomial.eval_zero, map_zero]
  have h_step_25907 : (aux_sym_4300 j₀ (X : R⟦X⟧)).map (idealDef_59 t₀ n) =
      (aux_sym_4300 j₀ t₀).map (Ideal.Quotient.mk (Ideal.span {t₀ ^ n})) := by
    rw [eq_of_ring_hom_lem_251, eq_of_ring_hom_lem_251, ideal_eq_lem_25]
  have h_step_22989 : idealDef_59 t₀ n (weierstrassFinsetSumDef (aux_sym_4300 j₀ (X : R⟦X⟧)) p ξ) =
      Ideal.Quotient.mk _ (weierstrassFinsetSumDef (aux_sym_4300 j₀ t₀) p y) := by
    rw [eq_of_weierstrass_ring_hom_lem_14, h_step_25907, eq_of_weierstrass_ring_hom_lem_14]
    refine eq_of_weierstrass_finset_lem _ _ fun k hk => ?_
    obtain ⟨aux_sym_6640, hkp⟩ := Finset.mem_Ico.mp hk
    rw [ideal_eval_eq_of_power_series_lem]
    exact ideal_eq_lem_22 (dvd_sub_comm.mp (hy k aux_sym_6640 hkp n))
  have hΔ : idealDef_59 t₀ n (aux_sym_4300 j₀ (X : R⟦X⟧)).Δ =
      Ideal.Quotient.mk _ (aux_sym_4300 j₀ t₀).Δ := by
    rw [← WeierstrassCurve.map_Δ, h_step_25907, WeierstrassCurve.map_Δ]
  have hden : idealDef_59 t₀ n (aux_sym_9840 j₀ (X : R⟦X⟧)) =
      Ideal.Quotient.mk _ (aux_sym_9840 j₀ t₀) := by
    rw [eq_of_ring_hom_lem_410, eq_of_ring_hom_lem_410, ideal_eq_lem_25]
  have h_step_12401 : idealDef_59 t₀ n aux_sym_2868 = Ideal.Quotient.mk _ D₀ := by
    have h1 : idealDef_59 t₀ n aux_sym_2868 * idealDef_59 t₀ n (aux_sym_9840 j₀ (X : R⟦X⟧)) =
        Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) D₀ *
          Ideal.Quotient.mk _ (aux_sym_9840 j₀ t₀) := by
      rw [← map_mul, hDA, ← map_mul, h_step_19176, map_mul, map_mul, map_pow, map_pow,
        ideal_eq_lem_25, map_ofNat, map_ofNat]
    rw [hden] at h1
    exact (hd₀.map _).mul_left_inj.mp h1
  have hC : (idealDef_59 t₀ n).comp (PowerSeries.C (R := R)) =
      Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) := RingHom.ext (ideal_eq_lem_49 t₀ n)
  have aux_sym_398 : idealDef_59 t₀ n ((trunc μ ψ).eval₂ PowerSeries.C aux_sym_2868) =
      Ideal.Quotient.mk _ ((trunc μ ψ).eval D₀) := by
    rw [Polynomial.hom_eval₂, h_step_12401, hC, Polynomial.eval₂_at_apply]
  rw [h_step_18648, map_sub, map_mul, map_pow, map_add, map_intCast, h_step_22989, hΔ, aux_sym_398] at hB0
  apply of_ideal_lem_88
  rw [map_mul, map_pow, map_add, map_intCast]
  exact sub_eq_zero.mp hB0

private theorem power_series_alg_hom_exists_of_poly_lem {L : Type} [Field L] [CharZero L] (A : ValuationSubring L)
    (hDiv : weierstrassEvalDef_2) (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (aux_sym_8215 : 5 ≤ p) (aux_sym_10106 : IsUnit (6 : A)) (t₀ : A) (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (aux_sym_3548 : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (h_step_16102 : addOrderOf aux_sym_3548 = p) (T : (aux_sym_4300 j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (ξ : ℕ → A⟦X⟧) (y : ℕ → A)
    (hξ : ∀ k, 0 < k → k < p → (k • aux_sym_3548).xRep 0 = laurentAlgHomDef_2 A (ξ k))
    (hy : ∀ k, 0 < k → k < p → (k • T).xRep 0 = y k)
    (hya : ∀ k, 0 < k → k < p → y k - constantCoeff (ξ k) ∈ IsLocalRing.maximalIdeal A)
    (aux_sym_2511 : ∀ k, 0 < k → k < p → IsUnit (((aux_sym_4300 j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff (ξ k))))
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : weierstrassFinsetSumDef_2 (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p aux_sym_3548 - j₀ -
        Polynomial.aeval (aux_sym_4971 (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (aux_sym_4971 (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∃ c : A, (aux_sym_4300 j₀ (t₀ : L)).Δ ^ p * (weierstrassFinsetSumDef_2 (aux_sym_4300 j₀ (t₀ : L)) p T - j₀ -
      (trunc μ (PowerSeries.map (algebraMap A L) ψ)).eval (aux_sym_4971 (aux_sym_4300 j₀ (t₀ : L)) - j₀)) =
      (t₀ : L) ^ (aux_sym_7190 j₀ * μ) * c := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨h_step_8017, h_step_42466⟩ := power_series_lem_7 j₀ aux_sym_10106
  obtain ⟨aux_sym_1596, hdU⟩ := h_step_8017
  have hd₀ : IsUnit (aux_sym_9840 j₀ t₀) := by
    have hm : ∀ n : ℕ, 0 < n → t₀ ^ n ∈ nonunits A := fun n hn =>
      (IsLocalRing.mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ ht₀ n hn)
    unfold aux_sym_9840
    split_ifs
    · exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 2 two_pos)
    · rw [← neg_sub]
      exact (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 3 three_pos)).neg
  obtain ⟨h_step_1936, h_step_29284⟩ := id hd₀
  obtain ⟨aux_sym_2868, hDA⟩ : ∃ D : A⟦X⟧,
      D = (1728 : A⟦X⟧) * X ^ aux_sym_7190 j₀ * ((aux_sym_1596⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := ⟨_, rfl⟩
  have h_step_38760 : aux_sym_2868 * aux_sym_9840 j₀ (X : A⟦X⟧) = 1728 * X ^ aux_sym_7190 j₀ := by
    rw [hDA, ← hdU, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨D₀, h_step_19176⟩ : ∃ D : A, D = (1728 : A) * t₀ ^ aux_sym_7190 j₀ * ((h_step_1936⁻¹ : Aˣ) : A) :=
    ⟨_, rfl⟩
  have h_step_37251 : D₀ * aux_sym_9840 j₀ t₀ = 1728 * t₀ ^ aux_sym_7190 j₀ := by
    rw [h_step_19176, ← h_step_29284, mul_assoc, Units.inv_mul, mul_one]
  have hB := power_series_coeff_lt_of_poly_lem A j₀ hj p hp aux_sym_10106 aux_sym_3548 ξ hξ aux_sym_2868 h_step_38760 ψ μ g hg
  have h_step_40507 : aux_sym_9840 j₀ (t₀ : L) = algebraMap A L (aux_sym_9840 j₀ t₀) :=
    (eq_of_ring_hom_lem_410 (algebraMap A L) j₀ t₀).symm
  have h_step_2204 : aux_sym_9840 j₀ (t₀ : L) ≠ 0 := by
    rw [h_step_40507]; exact (map_ne_zero_iff _ hinj).mpr hd₀.ne_zero
  have h_step_46560 : (aux_sym_4300 j₀ (t₀ : L)).Δ ≠ 0 := by
    rw [aux_eq_lem_11407]; exact mul_ne_zero (by norm_num) h_step_2204
  have h_step_41921 : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [← laurent_eq_lem, ← eq_of_ring_hom_lem_251, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (aux_injective_lem A)).mpr h_step_42466.ne_zero
  have hy' : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀ :=
    fun k hk hkp n => eval_of_power_series_laurent_lem A hDiv j₀ p hp aux_sym_8215 t₀ ht₀ h_step_46560 h_step_41921 aux_sym_3548 h_step_16102 T hT k hk
      hkp (ξ k) (hξ k hk hkp) (y k) (hy k hk hkp) (hya k hk hkp) (aux_sym_2511 k hk hkp) n
  obtain ⟨c, hc'⟩ := eval_of_power_series_coeff_lem j₀ p t₀ ξ y hy' aux_sym_2868 h_step_38760 D₀ h_step_37251 hd₀ ψ μ hB
  refine ⟨c, ?_⟩
  have h_step_51411 := congrArg (algebraMap A L) hc'
  rw [map_sub, map_mul, map_pow, map_add, map_intCast, eq_of_weierstrass_ring_hom_lem_14, eq_of_ring_hom_lem_251,
    ← WeierstrassCurve.map_Δ, eq_of_ring_hom_lem_251, ← Polynomial.eval_map_apply, map_mul, map_pow]
    at h_step_51411
  have h_step_48668 : weierstrassFinsetSumDef (aux_sym_4300 j₀ (algebraMap A L t₀)) p (fun k => algebraMap A L (y k)) =
      weierstrassFinsetSumDef_2 (aux_sym_4300 j₀ (t₀ : L)) p T * (aux_sym_4300 j₀ (t₀ : L)).Δ ^ p := by
    rw [eq_of_weierstrass_lem_52 _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ h_step_46560)]
    exact eq_of_weierstrass_finset_lem _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact (hy k (by omega) hk.2).symm
  have h_step_41313 : algebraMap A L D₀ = aux_sym_4971 (aux_sym_4300 j₀ (t₀ : L)) - j₀ := by
    rw [aux_eq_lem_15433 j₀ _ hj h_step_2204 h_step_46560, eq_div_iff h_step_2204, h_step_40507, ← map_mul, h_step_37251, map_mul,
      map_pow, map_ofNat]
    rfl
  rw [trunc_map, ← h_step_41313]
  simp only [ValuationSubring.algebraMap_apply] at h_step_51411 h_step_48668 ⊢
  linear_combination h_step_51411 - h_step_48668

private theorem aux_eq_lem_12369 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem aux_sym_5099 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem eq_of_number_field_lem_44 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L 1728 = 1 ∧ w.valuation L 1259712 = 1 := by
  have aux_sym_10106 := aux_sym_5099 w 6
  push_cast at aux_sym_10106
  have aux_sym_8197 := (aux_eq_lem_12369 aux_sym_10106 (aux_sym_5099 w p) (by rw [← map_mul, h])).1
  have h2 := aux_sym_5099 w 2
  have h3 := aux_sym_5099 w 3
  push_cast at h2 h3
  obtain ⟨e2, aux_sym_7858⟩ := aux_eq_lem_12369 h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, aux_sym_8197])
  refine ⟨aux_sym_8197, ?_, ?_⟩
  · rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, aux_sym_7858]; simp
  · rw [show (1259712 : L) = 2 ^ 6 * 3 ^ 9 by norm_num, map_mul, map_pow, map_pow, e2, aux_sym_7858]; simp

private theorem eq_of_number_field_lem_69 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (ht : w.valuation L t₀ < 1) :
    w.valuation L (aux_sym_9840 j₀ t₀) = 1 := by
  unfold aux_sym_9840
  split_ifs
  · exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))
  · rw [← neg_sub, Valuation.map_neg]
    exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))

private theorem power_series_alg_hom_eq_of_valuation_lem {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (φ : L⟦X⟧)
    (h : ∀ n, v (coeff n φ) ≤ 1) :
    ∃ ψ : v.valuationSubring⟦X⟧, PowerSeries.map (algebraMap v.valuationSubring L) ψ = φ := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n φ, h n⟩, ?_⟩
  ext n
  simp [coeff_map]

theorem aux_lem_3262 : auxDef_7757 := by
  intro hDiv h_step_33908 h_step_12042 hInt L _ _ w j₀ a b l θ t₀ p T P₀ hp aux_sym_8215 hprime h_step_14477 ht₀ hT hP₀ h_step_47203
    h_step_18966 aux_sym_2511
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨aux_sym_10106, h1728, h_step_53168⟩ := eq_of_number_field_lem_44 w p h_step_14477
  obtain ⟨aux_sym_3548, x, h_step_16102, hx⟩ := h_step_33908 L j₀ p P₀ hj hp aux_sym_8215 hP₀
  have aux_sym_7039 : ¬ (p : ℤ) ∣ (l : ℤ) := by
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
    exact aux_sym_7039 (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := hm ▸ Nat.mod_lt _ hp.pos
  have h_step_28502 : l • aux_sym_3548 = m • aux_sym_3548 := by rw [hm, ← h_step_16102, mod_addOrderOf_nsmul]
  have h_step_26212 : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  obtain ⟨hx1, hc1, -⟩ := hx 1 one_pos hp.one_lt
  obtain ⟨hxm, aux_sym_7610, -⟩ := hx m (Nat.pos_of_ne_zero hm0) hmp
  obtain ⟨u, φ, hu, hφ, hg⟩ := h_step_12042 L p j₀ a b l θ aux_sym_3548 (x 1) (x m) hp aux_sym_8215 hprime h_step_16102
    (by rw [← hx1, one_nsmul]) (by rw [h_step_28502, hxm]) (by rw [aux_sym_7610, hc1, ← h_step_26212, h_step_47203, one_nsmul])
  have h_step_34361 := hInt L w p j₀ u φ hp aux_sym_8215 h_step_14477 hu hφ
  refine ⟨u, φ, hu, hφ, fun μ => ⟨h_step_34361 μ, ?_⟩⟩
  obtain ⟨g, hg⟩ := hg μ
  have h_step_17582 : ∀ k, 0 < k → k < p → ∀ n, w.valuation L (coeff n (x k)) ≤ 1 := fun k hk hkp =>
    (hx k hk hkp).2.2 inferInstance w h_step_14477 (fun i hi hip => (h_step_18966 i hi hip).1)
  have hlift : ∀ k, ∃ ξ : (w.valuation L).valuationSubring⟦X⟧, 0 < k → k < p →
      PowerSeries.map (algebraMap (w.valuation L).valuationSubring L) ξ = x k := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨ξ, hξ⟩ := power_series_alg_hom_eq_of_valuation_lem _ (x k) (h_step_17582 k h.1 h.2)
      exact ⟨ξ, fun _ _ => hξ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ξ hξ using hlift
  have h_step_29935 : ∀ k, ∃ y : (w.valuation L).valuationSubring, 0 < k → k < p →
      (y : L) = (k • T).xRep 0 := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨h1, h2⟩ := h_step_18966 k h.1 h.2
      have aux_sym_6589 : w.valuation L ((k • T).xRep 0) ≤ 1 := by
        rw [show (k • T).xRep 0 = ((k • T).xRep 0 - (k • P₀).xRep 0) + (k • P₀).xRep 0 by ring]
        exact (Valuation.map_add _ _ _).trans (max_le h2.le h1)
      exact ⟨⟨_, aux_sym_6589⟩, fun _ _ => rfl⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose y hy using h_step_29935
  obtain ⟨ψ, hψ⟩ := power_series_alg_hom_eq_of_valuation_lem _ φ h_step_34361
  rw [← hψ] at hg
  have hcc : ∀ k, 0 < k → k < p →
      ((constantCoeff (ξ k) : (w.valuation L).valuationSubring) : L) = (k • P₀).xRep 0 := by
    intro k hk hkp
    rw [← (hx k hk hkp).2.1, ← hξ k hk hkp, eq_of_power_series_lem_9]
    rfl
  have h_step_9835 : IsUnit (6 : (w.valuation L).valuationSubring) := by
    refine aux_lem_1965 _ _ ?_
    rw [← ValuationSubring.algebraMap_apply, map_ofNat, aux_sym_10106]
  obtain ⟨c, hc⟩ := power_series_alg_hom_exists_of_poly_lem (w.valuation L).valuationSubring hDiv j₀ hj p hp aux_sym_8215 h_step_9835
    ⟨t₀, ht₀.le⟩ (local_ring_mem_of_valuation_lem _ _ ht₀) aux_sym_3548 h_step_16102 T hT ξ y
    (fun k hk hkp => by
      simp only [laurentAlgHomDef_2, RingHom.comp_apply, hξ k hk hkp]
      exact (hx k hk hkp).1)
    (fun k hk hkp => (hy k hk hkp).symm)
    (fun k hk hkp => by
      refine local_ring_mem_of_valuation_lem _ _ ?_
      have e : (((y k - constantCoeff (ξ k) : (w.valuation L).valuationSubring)) : L) =
          (k • T).xRep 0 - (k • P₀).xRep 0 := by
        rw [← hy k hk hkp, ← hcc k hk hkp]
        rfl
      rw [e]
      exact (h_step_18966 k hk hkp).2)
    (fun k hk hkp => by
      refine aux_lem_1965 _ _ ?_
      rw [← ValuationSubring.algebraMap_apply, ← Polynomial.eval_map_apply,
        ← Polynomial.derivative_map, eq_of_ring_hom_lem_26, map_zero,
        ValuationSubring.algebraMap_apply, hcc k hk hkp]
      exact aux_sym_2511 k hk hkp)
    ψ μ g hg
  have hd := eq_of_number_field_lem_69 w j₀ t₀ ht₀
  have aux_sym_6653 : aux_sym_9840 j₀ t₀ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hd; exact zero_ne_one hd
  have h_step_39194 : w.valuation L (aux_sym_4300 j₀ t₀).Δ = 1 := by
    rw [aux_eq_lem_11407, map_mul, h_step_53168, hd, one_mul]
  have h_step_36501 : (aux_sym_4300 j₀ t₀).Δ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_step_39194; exact zero_ne_one h_step_39194
  have h_step_19878 : w.valuation L (aux_sym_4971 (aux_sym_4300 j₀ t₀) - j₀) = w.valuation L t₀ ^ aux_sym_7190 j₀ := by
    rw [aux_eq_lem_15433 j₀ t₀ hj aux_sym_6653 h_step_36501, map_div₀, map_mul, h1728, hd, map_pow]
    simp
  have aux_sym_6589 := congrArg (w.valuation L) hc
  rw [map_mul, map_mul, map_pow, map_pow, h_step_39194, one_pow, one_mul] at aux_sym_6589
  rw [← hψ]
  refine (le_of_eq aux_sym_6589).trans ?_
  change w.valuation L t₀ ^ (aux_sym_7190 j₀ * μ) * w.valuation L (c : L) ≤ _
  rw [h_step_19878, ← pow_mul]
  calc w.valuation L t₀ ^ (aux_sym_7190 j₀ * μ) * w.valuation L (c : L)
      ≤ w.valuation L t₀ ^ (aux_sym_7190 j₀ * μ) * 1 := by gcongr; exact c.2
    _ = _ := mul_one _

end AuxNs3019
