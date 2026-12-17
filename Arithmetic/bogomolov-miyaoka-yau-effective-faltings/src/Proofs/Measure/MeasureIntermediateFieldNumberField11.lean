import Proofs.Measure.MeasurableMeasureIntegral46

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs5766

def aux_sym_373 {R : Type} [CommRing R] (t x y : R) : R :=
  (5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
    (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 -
      ((2 * t - 2) * x - 2 * t) * y

def den {R : Type} [CommRing R] (t x : R) : R := (t - 3) ^ 2 * x ^ 4

theorem aux_sym_7629 {K : Type} [Field K] (t x y : K) : AuxNs334 t x y = aux_sym_373 t x y / den t x := rfl

theorem aux_eq_lem_69 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x y : R) :
    φ (aux_sym_373 t x y) = aux_sym_373 (φ t) (φ x) (φ y) := by
  simp only [aux_sym_373, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem aux_eq_lem_125 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (t x : R) :
    φ (den t x) = den (φ t) (φ x) := by
  simp only [den, map_sub, map_mul, map_pow, map_ofNat]

theorem aux_eq_lem_3452 (κ : Type) [Field κ] (t : ℕ) :
    (aux_sym_104 (t : ℤ)).map (Int.castRingHom κ) = aux_sym_104 (t : κ) := by
  simp [aux_sym_104]

theorem aux_lem_539 {k : Type} [Field k] (q : PowerSeries k) (n : ℤ) (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, rfl⟩
  simp at hn
  omega

theorem aux_lem_572 {k : Type} [Field k] (q : PowerSeries k) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff 0 = PowerSeries.constantCoeff q := by
  have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) q 0
  simp only [Nat.cast_zero] at h0
  rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem aux_sym_375 {k : Type} [Field k] (q : PowerSeries k)
    (hq : PowerSeries.constantCoeff q ≠ 0) : (HahnSeries.ofPowerSeries ℤ k q).order = 0 := by
  have h0 : (HahnSeries.ofPowerSeries ℤ k q).coeff 0 ≠ 0 := by rw [aux_lem_572]; exact hq
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 := aux_lem_539 q _ hlt
  rw [HahnSeries.coeff_order_eq_zero] at h1
  exact h0 (by rw [h1]; rfl)

theorem aux_sym_10313 {K : Type} [Field K] [Algebra ℚ K] (t : ℕ) (x y : K) (a b : ℚ)
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (h : auxDef_1945 j x y a b) (hd : den (t : ℚ) a ≠ 0)
    (hn : aux_sym_373 (t : ℚ) a b ≠ 0) :
    (j (AuxNs334 (algebraMap ℚ K t) x y)).order = 0 ∧
      (j (AuxNs334 (algebraMap ℚ K t) x y)).coeff 0 = aux_sym_373 (t : ℚ) a b / den (t : ℚ) a := by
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
  have aux_sym_1270 : j (algebraMap ℚ K t) = ι (t : PowerSeries ℚ) := by
    simp only [map_natCast]
  have hc0 : PowerSeries.constantCoeff (PowerSeries.C a + PowerSeries.X) = a := by simp
  set P := aux_sym_373 (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X) w
  set Q := den (t : PowerSeries ℚ) (PowerSeries.C a + PowerSeries.X)
  have hP : PowerSeries.constantCoeff P = aux_sym_373 (t : ℚ) a b := by
    rw [aux_eq_lem_69, map_natCast, hc0, hw0]
  have hQ : PowerSeries.constantCoeff Q = den (t : ℚ) a := by
    rw [aux_eq_lem_125, map_natCast, hc0]
  have h_step_17208 : PowerSeries.constantCoeff Q ≠ 0 := hQ ▸ hd
  have h_step_55422 : j (AuxNs334 (algebraMap ℚ K t) x y) = ι (P * Q⁻¹) := by
    rw [aux_sym_7629, map_div₀, aux_eq_lem_69 j, aux_eq_lem_125 j, aux_sym_1270, hxs, ← hwy, ← aux_eq_lem_69 ι, ← aux_eq_lem_125 ι,
      map_mul, div_eq_mul_inv]
    congr 1
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel _ h_step_17208, map_one]
  have hPQ : PowerSeries.constantCoeff (P * Q⁻¹) = aux_sym_373 (t : ℚ) a b / den (t : ℚ) a := by
    rw [map_mul, PowerSeries.constantCoeff_inv, hP, hQ, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · rw [h_step_55422]
    apply aux_sym_375
    rw [hPQ]
    exact div_ne_zero hn hd
  · rw [h_step_55422, aux_lem_572, hPQ]

theorem aux_lem_242 {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (hρ : Function.Surjective ρ) (z : V) (hz : ρ z ≠ 0) : (z : K)⁻¹ ∈ V := by
  have aux_sym_5181 : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  have hu : IsUnit z := by
    by_contra hu
    apply hz
    rw [← RingHom.mem_ker, aux_sym_5181, IsLocalRing.mem_maximalIdeal]
    exact hu
  obtain ⟨v, aux_sym_6589⟩ := hu.exists_right_inv
  have hv' : (z : K) * (v : K) = 1 := by
    have := congrArg Subtype.val aux_sym_6589
    simpa using this
  rw [← eq_inv_of_mul_eq_one_right hv']
  exact v.2

theorem finrank_alg_hom_eq_lem_19 {K K' : Type} [Field K] [Field K'] [Algebra ℚ K] [Algebra K K']
    [Algebra ℚ K'] [IsScalarTower ℚ K K'] (x : K) (d n : ℕ) (hx : finrank ℚ⟮x⟯ K = d)
    (hd : 0 < d) (hK : finrank K K' = n) (hn : 0 < n) :
    finrank ℚ⟮algebraMap K K' x⟯ K' = d * n := by
  set E := ℚ⟮x⟯
  haveI : FiniteDimensional E K := Module.finite_of_finrank_pos (by omega)
  haveI : FiniteDimensional K K' := Module.finite_of_finrank_pos (by omega)
  have h1 : finrank E K' = d * n := by rw [← Module.finrank_mul_finrank E K K', hx, hK]
  set ι := IsScalarTower.toAlgHom ℚ K K'
  have aux_sym_5060 : E.map ι = ℚ⟮algebraMap K K' x⟯ := by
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
  rw [aux_sym_5060] at h2
  exact h2

theorem aux_decl_260 (b : AuxStruct230) (h_step_1761 : auxDef_6867) (hyp : numberFieldPlacePolyDef_14) (red : ringHomDef_178)
    (h_step_11836 : algHomDef_54) (n t : ℕ) (hn : 0 < n) {K0 K' : Type} [Field K0] [Field K']
    [Algebra ℚ K0] [Algebra K0 K'] [Algebra ℚ K'] [IsScalarTower ℚ K0 K'] {x y : K0}
    (hH : AuxNs1564 (aux_sym_104 (t : ℚ)) x y) {w : K'}
    (hw : finrankAlgHomDef_2 n (AuxNs334 (algebraMap ℚ K0 t) x y) w) (v : FinitePlace ℚ)
    (aux_sym_6589 : v (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1) :
    finrankRingHomAlgHomDef K' (2 * n + 1 - n.gcd 4) v.1 := by
  set N : ℤ := 6 * n * ((t : ℤ) * (t + 1) * (3 * t - 1) * (t - 3)) with hN
  have h_step_54789 : v (N : ℚ) = 1 := by
    rw [hN]
    push_cast
    exact aux_sym_6589
  have hfac : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (6 : κ) ≠ 0 ∧ (n : κ) ≠ 0 ∧
      (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := by
    intro κ _ h
    rw [hN] at h
    push_cast at h
    obtain ⟨h', hP⟩ := mul_ne_zero_iff.mp h
    obtain ⟨aux_sym_10106, hn'⟩ := mul_ne_zero_iff.mp h'
    exact ⟨aux_sym_10106, hn', hP⟩
  have h_step_52168 : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → AuxNs168 2 (aux_sym_104 (t : κ)) := by
    intro κ _ h
    obtain ⟨aux_sym_10106, -, hP⟩ := hfac κ h
    exact (b.fld_930 κ t aux_sym_10106).1 hP
  have h_step_29535 : AuxNs1564 ((aux_sym_104 (t : ℤ)).map (Int.castRingHom ℚ)) x y := by
    rw [aux_eq_lem_3452]
    exact hH
  obtain ⟨V, κ, L, _, _, _, ρ, hxV, hyV, hfin, h_step_20780, h_step_23599, h_step_7401⟩ :=
    hyp ℚ K0 (aux_sym_104 (t : ℤ)) N x y v (fun κ _ h => by
      have hg := h_step_52168 κ h
      rw [aux_eq_lem_3452]
      exact ⟨hg.1, hg.2.1, by rw [hg.2.2.1]; norm_num⟩) h_step_54789 h_step_29535
  rw [aux_eq_lem_3452] at h_step_7401
  obtain ⟨h_step_20704, h_step_15309, h_step_30040⟩ := hfac κ h_step_20780
  haveI := hfin
  set xV : V := ⟨x, hxV⟩
  set aux_sym_3895 : V := ⟨y, hyV⟩
  have h_step_55826 : ρ xV ≠ 0 := fun h0 => h_step_23599.2.2.2.1 (RingHom.mem_range.mpr ⟨0, by rw [map_zero, h0]⟩)
  have h_step_34418 : (t : L) - 3 ≠ 0 := by
    have e : (t : L) - 3 = algebraMap κ L ((t : κ) - 3) := by
      simp only [map_sub, map_natCast, map_ofNat]
    rw [e]
    exact (_root_.map_ne_zero _).mpr (right_ne_zero_of_mul h_step_30040)
  set aux_sym_3480 : V := den (t : V) xV
  have h_step_25798 : ρ aux_sym_3480 = den (t : L) (ρ xV) := by
    rw [aux_eq_lem_125]
    simp only [map_natCast]
  have h_step_42155 : ρ aux_sym_3480 ≠ 0 := by
    rw [h_step_25798]
    exact mul_ne_zero (pow_ne_zero _ h_step_34418) (pow_ne_zero _ h_step_55826)
  have hinv := aux_lem_242 ρ h_step_23599.2.1 aux_sym_3480 h_step_42155
  set aux_sym_3082 : V := aux_sym_373 (t : V) xV aux_sym_3895 * ⟨(aux_sym_3480 : K0)⁻¹, hinv⟩
  have h_step_34788 : ((aux_sym_373 (t : V) xV aux_sym_3895 : V) : K0) = aux_sym_373 (t : K0) x y := by
    have e := aux_eq_lem_69 V.subtype (t : V) xV aux_sym_3895
    simp only [map_natCast] at e
    exact e
  have h_step_35813 : (aux_sym_3480 : K0) = den (t : K0) x := by
    have e := aux_eq_lem_125 V.subtype (t : V) xV
    simp only [map_natCast] at e
    exact e
  have aux_sym_6653 : (aux_sym_3480 : K0) ≠ 0 := fun h0 => h_step_42155 (by rw [show aux_sym_3480 = 0 from Subtype.ext h0, map_zero])
  have h_step_6581 : (aux_sym_3082 : K0) = AuxNs334 (algebraMap ℚ K0 t) x y := by
    show ((aux_sym_373 (t : V) xV aux_sym_3895 : V) : K0) * (aux_sym_3480 : K0)⁻¹ = _
    rw [h_step_34788, aux_sym_7629, map_natCast, ← h_step_35813, div_eq_mul_inv]
  have h_step_7135 : ρ aux_sym_3082 = AuxNs334 (algebraMap κ L t) (ρ xV) (ρ aux_sym_3895) := by
    have hmul : aux_sym_3082 * aux_sym_3480 = aux_sym_373 (t : V) xV aux_sym_3895 := Subtype.ext (by
      show ((aux_sym_373 (t : V) xV aux_sym_3895 : V) : K0) * (aux_sym_3480 : K0)⁻¹ * aux_sym_3480 = _
      rw [inv_mul_cancel_right₀ aux_sym_6653])
    have e : ρ aux_sym_3082 = ρ (aux_sym_373 (t : V) xV aux_sym_3895) / ρ aux_sym_3480 := by
      rw [eq_div_iff h_step_42155, ← map_mul, hmul]
    rw [e, aux_eq_lem_69, h_step_25798, aux_sym_7629]
    simp only [map_natCast]
  have h_step_25839 : 6 * ((t : κ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 := mul_ne_zero h_step_20704 h_step_30040
  have h_step_27460 := h_step_11836 κ L L n (t : κ) (ρ xV) (ρ aux_sym_3895) inferInstance h_step_15309 h_step_25839 h_step_7401
  obtain ⟨L', _, _, w', hw'⟩ := h_step_1761 L n (ρ aux_sym_3082) hn (by rw [h_step_7135]; exact h_step_27460.1)
  letI : Algebra κ L' := ((algebraMap L L').comp (algebraMap κ L)).toAlgebra
  haveI : IsScalarTower κ L L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h_step_39373 := (h_step_11836 κ L L' n (t : κ) (ρ xV) (ρ aux_sym_3895) inferInstance h_step_15309 h_step_25839 h_step_7401).2 w'
    (by rw [← h_step_7135]; exact hw')
  exact red ℚ K0 K' κ L L' v.1 V ρ xV aux_sym_3082 _ n w w' hn h_step_23599 (by rw [h_step_6581]; exact hw) hw' h_step_39373

end AuxNs5766

theorem aux_lem_26184 : auxDef_2656 := by
  intro b h_step_1761 aux_sym_5695 hyp red h_step_11836 n t a hn ht ha
  have ht' : (13 : ℚ) ≤ t := by exact_mod_cast ht
  set aux_sym_1749 : ℚ := (3 * (t : ℚ) ^ 2 - 10 * t - 1) * (3 * (t : ℚ) ^ 2 + 2 * t + 3) *
    ((t : ℚ) ^ 2 + 10 * t - 3) / (32 * ((t : ℚ) - 1) ^ 3 * ((t : ℚ) + 1) ^ 2) with h_step_51704
  have h1 : (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have h2 : (t : ℚ) + 1 ≠ 0 := by intro h; linarith
  have h3 : (t : ℚ) - 3 ≠ 0 := by intro h; linarith
  have h4 : (t : ℚ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have h5 : 3 * (t : ℚ) ^ 2 + 6 * t - 1 ≠ 0 := by intro h; nlinarith
  have aux_sym_10106 : 3 * (t : ℚ) ^ 2 - 10 * t - 1 ≠ 0 := by intro h; nlinarith
  have h7 : 3 * (t : ℚ) ^ 2 + 2 * t + 3 ≠ 0 := by intro h; nlinarith
  have h_step_21241 : (t : ℚ) ^ 2 + 10 * t - 3 ≠ 0 := by intro h; nlinarith
  have h_step_256 : (t : ℚ) ≠ 0 := by intro h; linarith
  have h_step_42554 : 3 * (t : ℚ) - 1 ≠ 0 := by intro h; linarith
  have h_step_8747 : aux_sym_1749 ≠ 0 := by
    rw [h_step_51704]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero aux_sym_10106 h7) h_step_21241)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h1)) (pow_ne_zero _ h2))
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact div_ne_zero h5 (mul_ne_zero four_ne_zero h4)
  have hden : AuxNs5766.den (t : ℚ) a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ ha0)
  have hcov : AuxNs5766.aux_sym_373 (t : ℚ) a aux_sym_1749 = AuxNs5766.den (t : ℚ) a := by
    rw [ha, h_step_51704]
    unfold AuxNs5766.aux_sym_373 AuxNs5766.den
    field_simp
    ring
  have hb2 : aux_sym_1749 ^ 2 = (aux_sym_104 (t : ℚ)).eval a := by
    rw [ha, h_step_51704]
    simp only [aux_sym_104, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat, eval_one]
    field_simp
    ring
  have h_step_46615 : (t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h_step_256 h2) h_step_42554) h3
  obtain ⟨K0, _, _, x, y, hH⟩ := b.fld_1591 ℚ (aux_sym_104 (t : ℚ))
  have h_step_34939 : AuxNs168 2 (aux_sym_104 (t : ℚ)) := (b.fld_930 ℚ (t : ℚ) (by norm_num)).1 h_step_46615
  have aux_sym_8921 : 0 < (aux_sym_104 (t : ℚ)).natDegree := by rw [h_step_34939.2.2.1]; norm_num
  have hnorm : finrank ℚ⟮x⟯ K0 = 2 :=
    (b.normal ℚ K0 (aux_sym_104 (t : ℚ)) x y h_step_34939.1 h_step_34939.2.1 aux_sym_8921 hH).1
  obtain ⟨aux_sym_3336, hj0⟩ :=
    b.fld_596 ℚ K0 (aux_sym_104 (t : ℚ)) x y h_step_34939.1 h_step_34939.2.1 aux_sym_8921 hH a aux_sym_1749 h_step_8747 hb2
  have h_step_16473 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_step_16906 : 6 * ((t : ℚ) * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 :=
    mul_ne_zero (by norm_num) h_step_46615
  have h_step_13142 := h_step_11836 ℚ K0 K0 n (t : ℚ) x y inferInstance h_step_16473 h_step_16906 hH
  obtain ⟨K', _, _, w, hw⟩ := h_step_1761 K0 n _ hn h_step_13142.1
  letI : Algebra ℚ K' := ((algebraMap K0 K').comp (algebraMap ℚ K0)).toAlgebra
  haveI : IsScalarTower ℚ K0 K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcg := h_step_11836 ℚ K0 K' n (t : ℚ) x y inferInstance h_step_16473 h_step_16906 hH
  obtain ⟨h_step_26621, aux_sym_8282⟩ := AuxNs5766.aux_sym_10313 t x y a aux_sym_1749 aux_sym_3336 hj0 hden (hcov ▸ hden)
  obtain ⟨j', hj', -, -⟩ := aux_sym_5695 ℚ K0 K' n _ w aux_sym_3336 1 h_step_16473 hw one_ne_zero h_step_26621
    (by rw [aux_sym_8282, hcov, div_self hden, one_pow])
  refine ⟨K', inferInstance, inferInstance, algebraMap K0 K' x, algebraMap K0 K' y, j', aux_sym_1749,
    ?_, ?_, ?_, hcg.2 w hw, ?_⟩
  · have hy := hH.2.1
    rw [← AuxNs5766.aux_eq_lem_3452 ℚ t, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap] at hy
    rw [← map_pow, hy, Polynomial.aeval_algebraMap_apply]
  · refine ⟨?_, ?_, ?_, h_step_8747⟩ <;> rw [hj']
    exacts [hj0.1, hj0.2.1, hj0.2.2.1]
  · exact AuxNs5766.finrank_alg_hom_eq_lem_19 x 2 n hnorm two_pos hw.2.2 hn
  · intro v aux_sym_6589
    exact AuxNs5766.aux_decl_260 b h_step_1761 hyp red h_step_11836 n t hn hH hw v aux_sym_6589

end aux_sym_5167.aux_sym_7962.AuxNs1254
