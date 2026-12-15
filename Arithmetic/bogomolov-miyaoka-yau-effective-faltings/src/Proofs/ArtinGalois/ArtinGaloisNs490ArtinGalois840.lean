import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace CoreArithmeticNs3106

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {x : K}

@[reducible] def artinGaloisDef_840 (x : K) : Algebra k[X] k⟮x⟯ :=
  (aeval (⟨x, mem_adjoin_simple_self k x⟩ : k⟮x⟯)).toRingHom.toAlgebra

attribute [local instance] artinGaloisDef_840

theorem artin_galois_eq_lem_50 (p : k[X]) :
    algebraMap k[X] k⟮x⟯ p = aeval (⟨x, mem_adjoin_simple_self k x⟩ : k⟮x⟯) p := rfl

theorem mvpoly_poly_eq_lem_24 (p : k[X]) : ((algebraMap k[X] k⟮x⟯ p : k⟮x⟯) : K) = aeval x p := by
  change k⟮x⟯.val (aeval _ p) = _
  rw [← aeval_algHom_apply]
  rfl

theorem artin_galois_mem_of_mvpoly_poly_lem_90 (p : k[X]) : aeval x p ∈ k⟮x⟯ := by
  rw [← mvpoly_poly_eq_lem_24]
  exact SetLike.coe_mem _

theorem mvpoly_poly_inj_eq_lem (hx : Transcendental k x) :
    Function.Injective (algebraMap k[X] k⟮x⟯) := fun p q h => by
  apply transcendental_iff_injective.mp hx
  have := congrArg (fun z : k⟮x⟯ => (z : K)) h
  simpa only [mvpoly_poly_eq_lem_24] using this

theorem artin_galois_mem_lem_4 (hx : Transcendental k x) : IsFractionRing k[X] k⟮x⟯ := by
  have : FaithfulSMul k[X] k⟮x⟯ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact mvpoly_poly_inj_eq_lem hx
  refine IsFractionRing.of_field (R := k[X]) (K := k⟮x⟯) fun z => ?_
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff (F := k) (α := x) (z : K)).mp z.2
  exact ⟨r, s, Subtype.ext (by rw [IntermediateField.coe_div, mvpoly_poly_eq_lem_24, mvpoly_poly_eq_lem_24, h])⟩

theorem artin_galois_ne_of_separable_nat_deg_lem {G : k[X]} (hG : G.Separable) (hd : 0 < G.natDegree) (r : k[X]) : r ^ 2 ≠ G := by
  intro h
  have hu : IsUnit r := hG.squarefree r ⟨1, by rw [mul_one, ← sq, h]⟩
  have val_fld_2938 : IsUnit G := h ▸ hu.pow 2
  exact absurd (natDegree_eq_zero_of_isUnit val_fld_2938) hd.ne'

theorem artin_galois_prop_of_separable_nat_deg_lem (hx : Transcendental k x) {G : k[X]} (hG : G.Separable) (hd : 0 < G.natDegree)
    {y : K} (hy : y ^ 2 = aeval x G) : y ∉ k⟮x⟯ := by
  intro hm
  have := artin_galois_mem_lem_4 hx
  have h2 : (⟨y, hm⟩ : k⟮x⟯) ^ 2 = algebraMap k[X] k⟮x⟯ G :=
    Subtype.ext (by rw [mvpoly_poly_eq_lem_24, ← hy]; rfl)
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := k[X])
    two_pos (h2 ▸ isIntegral_algebraMap)
  apply artin_galois_ne_of_separable_nat_deg_lem hG hd r
  apply mvpoly_poly_inj_eq_lem hx
  rw [map_pow, hr, h2]

theorem separable_nat_deg_lt_lem_2 {G : k[X]} {y : K} (hy : y ^ 2 = aeval x G) : IsIntegral k⟮x⟯ y :=
  ⟨X ^ 2 - C (algebraMap k[X] k⟮x⟯ G), monic_X_pow_sub_C _ two_ne_zero, by
    simp [IntermediateField.algebraMap_apply, mvpoly_poly_eq_lem_24, hy]⟩

theorem nat_deg_le_of_finrank_lem (hx : Transcendental k x) {G : k[X]} (hG : G.Separable)
    (hd : 0 < G.natDegree) {y : K} (hy : y ^ 2 = aeval x G) :
    (minpoly k⟮x⟯ y).natDegree = 2 := by
  have hi := separable_nat_deg_lt_lem_2 (x := x) hy
  have h1 : (minpoly k⟮x⟯ y).natDegree ≠ 1 := fun h => artin_galois_prop_of_separable_nat_deg_lem hx hG hd hy (by
    obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h
    rw [← hc]
    exact c.2)
  have h0 := minpoly.natDegree_pos hi
  have hq := monic_X_pow_sub_C (algebraMap k[X] k⟮x⟯ G) two_ne_zero
  have hle : (minpoly k⟮x⟯ y).natDegree ≤ 2 := by
    calc _ ≤ (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G)).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd _ _ (by
            simp [IntermediateField.algebraMap_apply, mvpoly_poly_eq_lem_24, hy])) hq.ne_zero
      _ = 2 := natDegree_X_pow_sub_C
  omega

theorem artin_galois_eq_lem_5068 {y : K} (h : adjoin k {x, y} = ⊤) : k⟮x⟯⟮y⟯ = ⊤ := by
  have := adjoin_simple_adjoin_simple (F := k) (α := x) y
  rw [h] at this
  exact IntermediateField.restrictScalars_eq_top_iff.mp this

theorem finrank_matrix_eq_lem (hx : Transcendental k x) {G : k[X]} (hG : G.Separable)
    (hd : 0 < G.natDegree) {y : K} (hy : y ^ 2 = aeval x G) (h : adjoin k {x, y} = ⊤) :
    finrank k⟮x⟯ K = 2 := by
  rw [← IntermediateField.finrank_top', ← artin_galois_eq_lem_5068 h,
    IntermediateField.adjoin.finrank (separable_nat_deg_lt_lem_2 hy), nat_deg_le_of_finrank_lem hx hG hd hy]

theorem artin_galois_eq_lem_4666 {G : k[X]} {y : K} (hy : y ^ 2 = aeval x G) (htop : k⟮x⟯⟮y⟯ = ⊤)
    (f : K) : ∃ a b : k⟮x⟯, f = a + b * y := by
  have hi := separable_nat_deg_lt_lem_2 (x := x) hy
  have hf : f ∈ (k⟮x⟯⟮y⟯).toSubalgebra := by rw [htop]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hf
  obtain ⟨P, rfl⟩ := hf
  have hq : (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have polynomial_rings_eq_lem_1442 : aeval y (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G)) = 0 := by
    simp [IntermediateField.algebraMap_apply, mvpoly_poly_eq_lem_24, hy]
  have IsPolyCoeffNatDegLePred6 : (P %ₘ (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G))).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt P hq (by
      intro h
      have h' := congrArg natDegree h
      rw [natDegree_X_pow_sub_C, natDegree_one] at h'
      omega)
    rw [natDegree_X_pow_sub_C] at this
    omega
  refine ⟨(P %ₘ (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G))).coeff 0,
    (P %ₘ (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G))).coeff 1, ?_⟩
  change aeval y P = _
  conv_lhs => rw [← aeval_modByMonic_eq_self_of_root polynomial_rings_eq_lem_1442, eq_X_add_C_of_natDegree_le_one IsPolyCoeffNatDegLePred6]
  simp [IntermediateField.algebraMap_apply, add_comm]

theorem mvpoly_poly_val_le_lem (hx : Transcendental k x) {G : k[X]} (hG : G.Separable) (hd : 0 < G.natDegree)
    {y : K} (hy : y ^ 2 = aeval x G) (p q : k[X]) (h : aeval x p + aeval x q * y = 0) :
    p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq
    have hq' : aeval x q ≠ 0 := fun h0 => hq (transcendental_iff.mp hx q h0)
    apply artin_galois_prop_of_separable_nat_deg_lem hx hG hd hy
    have hy' : y = -aeval x p / aeval x q := by
      rw [eq_div_iff hq']
      linear_combination h
    rw [hy']
    exact div_mem (neg_mem (artin_galois_mem_of_mvpoly_poly_lem_90 p)) (artin_galois_mem_of_mvpoly_poly_lem_90 q)
  subst hq
  exact ⟨transcendental_iff.mp hx p (by simpa using h), rfl⟩

theorem core_arithmetic_ne_zero_lem_692 (hx : Transcendental k x) {y : K} (f : K)
    (hrep : ∃ a b : k⟮x⟯, f = a + b * y) :
    ∃ p q s : k[X], s ≠ 0 ∧ f * aeval x s = aeval x p + aeval x q * y := by
  have := artin_galois_mem_lem_4 hx
  obtain ⟨a, b, rfl⟩ := hrep
  obtain ⟨r1, s1, hs1, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) a
  obtain ⟨r2, s2, det_eq_lem_132, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) b
  have h1 : s1 ≠ 0 := nonZeroDivisors.ne_zero hs1
  have h2 : s2 ≠ 0 := nonZeroDivisors.ne_zero det_eq_lem_132
  have e1 : aeval x s1 ≠ 0 := fun h => h1 (transcendental_iff.mp hx _ h)
  have e2 : aeval x s2 ≠ 0 := fun h => h2 (transcendental_iff.mp hx _ h)
  refine ⟨r1 * s2, r2 * s1, s1 * s2, mul_ne_zero h1 h2, ?_⟩
  simp only [IntermediateField.coe_div, mvpoly_poly_eq_lem_24, map_mul]
  field_simp

theorem artin_galois_eq_of_separable_nat_deg_lem [Algebra k[X] K] [IsScalarTower k[X] k⟮x⟯ K] (hx : Transcendental k x)
    (h2 : (2 : k) ≠ 0) {G : k[X]} (hG : G.Separable) (hd : 0 < G.natDegree) {y : K}
    (hy : y ^ 2 = aeval x G) (htop : k⟮x⟯⟮y⟯ = ⊤) (f : K) (hf : IsIntegral k[X] f) :
    ∃ p q : k[X], f = aeval x p + aeval x q * y := by
  have := artin_galois_mem_lem_4 hx
  obtain ⟨a, b, rfl⟩ := artin_galois_eq_lem_4666 hy htop f
  by_cases hb : b = 0
  · subst hb
    have ha : IsIntegral k[X] a :=
      (isIntegral_algebraMap_iff (A := k⟮x⟯) (B := K)).mp (by simpa using hf)
    obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha
    exact ⟨p, 0, by simp [mvpoly_poly_eq_lem_24]⟩
  have h_step_hyp_50392 : (b : K) ≠ 0 := by exact_mod_cast hb
  have h_step_hyp_21130 : ((algebraMap k[X] k⟮x⟯ G : k⟮x⟯) : K) = aeval x G := mvpoly_poly_eq_lem_24 G
  have h_eq_hyp_5318 : (X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2 * algebraMap k[X] k⟮x⟯ G)).Monic := by
    monicity!
  have h_step_hyp_19510 : (X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2 * algebraMap k[X] k⟮x⟯ G)).natDegree
      = 2 := by
    compute_degree!
  have hQf : aeval ((a : K) + b * y)
      (X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2 * algebraMap k[X] k⟮x⟯ G)) = 0 := by
    have h_step_hyp_60864 : ((2 : k⟮x⟯) : K) = 2 := map_ofNat (algebraMap k⟮x⟯ K) 2
    have hsub : ∀ u v : k⟮x⟯, ((u - v : k⟮x⟯) : K) = u - v := map_sub (algebraMap k⟮x⟯ K)
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      IntermediateField.algebraMap_apply, h_step_hyp_21130, h_step_hyp_60864]
    linear_combination (b : K) ^ 2 * hy
  have hfi : IsIntegral k⟮x⟯ ((a : K) + b * y) := ⟨_, h_eq_hyp_5318, hQf⟩
  have artin_galois_exists_of_submodule_matrix_lem : minpoly k⟮x⟯ ((a : K) + b * y)
      = X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2 * algebraMap k[X] k⟮x⟯ G) := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hfi) h_eq_hyp_5318
      (minpoly.dvd _ _ hQf) ?_).symm
    rw [h_step_hyp_19510]
    have h0 := minpoly.natDegree_pos hfi
    have h1 : (minpoly k⟮x⟯ ((a : K) + b * y)).natDegree ≠ 1 := by
      intro h
      obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h
      apply artin_galois_prop_of_separable_nat_deg_lem hx hG hd hy
      have hy' : y = (((c - a) / b : k⟮x⟯) : K) := by
        have hsub : ((c - a : k⟮x⟯) : K) = c - a := map_sub (algebraMap k⟮x⟯ K) c a
        rw [IntermediateField.algebraMap_apply] at hc
        rw [IntermediateField.coe_div, hsub, eq_div_iff h_step_hyp_50392, hc]
        ring
      rw [hy']
      exact SetLike.coe_mem _
    omega
  have mvpoly_poly_coeff_eq_lem_106 := minpoly.isIntegrallyClosed_eq_field_fractions' k⟮x⟯ hf
  rw [artin_galois_exists_of_submodule_matrix_lem] at mvpoly_poly_coeff_eq_lem_106
  have c1 := congrArg (fun P => P.coeff 1) mvpoly_poly_coeff_eq_lem_106
  have c0 := congrArg (fun P => P.coeff 0) mvpoly_poly_coeff_eq_lem_106
  simp only [coeff_map, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C] at c1 c0
  norm_num at c1 c0
  generalize minpoly k[X] ((a : K) + b * y) = m at c1 c0
  have h_ne_zero_hyp_1294 : (2 : k⟮x⟯) ≠ 0 := by
    have := (algebraMap k k⟮x⟯).injective.ne h2
    rwa [map_ofNat, map_zero] at this
  have ha : algebraMap k[X] k⟮x⟯ (C (-(2 : k)⁻¹) * m.coeff 1) = a := by
    rw [map_mul, ← c1, artin_galois_eq_lem_50, aeval_C, map_neg, map_inv₀, map_ofNat]
    field_simp
  have hbg : b ^ 2 * algebraMap k[X] k⟮x⟯ G
      = algebraMap k[X] k⟮x⟯ ((C (-(2 : k)⁻¹) * m.coeff 1) ^ 2 - m.coeff 0) := by
    rw [map_sub, map_pow, ha, ← c0]
    ring
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := k[X])
    (x := b * algebraMap k[X] k⟮x⟯ G) two_pos (by
      rw [show (b * algebraMap k[X] k⟮x⟯ G) ^ 2 = algebraMap k[X] k⟮x⟯
          (((C (-(2 : k)⁻¹) * m.coeff 1) ^ 2 - m.coeff 0) * G) by rw [map_mul, ← hbg]; ring]
      exact isIntegral_algebraMap)
  have polyCoeffSumDef_2 : c ^ 2 = ((C (-(2 : k)⁻¹) * m.coeff 1) ^ 2 - m.coeff 0) * G :=
    mvpoly_poly_inj_eq_lem hx (by rw [map_pow, hc, map_mul, ← hbg]; ring)
  obtain ⟨t, rfl⟩ : G ∣ c := (hG.squarefree.dvd_pow_iff_dvd two_ne_zero).mp
    ⟨_, by rw [polyCoeffSumDef_2, mul_comm]⟩
  have h_ne_zero_hyp_1506 : algebraMap k[X] k⟮x⟯ G ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap k[X] k⟮x⟯), (mvpoly_poly_inj_eq_lem hx).eq_iff]
    rintro rfl
    simp at hd
  have hbt : b = algebraMap k[X] k⟮x⟯ t := by
    rw [map_mul] at hc
    exact mul_right_cancel₀ h_ne_zero_hyp_1506 (by rw [← hc]; ring)
  refine ⟨C (-(2 : k)⁻¹) * m.coeff 1, t, ?_⟩
  rw [← mvpoly_poly_eq_lem_24, ← mvpoly_poly_eq_lem_24 t, ha, ← hbt]

end

end CoreArithmeticNs3106

theorem CoreArithmeticNs3106 : PolynomialRingsNs74 := by
  intro k K _ _ _ G x y h2 hG hd hxy
  obtain ⟨hx, hy, htop⟩ := hxy
  let _ : Algebra k[X] k⟮x⟯ := CoreArithmeticNs3106.artinGaloisDef_840 x
  let _ : Algebra k[X] K := (aeval x).toRingHom.toAlgebra
  have : IsScalarTower k[X] k⟮x⟯ K := IsScalarTower.of_algebraMap_eq fun p =>
    (CoreArithmeticNs3106.mvpoly_poly_eq_lem_24 p).symm
  have h_mem_hyp_2526 := CoreArithmeticNs3106.artin_galois_eq_lem_5068 htop
  refine ⟨CoreArithmeticNs3106.finrank_matrix_eq_lem hx hG hd hy htop, CoreArithmeticNs3106.mvpoly_poly_val_le_lem hx hG hd hy,
    fun f => ⟨CoreArithmeticNs3106.core_arithmetic_ne_zero_lem_692 hx f (CoreArithmeticNs3106.artin_galois_eq_lem_4666 hy h_mem_hyp_2526 f),
      ⟨fun hf => ?_, ?_⟩⟩⟩
  · have hinj : Function.Injective (aeval x : k[X] →ₐ[k] K) :=
      transcendental_iff_injective.mp hx
    let e : k[X] ≃ₐ[k] Algebra.adjoin k {x} := (AlgEquiv.ofInjective _ hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k x).symm)
    have he : ∀ a : Algebra.adjoin k {x}, aeval x (e.symm a) = (a : K) := fun a => by
      conv_rhs => rw [← e.apply_symm_apply a]
      rfl
    have hf' : IsIntegral k[X] f := IsIntegral.map_of_comp_eq e.symm.toAlgHom.toRingHom
      (RingHom.id K) (RingHom.ext fun a => he a) hf
    exact CoreArithmeticNs3106.artin_galois_eq_of_separable_nat_deg_lem hx h2 hG hd hy h_mem_hyp_2526 f hf'
  · rintro ⟨p, q, rfl⟩
    have hA : ∀ r : k[X], IsIntegral (Algebra.adjoin k {x}) (aeval x r) := fun r =>
      isIntegral_algebraMap (x := (⟨aeval x r, by apply Polynomial.aeval_mem_adjoin_singleton⟩ :
        Algebra.adjoin k {x}))
    have hyA : IsIntegral (Algebra.adjoin k {x}) y :=
      ⟨X ^ 2 - C ⟨aeval x G, by apply Polynomial.aeval_mem_adjoin_singleton⟩,
        monic_X_pow_sub_C _ two_ne_zero, by simp [hy]⟩
    exact (hA p).add ((hA q).mul hyA)

end Arithmetic2.MilnorWood.ArtinGaloisNs490
