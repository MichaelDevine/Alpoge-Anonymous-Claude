module

public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsFinite

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain KaehlerDifferential

private theorem sum_exists_lem_86 {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (S : Subring R) (β : R) (g : ℕ)
    (f : M [⋀^Fin g]→ₗ[R] N) (e : Fin g → M) (c : Fin g → Fin g → R)
    (hc : ∀ i j, c i j ∈ S) :
    ∃ a ∈ S, f (fun i => ∑ j, (β * c i j) • e j) = (β ^ g * a) • f e := by
  classical
  have key : ∀ r : Fin g → Fin g, ∃ a ∈ S,
      f (fun i => (β * c i (r i)) • e (r i)) = (β ^ g * a) • f e := by
    intro r
    have supp_deg_mem_lem := f.toMultilinearMap.map_smul_univ (fun i => β * c i (r i)) (fun i => e (r i))
    simp only [AlternatingMap.coe_multilinearMap] at supp_deg_mem_lem
    rw [supp_deg_mem_lem, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    by_cases hr : Function.Injective r
    · let σ : Equiv.Perm (Fin g) := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr)
      have he : (fun i => e (r i)) = e ∘ ⇑σ := rfl
      refine ⟨(∏ i, c i (r i)) * ((Equiv.Perm.sign σ : ℤ) : R),
        S.mul_mem (S.prod_mem fun i _ => hc _ _) (intCast_mem S _), ?_⟩
      rw [he, f.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul]
      congr 1
      ring
    · refine ⟨0, S.zero_mem, ?_⟩
      have coeff_ne_zero_of_val_lem : ¬ Function.Injective (fun i => e (r i)) := fun h => hr fun i j hij => h (by
        simp only [hij])
      rw [f.map_eq_zero_of_not_injective _ coeff_ne_zero_of_val_lem]
      simp
  choose a ha matrix_eq_lem_2288 using key
  refine ⟨∑ r, a r, S.sum_mem fun r _ => ha r, ?_⟩
  have hsum := f.toMultilinearMap.map_sum (fun i j => (β * c i j) • e j)
  simp only [AlternatingMap.coe_multilinearMap] at hsum
  rw [hsum]
  simp_rw [matrix_eq_lem_2288, Finset.mul_sum, Finset.sum_smul]


private theorem mvpoly_poly_val_eq_lem_16 {L' : Type} [Field L'] [NumberField L']
    (w' : HeightOneSpectrum (𝓞 L')) {g : ℕ} (r : MvPolynomial (Fin g) L') (hr : r ≠ 0) :
    ∃ c : L', c ≠ 0 ∧ (∀ m, w'.valuation L' (r.coeff m) ≤ w'.valuation L' c) ∧
      ∃ r' : MvPolynomial (Fin g) (w'.valuation L').valuationSubring,
        MvPolynomial.map (w'.valuation L').valuationSubring.subtype r' =
          MvPolynomial.C c⁻¹ * r ∧
        MvPolynomial.map (IsLocalRing.residue (w'.valuation L').valuationSubring) r' ≠ 0 := by
  classical
  set V := (w'.valuation L').valuationSubring
  obtain ⟨m0, hm0, hmax⟩ := r.support.exists_max_image (fun m => w'.valuation L' (r.coeff m))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hr))
  set c := r.coeff m0 with h_step_hyp_53444
  have hc : c ≠ 0 := MvPolynomial.mem_support_iff.1 hm0
  have hvc : 0 < w'.valuation L' c := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hc
  have hle : ∀ m, w'.valuation L' (r.coeff m) ≤ w'.valuation L' c := by
    intro m
    by_cases hm : m ∈ r.support
    · exact hmax m hm
    · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]; exact zero_le
  refine ⟨c, hc, hle, ?_⟩
  have hmem : MvPolynomial.C c⁻¹ * r ∈ Set.range (MvPolynomial.map V.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, hm⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨c⁻¹ * r.coeff m, (Valuation.mem_valuationSubring_iff _ _).2 ?_⟩, ?_⟩
    · rw [map_mul, map_inv₀]
      exact (inv_mul_le_one₀ hvc).2 (hle m)
    · show c⁻¹ * r.coeff m = a
      rw [hm, MvPolynomial.coeff_C_mul]
  obtain ⟨r', hr'⟩ := hmem
  refine ⟨r', hr', fun h0 => ?_⟩
  have h1 : r'.coeff m0 = 1 := by
    apply Subtype.ext
    have := congrArg (fun q => q.coeff m0) hr'
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← h_step_hyp_53444, inv_mul_cancel₀ hc] at this
    simpa using this
  have := congrArg (fun q => q.coeff m0) h0
  rw [MvPolynomial.coeff_map, h1, map_one] at this
  simp at this

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_100 (L' K' : Type) [Field L'] [NumberField L']
    [Field K'] [Algebra L' K'] {g : ℕ} (x : Fin g → K') (hx : IsTranscendenceBasis L' x)
    (w' : HeightOneSpectrum (𝓞 L')) :
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ P : MvPolynomial (Fin g) L',
        MvPolynomial.aeval x P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1) ∧
      ∀ f ∈ IntermediateField.adjoin L' (Set.range x), f ≠ 0 → ∃ c : L', c ≠ 0 ∧
        f / algebraMap L' K' c ∈ O ∧ algebraMap L' K' c / f ∈ O := by
  classical
  set V := (w'.valuation L').valuationSubring with hV
  let φ : MvPolynomial (Fin g) V →+* K' :=
    (MvPolynomial.aeval x).toRingHom.comp (MvPolynomial.map V.subtype)
  have hφ : ∀ p, φ p = MvPolynomial.aeval x (MvPolynomial.map V.subtype p) := fun p => rfl
  have hai : Function.Injective (MvPolynomial.aeval x : MvPolynomial (Fin g) L' →ₐ[L'] K') := hx.1
  have h_inj_hyp_330 : Function.Injective φ :=
    hai.comp (MvPolynomial.map_injective _ Subtype.val_injective)
  let A : Subring K' := φ.range
  let e : MvPolynomial (Fin g) V ≃+* A := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h => h_inj_hyp_330 (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  let Q : Ideal (MvPolynomial (Fin g) V) := RingHom.ker (MvPolynomial.map (IsLocalRing.residue V))
  have hQ : Q.IsPrime := RingHom.ker_isPrime _
  let P : Ideal A := Q.comap (e.symm : A →+* MvPolynomial (Fin g) V)
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have h_step_hyp_8946 : ∀ p, (⟨φ p, φ.mem_range_self p⟩ : A) ∈ P ↔ p ∈ Q := by
    intro p
    have : (⟨φ p, φ.mem_range_self p⟩ : A) = e p := rfl
    rw [this]
    simp [P]
  obtain ⟨B, hle, hloc⟩ := (LocalSubring.ofPrime A P).exists_le_valuationSubring
  have hAB : ∀ a : A, (a : K') ∈ B := fun a => hle (LocalSubring.le_ofPrime A P a.2)
  have h_step_hyp_58870 : ∀ a : A, a ∉ P → (a : K')⁻¹ ∈ B := by
    intro a ha
    have hu : IsUnit (algebraMap A (LocalSubring.ofPrime A P).toSubring a) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ P a).2 ha
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hu
    have hz' : (a : K') * (z : K') = 1 := congrArg Subtype.val hz
    rw [← eq_inv_of_mul_eq_one_right hz']
    exact hle z.2
  have h_step_hyp_61322 : ∀ a : A, a ∈ P → (a : K') ≠ 0 → (a : K')⁻¹ ∉ B := by
    intro a ha ha0 hinv
    have hu : IsUnit (Subring.inclusion hle
        (algebraMap A (LocalSubring.ofPrime A P).toSubring a)) :=
      isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
    have hu' := isUnit_of_map_unit (Subring.inclusion hle) _ hu
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ P a).1 hu') ha
  have h_step_hyp_47476 : ∀ v : V, φ (MvPolynomial.C v) = algebraMap L' K' v := by
    intro v
    rw [hφ, MvPolynomial.map_C, MvPolynomial.aeval_C]
    rfl
  have hL : ∀ c : L', algebraMap L' K' c ∈ B ↔ w'.valuation L' c ≤ 1 := by
    intro c
    constructor
    · intro hc
      by_contra hgt
      rw [not_le] at hgt
      have hc0 : c ≠ 0 := by
        rintro rfl; simp at hgt
      have hd : w'.valuation L' c⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ hgt.le
      let d : V := ⟨c⁻¹, hd⟩
      have h_step_hyp_3190 : MvPolynomial.C d ∈ Q := by
        show MvPolynomial.map (IsLocalRing.residue V) (MvPolynomial.C d) = 0
        rw [MvPolynomial.map_C, (IsLocalRing.residue_eq_zero_iff _).2, map_zero]
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hdu
        obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hdu
        have hy' : c⁻¹ * (y : L') = 1 := congrArg Subtype.val hy
        have hyc : (y : L') = c := by
          rw [← inv_inv c]; exact eq_inv_of_mul_eq_one_right hy'
        have := (Valuation.mem_valuationSubring_iff _ _).1 y.2
        rw [hyc] at this
        exact absurd this (not_le.2 hgt)
      have ha := (h_step_hyp_8946 _).2 h_step_hyp_3190
      have zmodDef_48 : ((⟨φ (MvPolynomial.C d), φ.mem_range_self _⟩ : A) : K') = algebraMap L' K' c⁻¹ :=
        h_step_hyp_47476 d
      refine h_step_hyp_61322 _ ha ?_ ?_
      · rw [zmodDef_48]; exact (map_ne_zero _).2 (inv_ne_zero hc0)
      · rw [zmodDef_48, map_inv₀, inv_inv]; exact hc
    · intro hc
      have h3 : algebraMap L' K' c =
          ((⟨φ (MvPolynomial.C ⟨c, hc⟩), φ.mem_range_self _⟩ : A) : K') := (h_step_hyp_47476 ⟨c, hc⟩).symm
      rw [h3]
      exact hAB _
  have hsplit : ∀ r : MvPolynomial (Fin g) L', r ≠ 0 → ∃ c : L', c ≠ 0 ∧
      (∀ m, w'.valuation L' (r.coeff m) ≤ w'.valuation L' c) ∧ ∃ r' : MvPolynomial (Fin g) V,
        r' ∉ Q ∧ φ r' ≠ 0 ∧ MvPolynomial.aeval x r = algebraMap L' K' c * φ r' := by
    intro r hr
    obtain ⟨c, hc, abs_eq_lem_1044, r', h_lt_hyp_86, h_le_hyp_4118⟩ := mvpoly_poly_val_eq_lem_16 w' r hr
    have h_ne_zero_hyp_844 : r' ≠ 0 := by rintro rfl; simp at h_le_hyp_4118
    refine ⟨c, hc, abs_eq_lem_1044, r', h_le_hyp_4118, fun h => h_ne_zero_hyp_844 (h_inj_hyp_330 (h.trans (map_zero φ).symm)), ?_⟩
    rw [hφ, h_lt_hyp_86, map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc,
      map_one, one_mul]
  refine ⟨B, hL, fun p => ⟨fun hp d => ?_, fun hp => ?_⟩, fun f hf core_arithmetic_eq_zero_lem_46 => ?_⟩
  · by_cases hp0 : p = 0
    · simp [hp0]
    obtain ⟨c, hc, abs_eq_lem_1044, r', h_step_hyp_59304, h_ne_zero_hyp_844, hpr⟩ := hsplit p hp0
    refine (abs_eq_lem_1044 d).trans ((hL c).1 ?_)
    have hinv := h_step_hyp_58870 ⟨φ r', φ.mem_range_self _⟩ (by rwa [h_step_hyp_8946])
    have : algebraMap L' K' c = MvPolynomial.aeval x p * (φ r')⁻¹ := by
      rw [hpr, mul_assoc, mul_inv_cancel₀ h_ne_zero_hyp_844, mul_one]
    rw [this]
    exact mul_mem hp hinv
  · have hmem : p ∈ Set.range (MvPolynomial.map V.subtype) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro a ha
      obtain ⟨m, -, hm⟩ := MvPolynomial.mem_coeffs_iff.1 ha
      exact ⟨⟨p.coeff m, (Valuation.mem_valuationSubring_iff _ _).2 (hp m)⟩, hm.symm⟩
    obtain ⟨q, rfl⟩ := hmem
    exact hAB ⟨φ q, φ.mem_range_self q⟩
  · obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff L' x f).1 hf
    have hr0 : r ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_zero_lem_46
    have hs0 : s ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_zero_lem_46
    obtain ⟨cr, h_step_hyp_41694, -, r', h_step_hyp_59304, h_ne_zero_hyp_844, h_eq_hyp_2206⟩ := hsplit r hr0
    obtain ⟨cs, hcs, -, s', h_step_hyp_37336, h_mvpoly_poly_ne_zero_hyp_22, hss⟩ := hsplit s hs0
    have h_eq_hyp_1376 := hAB ⟨φ r', φ.mem_range_self _⟩
    have h_mem_hyp_2338 := hAB ⟨φ s', φ.mem_range_self _⟩
    have h_eq_hyp_7722 := h_step_hyp_58870 ⟨φ r', φ.mem_range_self _⟩ (by rwa [h_step_hyp_8946])
    have h_mvpoly_poly_mem_hyp_10 := h_step_hyp_58870 ⟨φ s', φ.mem_range_self _⟩ (by rwa [h_step_hyp_8946])
    have h_ne_zero_hyp_1406 : algebraMap L' K' cr ≠ 0 := (map_ne_zero _).2 h_step_hyp_41694
    have hcs' : algebraMap L' K' cs ≠ 0 := (map_ne_zero _).2 hcs
    refine ⟨cr / cs, div_ne_zero h_step_hyp_41694 hcs, ?_, ?_⟩
    · have : MvPolynomial.aeval x r / MvPolynomial.aeval x s / algebraMap L' K' (cr / cs) =
          φ r' * (φ s')⁻¹ := by
        rw [h_eq_hyp_2206, hss, map_div₀]; field_simp
      rw [this]; exact mul_mem h_eq_hyp_1376 h_mvpoly_poly_mem_hyp_10
    · have : algebraMap L' K' (cr / cs) / (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
          φ s' * (φ r')⁻¹ := by
        rw [h_eq_hyp_2206, hss, map_div₀]; field_simp
      rw [this]; exact mul_mem h_mem_hyp_2338 h_eq_hyp_7722

private theorem val_le_of_prime_spectrum_lem_52 {L' : Type} [Field L'] [NumberField L']
    (w' : HeightOneSpectrum (𝓞 L')) (t : L') (matrix_linear_exists_lem_1318 : t ≠ 0) (ht : w'.valuation L' t < 1)
    (c : L') : ∃ k : ℕ, w'.valuation L' (t ^ k * c) ≤ 1 := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  have hvt : w'.valuation L' t ≠ 0 := (Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318
  have hvc : w'.valuation L' c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 hvt
  obtain ⟨b, hb⟩ := WithZero.ne_zero_iff_exists.1 hvc
  refine ⟨(Multiplicative.toAdd b).toNat, ?_⟩
  have polynomial_rings_lt_lem_106 : a < 1 := by
    rw [← ha] at ht
    exact_mod_cast ht
  rw [map_mul, map_pow, ← ha, ← hb, ← WithZero.coe_pow, ← WithZero.coe_mul, ← WithZero.coe_one,
    WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_mul, toAdd_pow, toAdd_one, nsmul_eq_mul]
  have hA : Multiplicative.toAdd a < 0 := by
    rw [← toAdd_one]
    exact Multiplicative.toAdd_lt.2 polynomial_rings_lt_lem_106
  have hB := Int.self_le_toNat (Multiplicative.toAdd b)
  nlinarith

private theorem polynomial_rings_mem_lem_332 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (F : IntermediateField L' K') [Algebra.IsAlgebraic F K'] (s : K')
    (hF : ∀ f ∈ F, ∃ k : ℕ, s ^ k * f ∈ O) (hs : s ∈ O) (a : K') :
    ∃ k : ℕ, s ^ k * a ∈ O := by
  classical
  set p := minpoly F a with h_step_hyp_13888
  have matrix_linear_eq_lem_7668 : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral a)
  choose kf hkf using fun i => hF _ (p.coeff i).2
  set k := ∑ i ∈ Finset.range (p.natDegree + 1), kf i with h_step_hyp_5224
  have hmono : ∀ i ≤ p.natDegree, ∀ m, k ≤ m → s ^ m * ((p.coeff i : F) : K') ∈ O := by
    intro i hi m hm
    have hle : kf i ≤ m := le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le (kf j))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) hm
    have : s ^ m * ((p.coeff i : F) : K') = s ^ (m - kf i) * (s ^ kf i * ((p.coeff i : F) : K')) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [this]
    exact mul_mem (pow_mem hs _) (hkf i)
  set p' := (p.map (algebraMap F K')).scaleRoots (s ^ k) with h_step_hyp_38516
  have log_height_abs_le_lem : (p.map (algebraMap F K')).natDegree = p.natDegree := matrix_linear_eq_lem_7668.natDegree_map _
  have h_step_hyp_10280 : p'.Monic := (Polynomial.monic_scaleRoots_iff _).2 (matrix_linear_eq_lem_7668.map _)
  have h_coeff_mem_hyp : ∀ i, p'.coeff i ∈ O := by
    intro i
    rw [h_step_hyp_38516, Polynomial.coeff_scaleRoots, Polynomial.coeff_map, log_height_abs_le_lem]
    rcases lt_trichotomy i p.natDegree with hi | hi | hi
    · have hm : k ≤ k * (p.natDegree - i) :=
        Nat.le_mul_of_pos_right k (Nat.sub_pos_of_lt hi)
      rw [← pow_mul, mul_comm]
      exact hmono i hi.le _ hm
    · subst hi
      rw [Nat.sub_self, pow_zero, mul_one, ← Polynomial.leadingCoeff, matrix_linear_eq_lem_7668.leadingCoeff]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi]
      simp
  have hlift : p' ∈ Polynomial.lifts (algebraMap O K') :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, h_coeff_mem_hyp i⟩, rfl⟩
  obtain ⟨q, h_step_hyp_9986, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_step_hyp_10280
  have hint : IsIntegral O (s ^ k * a) := by
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.eval_map, h_step_hyp_9986, h_step_hyp_38516, Polynomial.scaleRoots_eval_mul,
      Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval, mul_zero]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨k, hy ▸ y.2⟩

private theorem val_exists_of_sum_lem_6 {K : Type*} [Field K]
    (O : ValuationSubring K) {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → K)
    (hsum : ∑ i, a i = 0) (coeff_ne_zero_of_val_lem : ∃ i, a i ≠ 0) :
    ∃ i j, i ≠ j ∧ a i ≠ 0 ∧ O.valuation (a i) = O.valuation (a j) := by
  obtain ⟨core_arithmetic_le_lem_4728, hi1⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (a i))
    ⟨core_arithmetic_le_lem_4728, Finset.mem_univ _⟩
  have hpos : O.valuation (a i0) ≠ 0 := by
    intro h
    have h1 := matrix_linear_eq_zero_lem_1390 core_arithmetic_le_lem_4728 (Finset.mem_univ _)
    rw [h, le_zero_iff, Valuation.zero_iff] at h1
    exact hi1 h1
  have ha0 : a i0 ≠ 0 := fun h => hpos (by simp [h])
  by_contra hcon
  push Not at hcon
  have hlt : ∀ j ∈ Finset.univ.erase i0, O.valuation (a j) < O.valuation (a i0) := fun j hj =>
    lt_of_le_of_ne (matrix_linear_eq_zero_lem_1390 j (Finset.mem_univ _))
      (fun h => hcon i0 j (Finset.ne_of_mem_erase hj).symm ha0 h.symm)
  have h_prod_mem_hyp_4 : ∑ j ∈ Finset.univ.erase i0, a j = -a i0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum
    linear_combination hsum
  have h := Valuation.map_sum_lt O.valuation hpos hlt
  rw [h_prod_mem_hyp_4, Valuation.map_neg] at h
  exact lt_irrefl _ h

private theorem polynomial_rings_mem_of_val_lem_6 {K : Type*} [Field K]
    (O : ValuationSubring K) {u p q : K} (hu : u ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) {n i j : ℕ}
    (hij : i < j) (hjn : j ≤ n) (core_arithmetic_eq_lem_15176 : O.valuation (p * u ^ i) = O.valuation (q * u ^ j)) :
    u ^ n.factorial / (p / q) ^ (n.factorial / (j - i)) ∈ O ∧
      (p / q) ^ (n.factorial / (j - i)) / u ^ n.factorial ∈ O := by
  have hk : 0 < j - i := Nat.sub_pos_of_lt hij
  have h_le_hyp_13218 : j - i ∣ n.factorial := Nat.dvd_factorial hk (by omega)
  have hui : O.valuation (u ^ i) ≠ 0 := by simp [hu]
  have polynomial_rings_eq_lem_1442 : O.valuation q ≠ 0 := by simp [hq]
  have h_step_hyp_11634 : O.valuation (u ^ (j - i)) = O.valuation (p / q) := by
    have hj : u ^ j = u ^ i * u ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [map_mul, map_mul, hj, map_mul] at core_arithmetic_eq_lem_15176
    rw [map_div₀, eq_div_iff polynomial_rings_eq_lem_1442]
    refine mul_right_cancel₀ hui ?_
    rw [core_arithmetic_eq_lem_15176]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hN : u ^ n.factorial = (u ^ (j - i)) ^ (n.factorial / (j - i)) := by
    rw [← pow_mul, Nat.mul_div_cancel' h_le_hyp_13218]
  have h_val_hyp_16 : O.valuation (u ^ n.factorial) = O.valuation ((p / q) ^ (n.factorial / (j - i))) := by
    rw [hN, map_pow, h_step_hyp_11634, ← map_pow]
  have core_arithmetic_eq_zero_lem_46 : O.valuation ((p / q) ^ (n.factorial / (j - i))) ≠ 0 := by simp [hp, hq]
  constructor
  · rw [← ValuationSubring.valuation_le_one_iff, map_div₀, h_val_hyp_16, div_self core_arithmetic_eq_zero_lem_46]
  · rw [← ValuationSubring.valuation_le_one_iff, map_div₀, h_val_hyp_16, div_self core_arithmetic_eq_zero_lem_46]

private theorem finrank_exists_lem_60 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (F : IntermediateField L' K') [FiniteDimensional F K'] (u : K')
    (hu : u ≠ 0) : ∃ f ∈ F, f ≠ 0 ∧ u ^ (Module.finrank F K').factorial / f ∈ O ∧
      f / u ^ (Module.finrank F K').factorial ∈ O := by
  classical
  set n := Module.finrank F K'
  have h_lin_indep_not_hyp : ¬ LinearIndependent F (fun i : Fin (n + 1) => u ^ (i : ℕ)) := by
    intro h
    have := h.fintype_card_le_finrank
    simp [n] at this
  obtain ⟨c, hc, core_arithmetic_le_lem_4728, hi1⟩ := Fintype.not_linearIndependent_iff.1 h_lin_indep_not_hyp
  set a : Fin (n + 1) → K' := fun i => (c i : K') * u ^ (i : ℕ) with ha
  have hsum : ∑ i, a i = 0 := by
    simpa [a, Algebra.smul_def] using hc
  have hc0 : ∀ i, a i ≠ 0 → (c i : K') ≠ 0 := fun i h h0 => h (by simp [a, h0])
  have coeff_ne_zero_of_val_lem : ∃ i, a i ≠ 0 :=
    ⟨core_arithmetic_le_lem_4728, mul_ne_zero (by exact_mod_cast hi1) (pow_ne_zero _ hu)⟩
  obtain ⟨i, j, hij, hai, core_arithmetic_eq_lem_15176⟩ := val_exists_of_sum_lem_6 O a hsum coeff_ne_zero_of_val_lem
  have haj : a j ≠ 0 := by
    intro h
    rw [h, map_zero, Valuation.zero_iff] at core_arithmetic_eq_lem_15176
    exact hai core_arithmetic_eq_lem_15176
  have hci := hc0 i hai
  have hcj := hc0 j haj
  have hlt : (i : ℕ) < j ∨ (j : ℕ) < i := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hlt with h | h
  · refine ⟨((c i : K') / c j) ^ (n.factorial / ((j : ℕ) - i)),
      pow_mem (F.div_mem (c i).2 (c j).2) _, pow_ne_zero _ (div_ne_zero hci hcj), ?_⟩
    exact polynomial_rings_mem_of_val_lem_6 O hu hci hcj h (Nat.lt_succ_iff.1 j.2) core_arithmetic_eq_lem_15176
  · refine ⟨((c j : K') / c i) ^ (n.factorial / ((i : ℕ) - j)),
      pow_mem (F.div_mem (c j).2 (c i).2) _, pow_ne_zero _ (div_ne_zero hcj hci), ?_⟩
    exact polynomial_rings_mem_of_val_lem_6 O hu hcj hci h (Nat.lt_succ_iff.1 i.2) core_arithmetic_eq_lem_15176.symm


private theorem polynomial_rings_prop_of_prime_spectrum_val_lem_6 (L' K' : Type) [Field L'] [NumberField L'] [Field K']
    [Algebra L' K'] (g : ℕ) (x : Fin g → K') (hx : IsTranscendenceBasis L' x)
    (hfg : (⊤ : IntermediateField L' K').FG) (w' : HeightOneSpectrum (𝓞 L')) (t : L')
    (matrix_linear_exists_lem_1318 : t ≠ 0) (ht : w'.valuation L' t < 1) :
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ a : K', ∃ k : ℕ, algebraMap L' K' (t ^ k) * a ∈ O) ∧
      ∃ β : K', β ≠ 0 ∧ ∀ u : K'ˣ, ∃ c : Fin g → K', (∀ j, c j ∈ O) ∧
        (u : K')⁻¹ • D L' K' (u : K') = ∑ j, (β * c j) • D L' K' (x j) := by
  classical
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have hfin := polynomial_rings_finite_lem_6 L' K' x hx hfg
  set F := IntermediateField.adjoin L' (Set.range x) with h_step_hyp_33128
  have : Algebra.IsAlgebraic F K' := Algebra.IsAlgebraic.of_finite F K'
  obtain ⟨O, h1, h_step_hyp_43754, hunit⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_100 L' K' x hx w'
  have h_exists_hyp_420 : ∀ f ∈ F, ∃ k : ℕ, algebraMap L' K' t ^ k * f ∈ O := by
    intro f hf
    by_cases h0 : f = 0
    · exact ⟨0, by simp [h0]⟩
    obtain ⟨c, hc0, hc1, -⟩ := hunit f hf h0
    obtain ⟨k, hk⟩ := val_le_of_prime_spectrum_lem_52 w' t matrix_linear_exists_lem_1318 ht c
    refine ⟨k, ?_⟩
    have h_le_hyp_10988 : algebraMap L' K' c ≠ 0 := (map_ne_zero _).2 hc0
    have : algebraMap L' K' t ^ k * f =
        algebraMap L' K' (t ^ k * c) * (f / algebraMap L' K' c) := by
      rw [map_mul, map_pow]
      field_simp
    rw [this]
    exact mul_mem ((h1 _).2 hk) hc1
  have h_mem_hyp_2992 : algebraMap L' K' t ∈ O := (h1 t).2 ht.le
  refine ⟨O, h1, fun a => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := polynomial_rings_mem_lem_332 O F _ h_exists_hyp_420 h_mem_hyp_2992 a
    exact ⟨k, by rwa [map_pow]⟩
  obtain ⟨β, hβ, hD⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_518 L' K' g x hx hfg w' O h_step_hyp_43754 hunit
  set N := (Module.finrank F K').factorial with h_step_hyp_57466
  have hN : (N : K') ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  refine ⟨β / N, div_ne_zero hβ hN, fun u => ?_⟩
  obtain ⟨f, h_mem_hyp_1680, core_arithmetic_eq_zero_lem_46, hu1, hu2⟩ := finrank_exists_lem_60 O F (u : K') u.ne_zero
  obtain ⟨c, hc0, hc1, norm_le_lem_26⟩ := hunit f h_mem_hyp_1680 core_arithmetic_eq_zero_lem_46
  have h_le_hyp_10988 : algebraMap L' K' c ≠ 0 := (map_ne_zero _).2 hc0
  have hu0 : (u : K') ≠ 0 := u.ne_zero
  have h_step_hyp_32366 : (u : K') ^ N ≠ 0 := pow_ne_zero _ hu0
  set w := (u : K') ^ N / algebraMap L' K' c with h_step_hyp_24272
  have hw0 : w ≠ 0 := div_ne_zero h_step_hyp_32366 h_le_hyp_10988
  have hw : w ∈ O := by
    have : w = (u : K') ^ N / f * (f / algebraMap L' K' c) := by
      rw [h_step_hyp_24272]; field_simp
    rw [this]; exact mul_mem hu1 hc1
  have h_mem_hyp_4074 : w⁻¹ ∈ O := by
    have : w⁻¹ = f / (u : K') ^ N * (algebraMap L' K' c / f) := by
      rw [h_step_hyp_24272]; field_simp
    rw [this]; exact mul_mem hu2 norm_le_lem_26
  obtain ⟨val_lt_lem_128, hcj, h_le_hyp_2874⟩ := hD w hw
  refine ⟨fun j => w⁻¹ * val_lt_lem_128 j, fun j => mul_mem h_mem_hyp_4074 (hcj j), ?_⟩
  have deriv_coeff_nat_deg_le_lem_6 : D L' K' ((u : K') ^ N) = ((N : K') * (u : K') ^ (N - 1)) • D L' K' (u : K') := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K', smul_smul]
  have mvpoly_poly_tot_deg_le_lem_206 : (u : K') ^ N = algebraMap L' K' c * w := by
    rw [h_step_hyp_24272]; field_simp
  have h_step_hyp_8318 : D L' K' ((u : K') ^ N) = algebraMap L' K' c • D L' K' w := by
    rw [mvpoly_poly_tot_deg_le_lem_206, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  have hsplit : (u : K') ^ N = (u : K') ^ (N - 1) * u := by
    rw [← pow_succ]; congr 1; omega
  have h_mem_hyp_3948 : (u : K')⁻¹ = ((N : K')⁻¹ * ((u : K') ^ N)⁻¹) * ((N : K') * (u : K') ^ (N - 1)) := by
    have h' : (u : K') ^ (N - 1) ≠ 0 := pow_ne_zero _ hu0
    rw [hsplit]; field_simp
  calc (u : K')⁻¹ • D L' K' (u : K')
      = ((N : K')⁻¹ * ((u : K') ^ N)⁻¹) • D L' K' ((u : K') ^ N) := by
        rw [deriv_coeff_nat_deg_le_lem_6, smul_smul, ← h_mem_hyp_3948]
    _ = ((N : K')⁻¹ * w⁻¹) • D L' K' w := by
        rw [h_step_hyp_8318, smul_smul, mvpoly_poly_tot_deg_le_lem_206]
        congr 1
        field_simp
    _ = ∑ j, (β / N * (w⁻¹ * val_lt_lem_128 j)) • D L' K' (x j) := by
        rw [h_le_hyp_2874, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
        congr 1
        field_simp
theorem polynomial_rings_eq_lem_2232 : IsPrimeSpectrumValIffPred2 := by
  intro L' K' _ _ _ _ g x hx hfg w' t matrix_linear_exists_lem_1318 ht
  obtain ⟨O, h1, h2, β, hβ, hdl⟩ := polynomial_rings_prop_of_prime_spectrum_val_lem_6 L' K' g x hx hfg w' t matrix_linear_exists_lem_1318 ht
  refine ⟨O, h1, h2, β ^ g, pow_ne_zero _ hβ, ?_⟩
  rintro c ω ⟨n, a, u, ha, rfl⟩
  choose cc hcc hdu using fun (m : Fin n) (i : Fin g) => hdl (u m i)
  have h_exists_hyp_166 : ∀ m, ∃ d ∈ O.toSubring,
      exteriorPower.ιMulti K' g (fun i => ((u m i : K')⁻¹) • D L' K' (u m i)) =
        (β ^ g * d) • exteriorPower.ιMulti K' g (fun j => D L' K' (x j)) := by
    intro m
    obtain ⟨d, hd, h⟩ := sum_exists_lem_86 O.toSubring β g (exteriorPower.ιMulti K' g)
      (fun j => D L' K' (x j)) (cc m) (fun i j => hcc m i j)
    refine ⟨d, hd, ?_⟩
    rw [← h]
    congr 1
    funext i
    exact hdu m i
  choose d hd h_deriv_hyp_20 using h_exists_hyp_166
  refine ⟨∑ m, a m * d m, O.toSubring.sum_mem fun m _ => O.toSubring.mul_mem (ha m) (hd m), ?_⟩
  simp_rw [h_deriv_hyp_20, smul_smul, ← Finset.sum_smul, smul_smul]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

end Arithmetic2.AbelianHeights
