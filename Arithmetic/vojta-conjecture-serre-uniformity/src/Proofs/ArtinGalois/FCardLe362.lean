module
public import Proofs.ArtinGalois.FMatrixMatrix14
public import Mathlib.FieldTheory.Minpoly.IsConjRoot

@[expose] public section

open Corollaries AbcStatement Real NumberField IsDedekindDomain Module
open scoped Classical

namespace AbelianHeightsNs304.F
noncomputable section

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

omit [NumberField L] in
theorem card_le_lem_362 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {γ : Γ} (s : Multiset L)
    (h : ∀ a ∈ s, v (a * (a - 1)) ≤ γ) : v (s.sum - (s.filter fun a => 1 ≤ v a).card) ≤ γ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    rw [map_mul] at h1
    by_cases ha : 1 ≤ v a
    · rw [Multiset.filter_cons_of_pos (p := fun a => 1 ≤ v a) _ ha, Multiset.sum_cons, Multiset.card_cons]
      convert v.map_add_le ((le_mul_of_one_le_left' ha).trans h1) h2 using 2
      push_cast
      ring
    · rw [Multiset.filter_cons_of_neg (p := fun a => 1 ≤ v a) _ ha, Multiset.sum_cons]
      rw [v.map_sub_swap, v.map_one_sub_of_lt (not_le.1 ha), mul_one] at h1
      convert v.map_add_le h1 h2 using 2
      ring

variable (K : Type) [Field K] [NumberField K] [Algebra K L]

theorem schemes_curves_eq_lem_2522 [IsGalois ℚ L] {k : ℕ} (hk : finrank ℚ K < matrixMatrixDef_14 w ^ k) :
    (multiplicity w.asIdeal (absDef_460 L K) : ℤ) ≤ k * primeSpectrumIdealPrimeSpectrumDef_10 w := by
  have := w.isMaximal
  have hl := ideal_prime_eq_lem_48 w
  set P := w.asIdeal.under (𝓞 K) with hP
  have coeff_ne_zero_of_val_lem : Ideal.span {(matrixMatrixDef_14 w : 𝓞 K) ^ k} ≠ ⊥ := by simp [hl.ne_zero]
  obtain ⟨a, Q, hQ, hQ'⟩ := split coeff_ne_zero_of_val_lem P
  obtain ⟨y, hy, x, hx, hxy⟩ := Ideal.isCoprime_iff_exists.1
    ((Ideal.isCoprime_iff_sup_eq.2 hQ).pow_left (m := a + 1))
  have hnd : ¬ P ^ a ∣ differentIdeal ℤ (𝓞 K) := by
    refine not_dvd_differentIdeal_of_intTrace_not_mem ℤ (p := Ideal.span {(matrixMatrixDef_14 w : ℤ) ^ k}) _ Q
      (by rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast, hQ']) x hx fun ht => ?_
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 ht
    have hxx : y * x ∈ Ideal.span {(matrixMatrixDef_14 w : 𝓞 K) ^ k} := by
      rw [hQ']
      exact Ideal.mul_mem_mul (Ideal.pow_le_pow_right (Nat.le_succ a) hy) hx
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hxx
    have hint : IsIntegral ℚ (algebraMap K L x) := Algebra.IsIntegral.isIntegral _
    have artin_galois_exists_of_submodule_matrix_lem : minpoly ℚ (algebraMap K L x) = minpoly ℚ (x : K) :=
      minpoly.algebraMap_eq (algebraMap K L).injective _
    have matrix_linear_mem_lem_1702 := trace_eq_sum_roots (K := ℚ) (F := L) (x := (x : K)) (artin_galois_exists_of_submodule_matrix_lem ▸ Normal.splits inferInstance _)
    have hxL : algebraMap K L x = algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) x) := rfl
    have hs := card_le_lem_362 (w.valuation L) (γ := w.valuation L (matrixMatrixDef_14 w : L) ^ k) ((minpoly ℚ (x : K)).aroots L)
      fun b hb => by
        rw [← artin_galois_exists_of_submodule_matrix_lem, ← isConjRoot_iff_mem_minpoly_aroots hint] at hb
        obtain ⟨σ, rfl⟩ := hb.symm.exists_algEquiv
        have e : σ (algebraMap K L x) * (σ (algebraMap K L x) - 1) =
            algebraMap (𝓞 L) L (σ • algebraMap (𝓞 K) (𝓞 L) (-u)) * (matrixMatrixDef_14 w : L) ^ k := by
          have e1 : x * (x - 1) = -u * (matrixMatrixDef_14 w : 𝓞 K) ^ k := by linear_combination hu + x * hxy
          have e2 := congrArg (fun t : 𝓞 K => σ (algebraMap K L (algebraMap (𝓞 K) K t))) e1
          simp only [map_mul, map_sub, map_one, map_pow, map_natCast] at e2
          exact e2
        rw [e, map_mul, map_pow]
        exact mul_le_of_le_one_left' (w.valuation_le_one _)
    set n := (((minpoly ℚ (x : K)).aroots L).filter fun a => 1 ≤ w.valuation L a).card with hn
    have core_arithmetic_le_lem_1142 : 0 < n := by
      refine Multiset.card_pos_iff_exists_mem.2 ⟨algebraMap K L x, Multiset.mem_filter.2 ⟨?_, ?_⟩⟩
      · rw [← artin_galois_exists_of_submodule_matrix_lem, ← isConjRoot_iff_mem_minpoly_aroots hint]
        exact rfl
      · rw [hxL, val_eq_lem w fun h => ?_]
        have h1 : y + x ∈ P := add_mem (Ideal.pow_le_self (Nat.succ_ne_zero a) hy) h
        rw [hxy] at h1
        exact Ideal.IsMaximal.ne_top inferInstance ((Ideal.eq_top_iff_one _).2 h1)
    have hn1 : n ≤ finrank ℚ (IntermediateField.adjoin ℚ {(x : K)}) := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
        ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
    have hr := finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ {(x : K)}) K
    have hr0 : 0 < finrank (IntermediateField.adjoin ℚ {(x : K)}) K := finrank_pos
    generalize finrank (IntermediateField.adjoin ℚ {(x : K)}) K = r at hr hr0 matrix_linear_mem_lem_1702
    have h1 := Algebra.algebraMap_intTrace (A := ℤ) (K := ℚ) (L := K) x
    rw [show algebraMap (𝓞 K) K x = (x : K) from rfl] at h1
    rw [← h1, ← hz, nsmul_eq_mul] at matrix_linear_mem_lem_1702
    simp only [map_mul, map_pow, map_natCast, eq_intCast, map_intCast] at matrix_linear_mem_lem_1702
    have h2 : matrixMatrixDef_14 w ^ k ∣ n * r := by
      refine artin_galois_dvd_of_val_lem w (by positivity) ?_
      have e : ((n * r : ℕ) : L) = z * (matrixMatrixDef_14 w : L) ^ k - r * (((minpoly ℚ (x : K)).aroots L).sum - n) := by
        push_cast
        linear_combination -matrix_linear_mem_lem_1702
      rw [e]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul]
      · rw [map_pow]
        exact mul_le_of_le_one_left' (by simpa using w.valuation_le_one (K := L) (z : 𝓞 L))
      · exact (mul_le_of_le_one_left' (by simpa using w.valuation_le_one (K := L) (r : 𝓞 L))).trans hs
    have h3 := Nat.le_of_dvd (by positivity) h2
    have h4 := Nat.mul_le_mul_right r hn1
    omega
  obtain ⟨c, R, hR, hR'⟩ := split (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K)) P
  have hca : c ≤ a := by
    by_contra h
    exact hnd ((pow_dvd_pow P (by omega)).trans ⟨R, hR'⟩)
  have h3 : differentIdeal ℤ (𝓞 K) ∣ Ideal.span {(matrixMatrixDef_14 w : 𝓞 K)} ^ k * R := by
    rw [hR', Ideal.span_singleton_pow, hQ']
    exact mul_dvd_mul_right ((pow_dvd_pow P hca).mul_right _) _
  have h4 := polynomial_rings_dvd_of_ideal_lem (L := L) K h3
  rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast] at h4
  have h5 := abs_eventually_lem_52 w (by simpa using hl.ne_zero) (fun h => by
    rw [ideal_iff_lem_62, Ideal.dvd_iff_le] at h
    rw [sup_eq_left.2 h] at hR
    exact Ideal.IsMaximal.ne_top inferInstance hR) h4
  rw [ideal_ne_lem_32]
  exact_mod_cast h5

omit [NumberField L] in
theorem ideal_eq_lem_28 (N : Type) [Field N] [NumberField N] [Algebra K N] [Algebra N L] [IsScalarTower K N L] :
    absDef_460 L N = (differentIdeal (𝓞 K) (𝓞 N)).map (algebraMap (𝓞 N) (𝓞 L)) * absDef_460 L K := by
  rw [absDef_460, absDef_460, differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 K) (𝓞 N), Ideal.map_mul, Ideal.map_map,
    ← IsScalarTower.algebraMap_eq]

open Polynomial in
theorem ideal_deriv_le_of_galois_lem (M : Type) [Field M] [NumberField M] [Algebra M L] [IsGalois M L] (hM : ¬ w.asIdeal ∣ absDef_460 L M)
    (t : 𝓞 L) (hK : ∀ σ : L ≃ₐ[M] L, σ t = t → ∀ x : K, σ (algebraMap K L x) = algebraMap K L x) :
    (multiplicity w.asIdeal (absDef_460 L K) : ℤ) ≤ valPrimeSpectrumDef_6 w (aeval (t : L) (derivative (minpoly M (t : L)))) := by
  let N := IntermediateField.adjoin M {(t : L)}
  have hKN : ∀ x : K, algebraMap K L x ∈ N := fun x => by
    rw [← IsGalois.fixedField_fixingSubgroup N, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact hK σ ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
      (IntermediateField.mem_adjoin_simple_self M _)) x
  let : Algebra K N := ((algebraMap K L).codRestrict N hKN).toAlgebra
  have : IsScalarTower K N L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint : IsIntegral M (t : L) := Algebra.IsIntegral.isIntegral _
  let x : 𝓞 N := ⟨IntermediateField.AdjoinSimple.gen M (t : L),
    (isIntegral_algebraMap_iff (R := ℤ) (A := N) (B := L)).1 t.isIntegral_coe⟩
  have h1 := aeval_derivative_mem_differentIdeal (𝓞 M) M N x
    (IntermediateField.adjoin.powerBasis hint).adjoin_gen_eq_top
  have h2 : algebraMap (𝓞 L) L (algebraMap (𝓞 N) (𝓞 L) (aeval x (derivative (minpoly (𝓞 M) x)))) =
      aeval (t : L) (derivative (minpoly M (t : L))) := by
    have e := minpoly.isIntegrallyClosed_eq_field_fractions (R := 𝓞 M) M N (s := x) (Algebra.IsIntegral.isIntegral _)
    change algebraMap N L (algebraMap (𝓞 N) N _) = aeval (algebraMap N L (algebraMap (𝓞 N) N x))
      (derivative (minpoly M (algebraMap N L (algebraMap (𝓞 N) N x))))
    rw [minpoly.algebraMap_eq (algebraMap N L).injective, aeval_algebraMap_apply, e, derivative_map,
      aeval_map_algebraMap, aeval_algebraMap_apply]
  have h3 : aeval (t : L) (derivative (minpoly M (t : L))) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable M (t : L)).aeval_derivative_ne_zero (minpoly.aeval _ _)
  generalize aeval x (derivative (minpoly (𝓞 M) x)) = r at h1 h2
  have h4 : algebraMap (𝓞 N) (𝓞 L) r ≠ 0 := fun h => h3 (by rw [← h2, h, map_zero])
  rw [← h2, nat_deg_le_lem_122 w h4]
  have h5 : absDef_460 L K ∣ Ideal.span {algebraMap (𝓞 N) (𝓞 L) r} ^ 1 * absDef_460 L M := by
    refine (Dvd.intro_left _ (ideal_eq_lem_28 K N).symm).trans ?_
    rw [ideal_eq_lem_28 M N, pow_one]
    exact mul_dvd_mul_right (Ideal.dvd_span_singleton.2 (Ideal.mem_map_of_mem _ h1)) _
  exact_mod_cast (abs_eventually_lem_52 w (by simpa using h4) hM h5).trans_eq (one_mul _)

open Polynomial in
theorem coreArithmeticDef_826 [IsGalois ℚ L] {t : L} (ht : w.valuation L t ≤ 1)
    (hK : ∀ σ, IsCoreArithmeticLePred428 w σ → σ t = t → ∀ x : K, σ (algebraMap K L x) = algebraMap K L x) :
    (multiplicity w.asIdeal (absDef_460 L K) : ℝ) ≤ ∑ᶠ t' ∈ {t' | ∃ σ, IsCoreArithmeticLePred428 w σ ∧ σ t = t'}, (valPrimeSpectrumDef_6 w (t' - t) : ℝ) := by
  have := w.isPrime
  let I := w.asIdeal.inertia (L ≃ₐ[ℚ] L)
  let M := IntermediateField.fixedField I
  have hfix : ∀ σ, IsCoreArithmeticLePred428 w σ → ∀ x : M, σ (algebraMap M L x) = algebraMap M L x := fun σ hσ x =>
    (IntermediateField.mem_fixedField_iff _ _).1 x.2 σ ((ideal_iff_lem_94 w σ).1 hσ)
  have hres : ∀ σ : L ≃ₐ[M] L, IsCoreArithmeticLePred428 w (σ.restrictScalars ℚ) := fun σ => by
    rw [ideal_iff_lem_94]
    change _ ∈ I
    rw [← IntermediateField.fixingSubgroup_fixedField I, IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => σ.commutes ⟨x, hx⟩
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer t ht
  obtain ⟨c, hc⟩ : d ∣ ∏ σ : I, σ • d := by
    simpa using Finset.dvd_prod_of_mem (fun σ : I => σ • d) (Finset.mem_univ 1)
  have hu : d * c ∉ w.asIdeal := by
    rw [← hc, Ideal.IsPrime.prod_mem_iff]
    rintro ⟨σ, -, h⟩
    exact hd (by simpa using sub_mem (show σ.1 • d ∈ _ from h) (σ.2 d))
  set u := algebraMap (𝓞 L) L (d * c) with hu'
  have hu1 : w.valuation L u = 1 := val_eq_lem w hu
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu1
  have h_step_hyp_52930 : ∀ σ, IsCoreArithmeticLePred428 w σ → σ u = u := fun σ hσ => by
    have := Finset.smul_prod_perm d (⟨σ, (ideal_iff_lem_94 w σ).1 hσ⟩ : I)
    rw [hc] at this
    exact congrArg (algebraMap (𝓞 L) L) this
  have ht₁ : ((n * c : 𝓞 L) : L) = t * u := by
    change algebraMap (𝓞 L) L (n * c) = _
    rw [hu', map_mul, map_mul, ← hnd, mul_assoc]
  have h := ideal_deriv_le_of_galois_lem w K M ((artin_galois_eq_of_galois_ideal_lem_12 w M).2 hfix) (n * c) fun σ hσ => hK _ (hres σ) (by
    rw [ht₁, map_mul, show σ u = u from h_step_hyp_52930 _ (hres σ)] at hσ
    exact mul_right_cancel₀ hu0 hσ)
  rw [ht₁] at h
  have hint : IsIntegral M (t * u) := Algebra.IsIntegral.isIntegral _
  let R : Finset L := ⟨(minpoly M (t * u)).aroots L,
    nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable M (t * u)))⟩
  have hR : ∀ a, a ∈ R ↔ IsConjRoot M (t * u) a := fun a => (isConjRoot_iff_mem_minpoly_aroots hint).symm
  have e1 : aeval (t * u) (derivative (minpoly M (t * u))) = ∏ a ∈ R.erase (t * u), (t * u - a) := by
    rw [← eval_map_algebraMap, ← derivative_map, (Normal.splits inferInstance _).eval_root_derivative
      ((minpoly.monic hint).map _) ((hR _).2 rfl)]
    rfl
  have e2 : {t' | ∃ σ, IsCoreArithmeticLePred428 w σ ∧ σ t = t'} = (· / u) '' (R : Set L) := by
    ext a
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨σ (t * u), (hR _).2
        (isConjRoot_of_algEquiv _ (AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (hfix σ hσ))), ?_⟩
      simp only [map_mul, h_step_hyp_52930 σ hσ, mul_div_cancel_right₀ _ hu0]
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨σ, rfl⟩ := ((hR b).1 hb).symm.exists_algEquiv
      refine ⟨_, hres σ, ?_⟩
      simp only [map_mul, show σ u = u from h_step_hyp_52930 _ (hres σ), mul_div_cancel_right₀ _ hu0]
      rfl
  rw [e1, sum_prod_mem_lem_44 w _ _ fun a ha => sub_ne_zero.2 (Finset.ne_of_mem_erase ha).symm,
    Finset.sum_erase _ (by simp [valPrimeSpectrumDef_6])] at h
  rw [e2, finsum_mem_image (fun a _ b _ h => (div_left_inj' hu0).1 h), finsum_mem_coe_finset]
  have matrix_linear_eq_lem_9940 : ∀ a, valPrimeSpectrumDef_6 w (a / u - t) = valPrimeSpectrumDef_6 w (t * u - a) := fun a => by
    rw [valPrimeSpectrumDef_6, valPrimeSpectrumDef_6, show a / u - t = -(t * u - a) / u by field_simp; ring, map_div₀, hu1, div_one, Valuation.map_neg]
  simp only [matrix_linear_eq_lem_9940]
  exact_mod_cast h

theorem convex_measure_eq_lem_10 : MatrixLinearStruct := fun L K _ _ _ _ _ _ b hb h => by
  rw [prime_spectrum_ideal_eq_lem_2 L K]
  refine card_sum_le_lem_102 (fun _ => Nat.cast_nonneg _) (fun w => ?_) hb
  rcases h w with h | ⟨t, ht, hK, h⟩
  · refine .trans ?_ h
    have := schemes_curves_eq_lem_2522 w K (Nat.lt_pow_succ_log_self (ideal_prime_eq_lem_48 w).one_lt _)
    rw [mul_comm, Nat.succ_eq_add_one, add_comm] at this
    exact_mod_cast this
  · exact (coreArithmeticDef_826 w K ht hK).trans h

end
end AbelianHeightsNs304.F
