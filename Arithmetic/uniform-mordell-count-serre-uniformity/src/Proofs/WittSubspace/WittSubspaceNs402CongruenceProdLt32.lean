module
public import Proofs.PolynomialRings.WittSubspaceNs402DefsEuclidNcardExists

@[expose] public section

namespace Corollaries.WittSubspaceNs402

open NumberField IsDedekindDomain Module AbcStatement WithZero Height Corollaries.ArtinGaloisNs490

section Congruence

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀]
  [Nontrivial Γ₀] (v : Valuation R Γ₀)

private lemma prod_lt_lem_32 {ι : Type*} (s : Finset ι) (f g : ι → R)
    (hf : ∀ i ∈ s, v (f i) ≤ 1) (hg : ∀ i ∈ s, v (g i) ≤ 1)
    (hfg : ∀ i ∈ s, v (f i - g i) < 1) :
    v (∏ i ∈ s, f i - ∏ i ∈ s, g i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.forall_mem_insert] at hf hg hfg
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      show f j * ∏ i ∈ s, f i - g j * ∏ i ∈ s, g i =
        f j * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f j - g j) * ∏ i ∈ s, g i by ring]
    have mvpoly_poly_tot_deg_le_lem_206 : v (∏ i ∈ s, g i) ≤ 1 := map_prod v g s ▸ Finset.prod_le_one hg.2
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' hf.1).trans_lt (ih hf.2 hg.2 hfg.2)
    · exact (mul_le_of_le_one_right' mvpoly_poly_tot_deg_le_lem_206).trans_lt hfg.1

private lemma witt_subspace_lt_of_mvpoly_poly_lem {ι S : Type*} [CommSemiring S] (φ : S →+* R)
    (P : MvPolynomial ι S) (x y : ι → R) (hP : ∀ m, v (φ (P.coeff m)) ≤ 1)
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) < 1) :
    v (P.eval₂ φ x - P.eval₂ φ y) < 1 := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun m _ ↦ ?_
  rw [← mul_sub, map_mul]
  refine (mul_le_of_le_one_left' (hP m)).trans_lt ?_
  refine prod_lt_lem_32 v _ _ _ (fun i _ ↦ ?_) (fun i _ ↦ ?_) fun i _ ↦ ?_
  · exact (v.map_pow _ _).trans_le (pow_le_one' (hx i) _)
  · exact (v.map_pow _ _).trans_le (pow_le_one' (hy i) _)
  · simpa using prod_lt_lem_32 v (Finset.range (m i)) (fun _ ↦ x i)
      (fun _ ↦ y i) (fun _ _ ↦ hx i) (fun _ _ ↦ hy i) (fun _ _ ↦ hxy i)

end Congruence

variable {K : Type} [Field K] [NumberField K]

private lemma val_ne_of_prime_spectrum_lem_4 (v : HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : v.valuation K x = exp (-1)) (hxy : IsSquare (x * y)) : v.valuation K y ≠ 1 := by
  intro hy
  obtain ⟨c, hc⟩ := hxy
  have h := congrArg (v.valuation K) hc
  rw [map_mul, map_mul, hx, hy, mul_one] at h
  have hc0 : v.valuation K c ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at h
    exact exp_ne_zero h
  rw [← exp_log hc0, ← exp_add, exp_inj] at h
  omega

private lemma mvpoly_poly_val_lt_lem_2 (σ : K ≃ₐ[ℚ] K) {M : ℕ} (e : Fin M → K) (z : K)
    (P : MvPolynomial (Fin 2) ℤ) (hsq : ∀ i, IsSquare ((z - e i) * σ (z - e i)))
    (hP : ∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) (v : HeightOneSpectrum (𝓞 K))
    (he : CoreArithmeticNs1506 e v) (h_zmod_eq_hyp_50 : CoreArithmeticNs1506 (σ ∘ e) v) (a : Fin M)
    (ha : v.valuation K (z - e a) = exp (-1)) :
    v.valuation K (MvPolynomial.aeval ![z, σ z] P) < 1 ∨ 1 < v.valuation K (σ z) := by
  have coeff_ne_zero_of_val_lem : v.valuation K (σ z - σ (e a)) ≠ 1 := by
    rw [← map_sub]
    exact val_ne_of_prime_spectrum_lem_4 v ha (hsq a)
  have h_dvd_hyp_70 : v.valuation K (e a) = 1 := (he a).1
  have h_val_hyp_10 : v.valuation K (σ (e a)) = 1 := (h_zmod_eq_hyp_50 a).1
  rcases coeff_ne_zero_of_val_lem.lt_or_gt with hlt | hgt
  · left
    have polynomial_rings_lt_lem_106 : v.valuation K (z - e a) < 1 := by
      rw [ha, ← exp_zero, exp_lt_exp]
      norm_num
    have hz : v.valuation K z ≤ 1 := by
      rw [← sub_add_cancel z (e a)]
      exact (Valuation.map_add _ _ _).trans (max_le polynomial_rings_lt_lem_106.le h_dvd_hyp_70.le)
    have h_step_hyp_25610 : v.valuation K (σ z) ≤ 1 := by
      rw [← sub_add_cancel (σ z) (σ (e a))]
      exact (Valuation.map_add _ _ _).trans (max_le hlt.le h_val_hyp_10.le)
    have key := witt_subspace_lt_of_mvpoly_poly_lem (v.valuation K) (algebraMap ℤ K) P
      ![z, σ z] ![e a, σ (e a)] (fun m ↦ ?_) (Fin.forall_fin_two.2 ⟨hz, h_step_hyp_25610⟩)
      (Fin.forall_fin_two.2 ⟨h_dvd_hyp_70.le, h_val_hyp_10.le⟩) (Fin.forall_fin_two.2 ⟨polynomial_rings_lt_lem_106, hlt⟩)
    · rwa [← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def, hP a, sub_zero] at key
    · have h := v.valuation_le_one (K := K) (P.coeff m : 𝓞 K)
      simpa using h
  · right
    by_contra! h
    exact (lt_irrefl _) (hgt.trans_le ((Valuation.map_sub _ _ _).trans (max_le h h_val_hyp_10.le)))

private lemma ideal_norm_ideal_le_of_fin_place_lem_38 (v : HeightOneSpectrum (𝓞 K)) {y : K}
    (core_arithmetic_eq_lem_15176 : 1 < v.valuation K y) :
    Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v y) := by
  have h0 : v.valuation K y ≠ 0 := (zero_lt_one.trans core_arithmetic_eq_lem_15176).ne'
  have h1 : exp 1 ≤ v.valuation K y := by
    rw [← exp_log h0, one_lt_exp_iff] at core_arithmetic_eq_lem_15176
    rw [← exp_log h0, exp_le_exp]
    omega
  have key : (Ideal.absNorm v.asIdeal : NNReal) ≤ WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K y) := by
    calc (Ideal.absNorm v.asIdeal : NNReal)
        = WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (exp 1) := by
          rw [WithZeroMulInt.toNNReal_neg_apply _ exp_ne_zero]
          simp [exp]
      _ ≤ _ := (WithZeroMulInt.toNNReal_strictMono
          (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone h1
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', ← Real.log_of_nat_eq_posLog]
  exact Real.posLog_le_posLog (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)).le
    (by exact_mod_cast key)

private lemma fin_place_ideal_norm_le_of_prime_spectrum_val_lem_14 (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (core_arithmetic_eq_lem_15176 : v.valuation K y < 1) :
    Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  refine ideal_norm_ideal_le_of_fin_place_lem_38 v ?_
  rw [map_inv₀]
  exact (one_lt_inv₀ (zero_lt_iff.2 (by simpa using hy))).2 core_arithmetic_eq_lem_15176

private lemma fin_place_finite_lem (x : K) :
    (fun w : FinitePlace K ↦ Real.posLog (w x)).HasFiniteSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using Function.hasFiniteSupport_zero
  · refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw ↦ ?_
    contrapose! hw
    rw [Function.notMem_mulSupport] at hw
    simp [hw]

private lemma fin_place_log_height_le_of_sum_lem_4 (x : K) :
    ∑ᶠ w : FinitePlace K, Real.posLog (w x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

private lemma witt_subspace_eq_of_ideal_lem_8 (τ : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    (I.map τ).absNorm = I.absNorm := by
  rw [Ideal.absNorm_eq_index, Ideal.absNorm_eq_index, ← Ideal.comap_symm]
  exact AddSubgroup.index_comap_of_surjective I.toAddSubgroup (f := (τ.symm : 𝓞 K →+ 𝓞 K))
    τ.symm.surjective

private lemma inf_place_prop_of_prod_lem_30 {ι : Type} (τ : K ≃ₐ[ℚ] K) (y : ι → K) :
    ∏ w : InfinitePlace K, (⨆ i, w (τ (y i))) ^ w.mult =
      ∏ w : InfinitePlace K, (⨆ i, w (y i)) ^ w.mult := by
  refine Fintype.prod_equiv (MulAction.toPerm τ.symm) _ _ fun w ↦ ?_
  change _ = (⨆ i, (τ.symm • w) (y i)) ^ (τ.symm • w).mult
  rw [InfinitePlace.mult, InfinitePlace.mult, InfinitePlace.isReal_smul_iff]
  simp

private lemma witt_subspace_eq_lem_214 {ι : Type} [Finite ι] (τ : K ≃ₐ[ℚ] K) {y : ι → 𝓞 K} (hy : y ≠ 0) :
    mulHeight (fun i ↦ τ (y i : K)) = mulHeight (fun i ↦ (y i : K)) := by
  set ρ := RingOfIntegers.mapRingEquiv (τ : K ≃+* K)
  have hρ : ρ ∘ y ≠ 0 :=
    fun h ↦ hy (funext fun i ↦ ρ.injective (by simpa using congrFun h i))
  have coeff_ne_zero_of_val_lem {w : ι → 𝓞 K} (hw : w ≠ 0) : (fun i ↦ (w i : K)) ≠ 0 := fun h ↦
    hw (funext fun i ↦ RingOfIntegers.coe_injective (by simpa using congrFun h i))
  have hfin {w : ι → 𝓞 K} (hw : w ≠ 0) :
      ∏ᶠ v : FinitePlace K, ⨆ i, v (w i) = ((Ideal.span (Set.range w)).absNorm : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_right (absNorm_mul_finprod_finitePlace_eq_one hw)
  change mulHeight (fun i ↦ ((ρ ∘ y) i : K)) = _
  rw [NumberField.mulHeight_eq (coeff_ne_zero_of_val_lem hρ), NumberField.mulHeight_eq (coeff_ne_zero_of_val_lem hy), hfin hρ, hfin hy,
    Set.range_comp, ← Ideal.map_span, witt_subspace_eq_of_ideal_lem_8]
  congr 1
  exact inf_place_prop_of_prod_lem_30 τ fun i ↦ (y i : K)

private lemma log_height_eq_lem (τ : K ≃ₐ[ℚ] K) (x : K) : logHeight₁ (τ x) = logHeight₁ x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hy : ![a, b] ≠ 0 := fun h ↦
    mem_nonZeroDivisors_iff_ne_zero.mp hb (by simpa using congrFun h 1)
  have key := witt_subspace_eq_lem_214 τ hy
  simp only [logHeight₁_eq_log_mulHeight₁, map_div₀, mulHeight₁_div_eq_mulHeight]
  congr 1
  convert key using 2 <;> ext i <;> fin_cases i <;> rfl

theorem witt_subspace_eq_lem_2480 : MvpolyPolyStruct198 := by
  classical
  intro K _ _ σ M e z P hsq hP hy
  set y := MvPolynomial.aeval ![z, σ z] P
  have hle : ∀ v : HeightOneSpectrum (𝓞 K),
      (if CoreArithmeticNs1506 e v ∧ CoreArithmeticNs1506 (σ ∘ e) v ∧ ∃ a, v.valuation K (z - e a) = exp (-1) then
        Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
        Real.posLog (FinitePlace.mk v y⁻¹) + Real.posLog (FinitePlace.mk v (σ z)) := by
    intro v
    split_ifs with h
    · obtain ⟨he, h_zmod_eq_hyp_50, a, ha⟩ := h
      rcases mvpoly_poly_val_lt_lem_2 σ e z P hsq hP v he h_zmod_eq_hyp_50 a ha with h0 | h1
      · exact (fin_place_ideal_norm_le_of_prime_spectrum_val_lem_14 v hy h0).trans
          (le_add_of_nonneg_right Real.posLog_nonneg)
      · exact (ideal_norm_ideal_le_of_fin_place_lem_38 v h1).trans (le_add_of_nonneg_left Real.posLog_nonneg)
    · exact add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  unfold IsValExistsPred58 mass_2 ht
  rw [← add_div, ← log_height_eq_lem σ z, ← Height.logHeight₁_inv y]
  gcongr
  refine le_trans ?_ (add_le_add (fin_place_log_height_le_of_sum_lem_4 _) (fin_place_log_height_le_of_sum_lem_4 _))
  rw [← finsum_add_distrib (fin_place_finite_lem _) (fin_place_finite_lem _),
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp only [finsum_eq_if]
  have hg : (fun v : HeightOneSpectrum (𝓞 K) ↦
      Real.posLog (FinitePlace.mk v y⁻¹) + Real.posLog (FinitePlace.mk v (σ z))).HasFiniteSupport :=
    ((fin_place_finite_lem _).add (fin_place_finite_lem _)).fun_comp_of_injective
      FinitePlace.equivHeightOneSpectrum.symm.injective
  refine finsum_le_finsum (hg.subset fun v core_arithmetic_eq_lem_15176 ↦ ?_) hg hle
  have hN : 0 < Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [Function.mem_support] at core_arithmetic_eq_lem_15176 ⊢
  have hv' := hle v
  split_ifs at core_arithmetic_eq_lem_15176 hv'
  · exact (hN.trans_le hv').ne'
  · exact absurd rfl core_arithmetic_eq_lem_15176

end Corollaries.WittSubspaceNs402
