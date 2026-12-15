import Proofs.ArtinGalois.ArtinGaloisNs88GaloisLe4

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs88
open NumberField IsDedekindDomain WithZero MatrixLinearNs2372.CoreArithmeticInjNs

section
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (u : HeightOneSpectrum (𝓞 L))
  (F : Type) [Field F] [NumberField F] [Algebra F L]
def sum_exists_of_lin_indep_lem : ℕ := Nat.card {g : L ≃ₐ[ℚ] L // g ∈ ArtinGaloisNs846 u ∧ ∀ y : F, g (algebraMap F L y) = algebraMap F L y}
lemma submodule_iff_lem_6 {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.valuation K x ≤ exp (-(n : ℤ)) := by
  rw [← v.intValuation_le_pow_iff_mem, ← v.valuation_of_algebraMap (K := K)]
lemma matrix_linear_eq_lem_9172 (x : 𝓞 F) : u.valuation L (algebraMap (𝓞 F) (𝓞 L) x : 𝓞 L) = (u.under (𝓞 F)).valuation F x ^ sum_exists_of_lin_indep_lem u F :=
  artin_galois_eq_zero_lem_8 u F x
lemma up (e : ℕ) {I : Ideal (𝓞 F)} (h : (u.under (𝓞 F)).asIdeal ^ e ∣ I) :
    u.asIdeal ^ (e * sum_exists_of_lin_indep_lem u F) ∣ I.map (algebraMap (𝓞 F) (𝓞 L)) := by
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, submodule_iff_lem_6, matrix_linear_eq_lem_9172]
  refine (pow_le_pow_left' ((submodule_iff_lem_6 _ x e).1 (Ideal.dvd_iff_le.1 h hx)) _).trans_eq ?_
  rw [← exp_nsmul]; congr 1; simp; ring
lemma ideal_prime_eq_zero_lem (e : ℕ) {I : Ideal (𝓞 F)} (h : ¬ (u.under (𝓞 F)).asIdeal ^ (e + 1) ∣ I) :
    emultiplicity u.asIdeal (I.map (algebraMap (𝓞 F) (𝓞 L))) ≤ (e * sum_exists_of_lin_indep_lem u F : ℕ) := by
  rw [Ideal.dvd_iff_le, SetLike.not_le_iff_exists] at h
  obtain ⟨x, hx, h⟩ := h
  rw [submodule_iff_lem_6, not_le] at h
  have x0 : (u.under (𝓞 F)).valuation F x ≠ 0 := (zero_le.trans_lt h).ne'
  rw [← exp_log x0, exp_lt_exp] at h
  refine Order.le_of_lt_add_one (lt_of_lt_of_eq (emultiplicity_lt_iff_not_dvd (k := e * sum_exists_of_lin_indep_lem u F + 1).2 fun c => ?_) (by simp))
  have := (submodule_iff_lem_6 u _ _).1 (Ideal.dvd_iff_le.1 c (Ideal.mem_map_of_mem _ hx))
  rw [matrix_linear_eq_lem_9172, ← exp_log x0, ← exp_nsmul, exp_le_exp, nsmul_eq_mul] at this
  push_cast at this h
  nlinarith [mul_le_mul_of_nonneg_left (show -(e : ℤ) ≤ _ from by omega : -(e : ℤ) ≤ log ((u.under (𝓞 F)).valuation F x))
    (Int.natCast_nonneg (sum_exists_of_lin_indep_lem u F))]
lemma card_le_of_ideal_prime_lem_2 {p : ℕ} (hp : p.Prime) (e : ℕ) (h : (u.under (𝓞 F)).asIdeal ^ e ∣ Ideal.span {(p : 𝓞 F)}) :
    e * sum_exists_of_lin_indep_lem u F ≤ Nat.card (ArtinGaloisNs846 u) := by
  have h1 := up u F e h
  have h2 : ¬ (u.under (𝓞 ℚ)).asIdeal ^ (1 + 1) ∣ Ideal.span {(p : 𝓞 ℚ)} := fun c => by
    have pr : Prime (p : 𝓞 ℚ) := by
      rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv.toMulEquiv]
      simpa using Nat.prime_iff_prime_int.1 hp
    have := ((Ideal.prime_span_singleton_iff.2 pr).squarefree _ (by rwa [pow_add, pow_one] at c))
    exact (u.under (𝓞 ℚ)).prime.not_unit this
  have h3 := ideal_prime_eq_zero_lem u ℚ 1 h2
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h1 h3
  have h4 := (le_emultiplicity_of_pow_dvd h1).trans h3
  have : sum_exists_of_lin_indep_lem u ℚ = Nat.card (ArtinGaloisNs846 u) := Nat.card_congr ⟨fun g => ⟨g.1, g.2.1⟩, fun g => ⟨g.1, g.2, g.1.commutes⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [one_mul, this] at h4
  exact_mod_cast h4
end

theorem matrix_linear_eq_lem_10600 (A : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) : IsMatrixLinearEqPred1560 := by
  classical
  intro K _
  obtain ⟨N, MatrixLinearNs996, hN⟩ := polynomial_rings_eventually_lem_36 K
  refine ⟨Real.log 4 + Real.log N, fun κ _ ξ k _ T lam hk hT hW => ?_⟩
  obtain ⟨L, _, _, h_eq_hyp_4270⟩ := galois_le_lem_4 k
  have : NumberField L := NumberField.of_module_finite ℚ L
  have h_lt_hyp_1590 : ∀ i, ξ i ∈ k := fun i => hk ▸ le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have absSumDef_12 : K ≤ k := hk ▸ le_sup_left
  have matrix_linear_ne_zero_lem_350 : ∀ t, t ∈ T ↔ t ∈ CoreArithmeticNs3204 K ξ ∧ t ≠ ξ := fun t => by rw [← Finset.mem_coe, hT]; rfl
  let F : T → AlgClosureLoc10 := fun t => k ⊔ IntermediateField.adjoin ℚ (Set.range t.1)
  have artinGaloisDef_74 : ∀ t : T, ∀ i, t.1 i ∈ F t := fun t i => le_sup_right (a := k) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have coreArithmeticDef_1042 : ∀ t, F t ≤ L := fun t => sup_le h_eq_hyp_4270 (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨σ, -, e⟩ := ((matrix_linear_ne_zero_lem_350 t).1 t.2).1
    have := (σ : ℂ →+* ℂ).toRatAlgHom.restrictNormal_commutes L ⟨ξ i, h_eq_hyp_4270 (h_lt_hyp_1590 i)⟩
    have e' : t.1 i = _ := (congrFun e i).trans this.symm
    rw [e']; exact Subtype.prop _))
  letI abelian_heights_le_lem_112 : Algebra k L := (IntermediateField.inclusion h_eq_hyp_4270).toRingHom.toAlgebra
  letI polynomial_rings_le_lem_80 : ∀ t, Algebra (F t) L := fun t => (IntermediateField.inclusion (coreArithmeticDef_1042 t)).toRingHom.toAlgebra
  have h_step_hyp_52440 : ∀ t, NumberField (F t) := fun t =>
    have := FiniteDimensional.of_injective (IntermediateField.inclusion (coreArithmeticDef_1042 t)).toLinearMap 
      (IntermediateField.inclusion_injective (coreArithmeticDef_1042 t))
    NumberField.of_module_finite ℚ _
  have fix : ∀ (g : L ≃ₐ[ℚ] L) (E : AlgClosureLoc10) (s : κ → ℂ) (h : E ⊔ IntermediateField.adjoin ℚ (Set.range s) ≤ L),
      (∀ y : L, y.1 ∈ E → g y = y) → (∀ y : L, y.1 ∈ Set.range s → g y = y) →
      ∀ y : L, y.1 ∈ E ⊔ IntermediateField.adjoin ℚ (Set.range s) → g y = y := fun g E s h h1 h2 y hy => by
    have m : ∀ y : L, y.1 ∈ IntermediateField.lift (IntermediateField.fixedField (Subgroup.zpowers g)) ↔ g y = y := fun y => by
      rw [IntermediateField.mem_lift, IntermediateField.mem_fixedField_iff]
      exact ⟨fun c => c g (Subgroup.mem_zpowers g), fun c f hf =>
        (Subgroup.zpowers_le (H := MulAction.stabilizer _ y)).2 c hf⟩
    refine (m y).1 ((sup_le (fun x hx => (m ⟨x, h (le_sup_left (a := E) hx)⟩).2 (h1 _ hx))
      (IntermediateField.adjoin_le_iff.2 fun x hx => (m ⟨x, h (le_sup_right (a := E)
        (IntermediateField.subset_adjoin _ _ hx))⟩).2 (h2 _ hx)) : _ ≤ IntermediateField.lift _) hy)
  choose O hO using fun u : HeightOneSpectrum (𝓞 L) => artin_galois_eq_lem_3026 (algebraMap L ℂ) (u.valuation L).valuationSubring
  have IsIdealPrimeAbsExistsPred2 : ∀ u : HeightOneSpectrum (𝓞 L), (u.valuation L).IsEquiv ((O u).comap (algebraMap L ℂ)).valuation :=
    fun u => hO u ▸ Valuation.isEquiv_valuation_valuationSubring _
  have lt : ∀ (u : HeightOneSpectrum (𝓞 L)) (x : 𝓞 L), (O u).valuation ((x : L) : ℂ) < 1 ↔ x ∈ u.asIdeal := fun u x => by
    rw [← u.valuation_lt_one_iff_mem (K := L), (IsIdealPrimeAbsExistsPred2 u).lt_one_iff_lt_one, val_iff_lem_312]; rfl
  set D := (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 L)) with hD
  have CoreArithmeticNs646 : D ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot differentIdeal_ne_bot
  let U := (Ideal.finite_factors CoreArithmeticNs646).toFinset
  let S : ∀ t : T, Finset (HeightOneSpectrum (𝓞 (F t))) := fun t =>
    (U.filter fun u => IsAbelianHeightsExistsPred94 ξ t.1 (O u)).image fun u => u.under (𝓞 (F t))
  set d := Module.finrank ℚ k with hd
  set m := primorial d * N with hm
  have log_height_le_lem_26 : D ∣ (Ideal.span {(m : 𝓞 k)} ^ d).map (algebraMap (𝓞 k) (𝓞 L)) *
      ∏ t : T, (∏ v ∈ S t, v.asIdeal).map (algebraMap (𝓞 (F t)) (𝓞 L)) := by
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le CoreArithmeticNs646]
    intro CoreArithmeticInjNs2 h_prod_le_hyp_18
    by_cases h_eq_hyp_4996 : CoreArithmeticInjNs2 ∣ D
    swap
    · rw [emultiplicity_eq_zero.mpr h_eq_hyp_4996]; exact zero_le
    let u : HeightOneSpectrum (𝓞 L) := ⟨CoreArithmeticInjNs2, (Ideal.prime_iff_isPrime h_prod_le_hyp_18.ne_zero).1 h_prod_le_hyp_18, h_prod_le_hyp_18.ne_zero⟩
    change emultiplicity u.asIdeal _ ≤ emultiplicity u.asIdeal _
    obtain ⟨p, hp, hpP, -⟩ := ArtinGaloisNs1388.P.ideal_norm_ideal_prime_mem_lem _ (u.under (𝓞 k)).prime
    by_cases pm : p ∣ m
    · obtain ⟨e, -, h1, h2⟩ := ArtinGaloisNs1388.P.ideal_lt_of_finrank_lem _ (u.under (𝓞 k)).prime p hp hpP
      refine (ideal_prime_eq_zero_lem u k (e * d) fun c => h2 ((pow_dvd_pow _ (Nat.le_succ _)).trans c)).trans
        (le_emultiplicity_of_pow_dvd ((up u k _ ?_).mul_right _))
      rw [pow_mul]
      refine pow_dvd_pow_of_dvd (h1.trans ?_) d
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
      exact Nat.cast_dvd_cast pm
    have dp : d < p := not_le.1 fun c => pm (Dvd.dvd.mul_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩)) _)
    have pu : (p : 𝓞 L) ∈ u.asIdeal := by simpa using (Ideal.mem_comap.1 hpP : algebraMap (𝓞 k) (𝓞 L) p ∈ u.asIdeal)
    have vp : (O u).valuation (p : ℂ) < 1 := by simpa using (lt u p).2 pu
    have finrank_log_ne_zero_of_inf_place_lem : (O u).valuation (N : ℂ) = 1 := by
      refine le_antisymm (((O u).valuation_le_one_iff _).2 (natCast_mem _ N)) (not_lt.1 fun c => ?_)
      have : (N : 𝓞 L) ∈ u.asIdeal := (lt u N).1 (by simpa using c)
      obtain ⟨x, y, e⟩ := (Nat.Coprime.cast (R := 𝓞 L) (hp.coprime_iff_not_dvd.2 fun c => pm (c.mul_left _)))
      exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (Ideal.mul_mem_left _ _ pu) (Ideal.mul_mem_left _ _ this)))
    obtain ⟨e, h1, h2⟩ := core_arithmetic_prop_of_prime_lem_8 _ (u.under (𝓞 k)).prime p hp hpP dp
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at h2)
    have mvpoly_poly_le_of_submodule_lem := lift (artin_galois_eq_lem_3544 A) L u (O u) (IsIdealPrimeAbsExistsPred2 u) hp.ne_zero vp
    have convexMeasureDef_680 : ∀ g ∈ ArtinGaloisNs846 u, ∀ y : L, y.1 ∈ K → g y = y := fun g hg y hy => by
      obtain ⟨σ, s1, s2⟩ := mvpoly_poly_le_of_submodule_lem g hg
      exact Subtype.ext ((s2 y).symm.trans (hN _ σ finrank_log_ne_zero_of_inf_place_lem s1 _ hy))
    let x : κ → L := fun i => ⟨ξ i, h_eq_hyp_4270 (h_lt_hyp_1590 i)⟩
    have mvpoly_poly_eq_zero_of_prime_val_lem : ∀ g ∈ ArtinGaloisNs846 u, (∀ i, g (x i) = x i) → ∀ y : L, y.1 ∈ k → g y = y := fun g hg h y hy =>
      fix g K ξ (hk ▸ h_eq_hyp_4270) (convexMeasureDef_680 g hg) (by rintro ⟨_, _⟩ ⟨i, rfl⟩; exact h i) y (hk ▸ hy)
    let φ : (L ≃ₐ[ℚ] L) → κ → ℂ := fun g i => g (x i)
    let T' := Finset.univ.filter fun t : T => IsAbelianHeightsExistsPred94 ξ t.1 (O u)
    have card_le_of_mvpoly_poly_lem_20 : Nat.card (ArtinGaloisNs846 u) ≤ sum_exists_of_lin_indep_lem u k + ∑ t ∈ T', sum_exists_of_lin_indep_lem u (F t) := by
      have sub : (Finset.univ.filter fun g => g ∈ ArtinGaloisNs846 u) ⊆ (Finset.univ.filter fun g => g ∈ ArtinGaloisNs846 u ∧ φ g = ξ) ∪
          T'.biUnion fun t => Finset.univ.filter fun g => g ∈ ArtinGaloisNs846 u ∧ φ g = t.1 := fun g hg => by
        have hg := (Finset.mem_filter.1 hg).2
        by_cases c : φ g = ξ
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, c⟩)
        obtain ⟨σ, s1, s2⟩ := mvpoly_poly_le_of_submodule_lem g hg
        have e : φ g = fun i => σ (ξ i) := funext fun i => (s2 (x i)).symm
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨φ g, (matrix_linear_ne_zero_lem_350 _).2 ⟨⟨σ, hN _ σ finrank_log_ne_zero_of_inf_place_lem s1, e⟩, c⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, σ, s1, e⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, rfl⟩⟩)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (add_le_add ?_
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_))))
      · rw [sum_exists_of_lin_indep_lem, Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact Finset.card_le_card (Finset.monotone_filter_right _ fun g _ h => ⟨h.1, fun y =>
          mvpoly_poly_eq_zero_of_prime_val_lem g h.1 (fun i => Subtype.ext (congrFun h.2 i)) _ y.2⟩)
      rw [sum_exists_of_lin_indep_lem, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rcases (Finset.univ.filter fun g => g ∈ ArtinGaloisNs846 u ∧ φ g = t.1).eq_empty_or_nonempty with c | ⟨b, hb⟩
      · rw [c, Finset.card_empty]; exact Nat.zero_le _
      obtain ⟨-, idealDef_142, hb⟩ := Finset.mem_filter.1 hb
      refine Finset.card_le_card_of_injOn (fun g => b⁻¹ * g) (fun g hg => ?_) fun _ _ _ _ h => mul_left_cancel h
      obtain ⟨-, h_step_hyp_1028, hg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
      have aI := mul_mem (inv_mem idealDef_142) h_step_hyp_1028
      have matrixDef_332 : ∀ i, (b⁻¹ * g) (x i) = x i := fun i => by
        rw [AlgEquiv.mul_apply, (Subtype.ext ((congrFun hg i).trans (congrFun hb i).symm) : g (x i) = b (x i)),
          ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, aI, fun y => fix _ k t.1 (coreArithmeticDef_1042 t) (mvpoly_poly_eq_zero_of_prime_val_lem _ aI matrixDef_332) ?_ _ y.2⟩)
      rintro y ⟨i, hi⟩
      obtain ⟨n, hn⟩ := artin_galois_eq_of_prime_val_lem u hp (by simpa using (u.valuation_lt_one_iff_mem (K := L) p).2 pu) aI idealDef_142
      have w : _ = x i := artin_galois_eq_of_finrank_prime_lem_2 k hp dp hn ⟨ξ i, h_lt_hyp_1590 i⟩
      have e : y = b (x i) := Subtype.ext (hi.symm.trans (congrFun hb i).symm)
      have w' := congrArg (b * (b⁻¹ * g)) w
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply b, matrixDef_332] at w'
      rw [e]; exact w'
    have r := card_le_of_ideal_prime_lem_2 u k hp _ h1
    refine (ideal_prime_eq_zero_lem u k e h2).trans (le_emultiplicity_of_pow_dvd (Dvd.dvd.mul_left ?_ _))
    refine (pow_dvd_pow _ (show _ ≤ ∑ t ∈ T', sum_exists_of_lin_indep_lem u (F t) by rw [add_mul] at r; omega)).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun t ht => ?_).trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ T'))
    have := up u (F t) 1 (I := ∏ v ∈ S t, v.asIdeal) (by
      rw [pow_one]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2
        ⟨(Set.Finite.mem_toFinset _).2 h_eq_hyp_4996, (Finset.mem_filter.1 ht).2⟩)))
    rwa [one_mul] at this
  have m0 : 0 < m := mul_pos (primorial_pos d) MatrixLinearNs996
  have nz : ∀ {F : Type} [Field F] [NumberField F] [Algebra F L] {I : Ideal (𝓞 F)}, I ≠ ⊥ →
      (Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) : ℝ) ≠ 0 := fun h => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 (Ideal.map_ne_bot_of_ne_bot h)
  have matrix_linear_mem_lem_1776 : Ideal.span {(m : 𝓞 k)} ^ d ≠ ⊥ := pow_ne_zero _ (Ideal.span_singleton_eq_bot.not.2 (by exact_mod_cast m0.ne'))
  have matrix_linear_ne_zero_lem_38 : ∀ t, (∏ v ∈ S t, v.asIdeal) ≠ ⊥ := fun t => Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  have h1 := map_dvd Ideal.absNorm log_height_le_lem_26
  rw [map_mul, map_prod] at h1
  have h2 := Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) (nz differentIdeal_ne_bot).symm) (Nat.cast_le.2 (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mul_ne_zero (by exact_mod_cast nz matrix_linear_mem_lem_1776) (Finset.prod_ne_zero_iff.2 fun t _ => by exact_mod_cast nz (matrix_linear_ne_zero_lem_38 t)))) h1))
  rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul (nz matrix_linear_mem_lem_1776) (Finset.prod_ne_zero_iff.2 fun t _ => nz (matrix_linear_ne_zero_lem_38 t)),
    Real.log_prod fun t _ => nz (matrix_linear_ne_zero_lem_38 t)] at h2
  have n0 : (0 : ℝ) < Module.finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have e1 := ideal_norm_ideal_finrank_eq_lem_2 k L (differentIdeal ℤ (𝓞 k))
  rw [NumberField.absNorm_differentIdeal k (𝓞 k), Nat.cast_natAbs, Int.cast_abs] at e1
  have e2 := ideal_norm_ideal_finrank_eq_lem_2 k L (Ideal.span {(m : 𝓞 k)} ^ d)
  rw [map_pow Ideal.absNorm, Ideal.absNorm_span_singleton, show (m : 𝓞 k) = algebraMap ℤ (𝓞 k) m by simp,
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast, Nat.cast_pow, Nat.cast_pow,
    Real.log_pow, Real.log_pow, map_natCast, ← hd] at e2
  have matrix_linear_eq_lem_9940 : ∀ t : T, Real.log (Ideal.absNorm ((∏ v ∈ S t, v.asIdeal).map (algebraMap (𝓞 (F t)) (𝓞 L)))) ≤
      lam t * Module.finrank ℚ L := fun t => by
    have w := hW t t.2 (F t) le_sup_left (artinGaloisDef_74 t) (S t) fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
      exact ⟨O u, (Finset.mem_filter.1 hu).2, fun a => lt u (algebraMap (𝓞 (F t)) (𝓞 L) a)⟩
    have e := ideal_norm_ideal_finrank_eq_lem_2 (F t) L (∏ v ∈ S t, v.asIdeal)
    rw [map_prod Ideal.absNorm, Nat.cast_prod, Real.log_prod fun v _ => by
      exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot] at e
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := F t)))
    rw [e, mul_right_comm]
    exact mul_le_mul_of_nonneg_right w n0.le
  have matrix_linear_eq_lem_662 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => matrix_linear_eq_lem_9940 t
  rw [← Finset.sum_mul, Finset.sum_coe_sort T lam] at matrix_linear_eq_lem_662
  have lm : Real.log m ≤ (Real.log 4 + Real.log N) * d := by
    have : (m : ℝ) ≤ 4 ^ d * N := by exact_mod_cast Nat.mul_le_mul_right N (primorial_le_four_pow d)
    have := Real.log_le_log (Nat.cast_pos.2 m0) this
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    nlinarith [Real.log_natCast_nonneg N]
  rw [discrFinrankLogDef_6, div_le_iff₀ (by linarith)]
  refine le_of_mul_le_mul_right ?_ n0
  rw [← e1, ← hd]
  have := mul_le_mul_of_nonneg_right (h2.trans (add_le_add le_rfl matrix_linear_eq_lem_662)) (show (0 : ℝ) ≤ d by linarith)
  rw [add_mul, e2] at this
  nlinarith [mul_le_mul_of_nonneg_left lm (show (0 : ℝ) ≤ d * d * Module.finrank ℚ L by positivity)]
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs88
