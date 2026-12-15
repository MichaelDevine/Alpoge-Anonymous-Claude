import Proofs.ArtinGalois.ArtinGaloisNs88SumExistsLin
import Proofs.ArtinGalois.MixedShimuraArtinGaloisEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.CoreArithmeticCalculusNs
open NumberField IsDedekindDomain WithZero MatrixLinearNs2372.CoreArithmeticInjNs OptimalSubvarieties.MatrixLinearNs1842 OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs88

lemma low {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (u : HeightOneSpectrum (𝓞 L))
    (F : Type) [Field F] [NumberField F] [Algebra F L] {p : ℕ} (hp : p.Prime) (pu : (p : 𝓞 L) ∈ u.asIdeal) :
    ∃ f : ℕ, Nat.card (ArtinGaloisNs846 u) ≤ (f + 1) * sum_exists_of_lin_indep_lem u F ∧ (u.under (𝓞 F)).asIdeal ^ f ∣ differentIdeal ℤ (𝓞 F) := by
  have matrixLinearDef_1086 : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have fin := FiniteMultiplicity.of_prime_left (u.under (𝓞 F)).prime matrixLinearDef_1086
  have h1 := ideal_prime_eq_zero_lem u F _ (fin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _))
  have h2 := up u ℚ 1 (I := Ideal.span {(p : 𝓞 ℚ)}) (by
    rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_comap.2 (by simpa using pu))
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h1 h2
  have h3 := (le_emultiplicity_of_pow_dvd h2).trans h1
  have : sum_exists_of_lin_indep_lem u ℚ = Nat.card (ArtinGaloisNs846 u) := Nat.card_congr ⟨fun g => ⟨g.1, g.2.1⟩, fun g => ⟨g.1, g.2, g.1.commutes⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [one_mul, this, Nat.cast_le] at h3
  have : (Ideal.span {(p : ℤ)}).IsMaximal := ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hp)).isMaximal (by simpa using hp.ne_zero)
  refine ⟨_ - 1, h3.trans (Nat.mul_le_mul_right _ le_tsub_add), pow_sub_one_dvd_differentIdeal (p := Ideal.span {(p : ℤ)}) ℤ _ _
    (by simpa using hp.ne_zero) ?_⟩
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact pow_multiplicity_dvd _ _

theorem log_eq_lem_108 (A : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) : IsFinrankSumExistsPred14 := by
  classical
  refine ⟨Real.log 4, fun K k _ _ κ _ ξ T lam hk hT hW => ?_⟩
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
  letI h_mvpoly_poly_hyp_122 : Algebra K L := (IntermediateField.inclusion (absSumDef_12.trans h_eq_hyp_4270)).toRingHom.toAlgebra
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
  set m := primorial d with hm
  have log_height_le_lem_26 : D ∣ (Ideal.span {(m : 𝓞 k)} ^ d).map (algebraMap (𝓞 k) (𝓞 L)) *
      ((differentIdeal ℤ (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L)) * ∏ t : T, (∏ v ∈ S t, v.asIdeal).map (algebraMap (𝓞 (F t)) (𝓞 L))) := by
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
    have dp : d < p := not_le.1 fun c => pm
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩))
    have pu : (p : 𝓞 L) ∈ u.asIdeal := by simpa using (Ideal.mem_comap.1 hpP : algebraMap (𝓞 k) (𝓞 L) p ∈ u.asIdeal)
    have vp : (O u).valuation (p : ℂ) < 1 := by simpa using (lt u p).2 pu
    obtain ⟨e, h1, h2⟩ := core_arithmetic_prop_of_prime_lem_8 _ (u.under (𝓞 k)).prime p hp hpP dp
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at h2)
    have mvpoly_poly_le_of_submodule_lem := lift (artin_galois_eq_lem_3544 A) L u (O u) (IsIdealPrimeAbsExistsPred2 u) hp.ne_zero vp
    let SchemesCurvesNs450 : (L ≃ₐ[ℚ] L) → Prop := fun g => ∀ y : L, y.1 ∈ K → g y = y
    let x : κ → L := fun i => ⟨ξ i, h_eq_hyp_4270 (h_lt_hyp_1590 i)⟩
    have mvpoly_poly_eq_zero_of_prime_val_lem : ∀ g, SchemesCurvesNs450 g → (∀ i, g (x i) = x i) → ∀ y : L, y.1 ∈ k → g y = y := fun g hg h y hy =>
      fix g K ξ (hk ▸ h_eq_hyp_4270) hg (by rintro ⟨_, _⟩ ⟨i, rfl⟩; exact h i) y (hk ▸ hy)
    let φ : (L ≃ₐ[ℚ] L) → κ → ℂ := fun g i => g (x i)
    let T' := Finset.univ.filter fun t : T => IsAbelianHeightsExistsPred94 ξ t.1 (O u)
    have card_le_of_mvpoly_poly_lem_20 : sum_exists_of_lin_indep_lem u K ≤ sum_exists_of_lin_indep_lem u k + ∑ t ∈ T', sum_exists_of_lin_indep_lem u (F t) := by
      have sub : (Finset.univ.filter fun g => g ∈ ArtinGaloisNs846 u ∧ ∀ y : K, g (algebraMap K L y) = algebraMap K L y) ⊆
          (Finset.univ.filter fun g => (g ∈ ArtinGaloisNs846 u ∧ SchemesCurvesNs450 g) ∧ φ g = ξ) ∪
          T'.biUnion fun t => Finset.univ.filter fun g => (g ∈ ArtinGaloisNs846 u ∧ SchemesCurvesNs450 g) ∧ φ g = t.1 := fun g hg => by
        have hg : g ∈ ArtinGaloisNs846 u ∧ SchemesCurvesNs450 g := ⟨(Finset.mem_filter.1 hg).2.1, fun y hy => (Finset.mem_filter.1 hg).2.2 ⟨y.1, hy⟩⟩
        by_cases c : φ g = ξ
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, c⟩)
        obtain ⟨σ, s1, s2⟩ := mvpoly_poly_le_of_submodule_lem g hg.1
        have e : φ g = fun i => σ (ξ i) := funext fun i => (s2 (x i)).symm
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨φ g, (matrix_linear_ne_zero_lem_350 _).2 ⟨⟨σ, fun a ha => (s2 ⟨a, h_eq_hyp_4270 (absSumDef_12 ha)⟩).trans
          (congrArg Subtype.val (hg.2 _ ha)), e⟩, c⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, σ, s1, e⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, rfl⟩⟩)
      rw [sum_exists_of_lin_indep_lem, Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (add_le_add ?_
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_))))
      · rw [sum_exists_of_lin_indep_lem, Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact Finset.card_le_card (Finset.monotone_filter_right _ fun g _ h => ⟨h.1.1, fun y =>
          mvpoly_poly_eq_zero_of_prime_val_lem g h.1.2 (fun i => Subtype.ext (congrFun h.2 i)) _ y.2⟩)
      rw [sum_exists_of_lin_indep_lem, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rcases (Finset.univ.filter fun g => (g ∈ ArtinGaloisNs846 u ∧ SchemesCurvesNs450 g) ∧ φ g = t.1).eq_empty_or_nonempty with c | ⟨b, hb⟩
      · rw [c, Finset.card_empty]; exact Nat.zero_le _
      obtain ⟨-, ⟨idealDef_142, wittSumDef_2⟩, hb⟩ := Finset.mem_filter.1 hb
      refine Finset.card_le_card_of_injOn (fun g => b⁻¹ * g) (fun g hg => ?_) fun _ _ _ _ h => mul_left_cancel h
      obtain ⟨-, ⟨h_step_hyp_1028, convexMeasureDef_680⟩, hg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
      have aI := mul_mem (inv_mem idealDef_142) h_step_hyp_1028
      have h_mvpoly_poly_hyp_122 : SchemesCurvesNs450 (b⁻¹ * g) := fun y hy => by
        rw [AlgEquiv.mul_apply, convexMeasureDef_680 y hy]; exact (AlgEquiv.symm_apply_eq b).2 (wittSumDef_2 y hy).symm
      have matrixDef_332 : ∀ i, (b⁻¹ * g) (x i) = x i := fun i => by
        rw [AlgEquiv.mul_apply, (Subtype.ext ((congrFun hg i).trans (congrFun hb i).symm) : g (x i) = b (x i)),
          ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, aI, fun y => fix _ k t.1 (coreArithmeticDef_1042 t) (mvpoly_poly_eq_zero_of_prime_val_lem _ h_mvpoly_poly_hyp_122 matrixDef_332) ?_ _ y.2⟩)
      rintro y ⟨i, hi⟩
      obtain ⟨n, hn⟩ := artin_galois_eq_of_prime_val_lem u hp (by simpa using (u.valuation_lt_one_iff_mem (K := L) p).2 pu) aI idealDef_142
      have w : _ = x i := artin_galois_eq_of_finrank_prime_lem_2 k hp dp hn ⟨ξ i, h_lt_hyp_1590 i⟩
      have e : y = b (x i) := Subtype.ext (hi.symm.trans (congrFun hb i).symm)
      have w' := congrArg (b * (b⁻¹ * g)) w
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply b, matrixDef_332] at w'
      rw [e]; exact w'
    have r := card_le_of_ideal_prime_lem_2 u k hp _ h1
    refine (ideal_prime_eq_zero_lem u k e h2).trans (le_emultiplicity_of_pow_dvd (Dvd.dvd.mul_left ?_ _))
    obtain ⟨f, f1, f2⟩ := low u K hp pu
    refine (pow_dvd_pow _ (show _ ≤ f * sum_exists_of_lin_indep_lem u K + ∑ t ∈ T', sum_exists_of_lin_indep_lem u (F t) by rw [add_mul] at r f1; omega)).trans ?_
    rw [pow_add]
    refine mul_dvd_mul (up u K f f2) ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun t ht => ?_).trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ T'))
    have := up u (F t) 1 (I := ∏ v ∈ S t, v.asIdeal) (by
      rw [pow_one]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2
        ⟨(Set.Finite.mem_toFinset _).2 h_eq_hyp_4996, (Finset.mem_filter.1 ht).2⟩)))
    rwa [one_mul] at this
  have m0 : 0 < m := primorial_pos d
  have nz : ∀ {F : Type} [Field F] [NumberField F] [Algebra F L] {I : Ideal (𝓞 F)}, I ≠ ⊥ →
      (Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) : ℝ) ≠ 0 := fun h => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 (Ideal.map_ne_bot_of_ne_bot h)
  have matrix_linear_mem_lem_1776 : Ideal.span {(m : 𝓞 k)} ^ d ≠ ⊥ := pow_ne_zero _ (Ideal.span_singleton_eq_bot.not.2 (by exact_mod_cast m0.ne'))
  have matrix_linear_ne_zero_lem_38 : ∀ t, (∏ v ∈ S t, v.asIdeal) ≠ ⊥ := fun t => Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  have h1 := map_dvd Ideal.absNorm log_height_le_lem_26
  rw [map_mul, map_mul, map_prod] at h1
  have z0 := nz (F := K) (differentIdeal_ne_bot (A := ℤ))
  have matrix_linear_mem_lem_616 := Finset.prod_ne_zero_iff.2 fun t (_ : t ∈ Finset.univ) => nz (matrix_linear_ne_zero_lem_38 t)
  have h2 := Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) (nz differentIdeal_ne_bot).symm) (Nat.cast_le.2 (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mul_ne_zero (by exact_mod_cast nz matrix_linear_mem_lem_1776) (mul_ne_zero (by exact_mod_cast z0) (by exact_mod_cast matrix_linear_mem_lem_616)))) h1))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Real.log_mul (nz matrix_linear_mem_lem_1776) (mul_ne_zero z0 matrix_linear_mem_lem_616), Real.log_mul z0 matrix_linear_mem_lem_616,
    Real.log_prod fun t _ => nz (matrix_linear_ne_zero_lem_38 t)] at h2
  have n0 : (0 : ℝ) < Module.finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have e1 := ideal_norm_ideal_finrank_eq_lem_2 k L (differentIdeal ℤ (𝓞 k))
  rw [NumberField.absNorm_differentIdeal k (𝓞 k), Nat.cast_natAbs, Int.cast_abs] at e1
  have e0 := ideal_norm_ideal_finrank_eq_lem_2 K L (differentIdeal ℤ (𝓞 K))
  rw [NumberField.absNorm_differentIdeal K (𝓞 K), Nat.cast_natAbs, Int.cast_abs] at e0
  have h_step_hyp_14926 : Real.log (Ideal.absNorm ((differentIdeal ℤ (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L)))) = discrFinrankLogDef_6 K * Module.finrank ℚ L := by
    rw [discrFinrankLogDef_6, div_mul_eq_mul_div, ← e0, mul_div_cancel_right₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne']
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
  have lm : Real.log m ≤ Real.log 4 * d := by
    have : (m : ℝ) ≤ 4 ^ d := by exact_mod_cast primorial_le_four_pow d
    have := Real.log_le_log (Nat.cast_pos.2 m0) this
    rwa [Real.log_pow, mul_comm] at this
  rw [h_step_hyp_14926] at h2
  rw [discrFinrankLogDef_6, div_le_iff₀ (by linarith)]
  refine le_of_mul_le_mul_right ?_ n0
  rw [← e1, ← hd]
  have := mul_le_mul_of_nonneg_right (h2.trans (add_le_add le_rfl (add_le_add le_rfl matrix_linear_eq_lem_662))) (show (0 : ℝ) ≤ d by linarith)
  rw [add_mul, e2] at this
  nlinarith [mul_le_mul_of_nonneg_left lm (show (0 : ℝ) ≤ d * d * Module.finrank ℚ L by positivity)]
end MixedShimura.CoreArithmeticCalculusNs
