import Proofs.NumberField.NumberFieldPlaceFinrank22

noncomputable section
namespace aux_sym_5167.F
open NumberField Module aux_sym_5167.aux_sym_349

lemma norm_le_of_number_field_ring_hom_lem {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ) (x : F) :
    ‖φ x‖ ≤ house x := by
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ φ

lemma le_of_number_field_place_lem_5 {F : Type} [Field F] [NumberField F] (x : F) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ w : InfinitePlace F, w x ≤ X) : house x ≤ X := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hX).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

lemma le_of_place_lem_76 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (x : F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_le_of_number_field_ring_hom_lem _ x

lemma finrank_norm_le_of_number_field_lem_8 (F : Type) [Field F] [NumberField F] :
    mixedEmbedding.minkowskiBound F 1 ≤
      ((NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F : NNReal) : ENNReal) := by
  rw [mixedEmbedding.minkowskiBound, mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, mixedEmbedding.volume_fundamentalDomain_latticeBasis,
    ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  gcongr
  calc _ ≤ (1 : ENNReal) * _ := by
        gcongr
        exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.2 one_le_two)
    _ = _ := one_mul _

lemma intermediate_field_finrank_le_of_number_field_lem_5 (F : Type) [Field F] [NumberField F] :
    ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      house (θ : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
  set B : NNReal := NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F + 1 with hB
  have h_step_49886 : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 1 := by
    simp only [hB, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one, NNReal.coe_ofNat,
      Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hlt : mixedEmbedding.minkowskiBound F 1 < (B : ENNReal) :=
    lt_of_le_of_lt (finrank_norm_le_of_number_field_lem_8 F) (ENNReal.coe_lt_coe.2 (lt_add_one _))
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  suffices h : ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      ∀ w : InfinitePlace F, w (θ : F) ≤ (B : ℝ) + 1 by
    obtain ⟨θ, h1, h2⟩ := h
    refine ⟨θ, h1, ?_⟩
    have := le_of_number_field_place_lem_5 (θ : F) ((B : ℝ) + 1) (by linarith) h2
    rw [h_step_49886] at this; linarith
  rcases InfinitePlace.isReal_or_isComplex w₀ with h | h
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isReal F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLTFactor F))))
    refine ⟨θ, h1, fun w => ?_⟩
    have hm : max B 1 = B := max_eq_left (le_add_of_nonneg_left (by positivity))
    have := h2 w
    rw [hm] at this
    linarith
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isComplex F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLT'Factor F))))
    refine ⟨θ, h1, fun w => (h2 w).le.trans ?_⟩
    calc Real.sqrt (1 + (B : ℝ) ^ 2) ≤ Real.sqrt (((B : ℝ) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (B : ℝ) + 1 := Real.sqrt_sq (by linarith)

lemma eq_of_intermediate_field_number_field_lem_5 {F : Type} [Field F] [NumberField F] (θ : F) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    ∃ pb : PowerBasis ℚ F, pb.gen = θ := by
  refine ⟨(IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) θ)).map
    ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv), ?_⟩
  simp

lemma eq_of_number_field_lem_24 {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F) (hint : IsIntegral ℤ pb.gen) :
    ∃ n : ℤ, (n : ℚ) = Algebra.discr ℚ pb.basis := by
  have : IsIntegral ℤ (Algebra.discr ℚ pb.basis) :=
    Algebra.discr_isIntegral ℚ (fun i => by rw [PowerBasis.coe_basis]; exact hint.pow _)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨n, by simpa using hn⟩

lemma aux_le_lem_1392 {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F) (n : ℤ)
    (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (H : ℝ) (hH : 1 ≤ H) (hh : house pb.gen ≤ H) :
    |(n : ℝ)| ≤ (2 * H) ^ (2 * (pb.dim * pb.dim)) := by
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  let e : Fin pb.dim ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have h := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  rw [← hn] at h
  rw [map_intCast] at h
  have hn' : ‖(n : ℂ)‖ = |(n : ℝ)| := by simp
  have hb : ∀ i j : Fin pb.dim, ‖(e j) pb.gen - (e i) pb.gen‖ ≤ 2 * H := by
    intro i j
    have h1 : ‖(e j) pb.gen‖ ≤ H := (norm_le_of_number_field_ring_hom_lem (e j).toRingHom pb.gen).trans hh
    have h2 : ‖(e i) pb.gen‖ ≤ H := (norm_le_of_number_field_ring_hom_lem (e i).toRingHom pb.gen).trans hh
    calc _ ≤ ‖(e j) pb.gen‖ + ‖(e i) pb.gen‖ := norm_sub_le _ _
      _ ≤ 2 * H := by linarith
  have hC : (1 : ℝ) ≤ (2 * H) ^ 2 := one_le_pow₀ (by linarith)
  have key : ∀ (s : Finset (Fin pb.dim)) (f : Fin pb.dim → ℝ) (C : ℝ), (∀ j ∈ s, 0 ≤ f j) →
      (∀ j ∈ s, f j ≤ C) → ∏ j ∈ s, f j ≤ C ^ s.card := by
    intro s f C h0 h1
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ h0 h1
  rw [← hn', h, norm_prod]
  calc _ ≤ (((2 * H) ^ 2) ^ pb.dim) ^ (Finset.univ : Finset (Fin pb.dim)).card := by
        refine key _ _ _ (fun _ _ => norm_nonneg _) fun i _ => ?_
        rw [norm_prod]
        refine (key _ _ ((2 * H) ^ 2) (fun _ _ => norm_nonneg _) fun j _ => ?_).trans ?_
        · rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hb i j) 2
        · exact pow_le_pow_right₀ hC ((Finset.card_le_univ _).trans (by simp))
    _ = (2 * H) ^ (2 * (pb.dim * pb.dim)) := by
        rw [Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]

lemma sum_le_of_number_field_finset_lem {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι) (f : ι → F) :
    house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house (f i) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

lemma aux_le_lem_5121 {F : Type} [Field F] [NumberField F] (m : ℤ) (y : F) (k : ℕ) :
    house ((m : F) * y ^ k) ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
  calc house ((m : F) * y ^ k) ≤ house (m : F) * house (y ^ k) := house_mul_le _ _
    _ ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
        rw [house_intCast, Int.cast_abs]
        exact mul_le_mul_of_nonneg_left ((house_pow y k).le.trans
          (pow_le_pow_left₀ (house_nonneg y) (le_max_right _ _) k)) (abs_nonneg _)

lemma finrank_ideal_le_lem_10 {F : Type} [Field F] [NumberField F] (c : 𝓞 F) :
    ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ max 1 (house (c : F)) ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (((Algebra.norm ℤ c : ℤ) : ℚ)) = Algebra.norm ℚ (c : F) := by
    exact Algebra.coe_norm_int c
  have h2 := InfinitePlace.prod_eq_abs_norm (c : F)
  have h3 : |((Algebra.norm ℤ c : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (c : F) ^ w.mult := by
    rw [h2, ← h1, Rat.cast_abs, Rat.cast_intCast]
  rw [h3, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (by positivity) ((le_of_place_lem_76 w _).trans (le_max_right _ _)) _

lemma finrank_le_lem_70 {F : Type} [Field F] [NumberField F] (θ : 𝓞 F) (pb : PowerBasis ℚ F)
    (hpb : pb.gen = θ) (n : ℤ) (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (x : 𝓞 F) (ν : ℤ)
    (hν : 0 < ν) :
    ∃ s w : 𝓞 F, (n : 𝓞 F) * x = s + (ν : 𝓞 F) * w ∧
      house (s : F) ≤ finrank ℚ F * ((ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F) := by
  have h_step_20762 : IsIntegral ℤ (θ : F) := θ.isIntegral_coe
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (R := ℤ) (B := pb) (hpb ▸ h_step_20762)
    x.isIntegral_coe
  rw [hpb, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 hmem
  have h_step_16576 : (minpoly ℤ (θ : F)).Monic := minpoly.monic h_step_20762
  set q := p %ₘ minpoly ℤ (θ : F) with hq
  have aux_sym_1386 : Polynomial.aeval (θ : F) q = Polynomial.aeval (θ : F) p :=
    Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ _)
  have aux_sym_8921 : q.natDegree < finrank ℚ F := by
    refine (Polynomial.natDegree_modByMonic_lt p h_step_16576 (minpoly.ne_one ℤ _)).trans_le ?_
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h_step_20762
    have h2 : (minpoly ℚ (θ : F)).natDegree = (minpoly ℤ (θ : F)).natDegree := by
      rw [h1, h_step_16576.natDegree_map]
    rw [← h2]
    exact minpoly.natDegree_le _
  have aux_sym_5010 : ((Polynomial.aeval θ q : 𝓞 F) : F) = (((n : 𝓞 F) * x : 𝓞 F) : F) := by
    have h4 : ((Polynomial.aeval θ q : 𝓞 F) : F) = Polynomial.aeval (θ : F) q :=
      (Polynomial.aeval_algebraMap_apply F θ q).symm
    rw [h4, aux_sym_1386, hp, Algebra.smul_def, ← hn, map_intCast]
    push_cast
    rfl
  have hq3 : Polynomial.aeval θ q = (n : 𝓞 F) * x := by
    exact RingOfIntegers.ext aux_sym_5010
  refine ⟨∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : 𝓞 F) * θ ^ i,
    ∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i / ν : ℤ) : 𝓞 F) * θ ^ i, ?_, ?_⟩
  · rw [← hq3, Polynomial.aeval_eq_sum_range' aux_sym_8921, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul]
    have aux_sym_2075 : q.coeff i % ν + ν * (q.coeff i / ν) = q.coeff i := by
      linarith [Int.mul_ediv_add_emod (q.coeff i) ν]
    conv_lhs => rw [← aux_sym_2075]
    push_cast
    ring
  · have hs : (((∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : 𝓞 F) * θ ^ i : 𝓞 F)) : F) =
        ∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : F) * (θ : F) ^ i := by
      push_cast
      rfl
    rw [hs]
    refine (sum_le_of_number_field_finset_lem _ _).trans ?_
    have h_step_22721 : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    calc _ ≤ ∑ _i ∈ Finset.range (finrank ℚ F), (ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F := by
          refine Finset.sum_le_sum fun i hi => (aux_le_lem_5121 _ _ _).trans ?_
          have h0 : 0 ≤ q.coeff i % ν := Int.emod_nonneg _ hν.ne'
          have h1 : q.coeff i % ν < ν := Int.emod_lt_of_pos _ hν
          have h5 : |((q.coeff i % ν : ℤ) : ℝ)| ≤ ν := by
            rw [abs_of_nonneg (by exact_mod_cast h0)]
            exact_mod_cast h1.le
          exact mul_le_mul h5 (pow_le_pow_right₀ h_step_22721 (Finset.mem_range.1 hi).le)
            (pow_nonneg (zero_le_one.trans h_step_22721) _) (by exact_mod_cast hν.le)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem aux_sym_1393 : numberFieldFinrankIdealDef := by
  intro F _ _ a c hc
  obtain ⟨θ, hθ, h_step_10994⟩ := intermediate_field_finrank_le_of_number_field_lem_5 F
  obtain ⟨pb, hpb⟩ := eq_of_intermediate_field_number_field_lem_5 (θ : F) hθ
  obtain ⟨n, hn⟩ := eq_of_number_field_lem_24 pb (hpb ▸ θ.isIntegral_coe)
  have hdim : pb.dim = finrank ℚ F := pb.finrank.symm
  obtain ⟨aux_sym_10576, h_step_19771⟩ : ∃ H : ℝ, H = max 1 (house (θ : F)) := ⟨_, rfl⟩
  have h_step_36965 : (1 : ℝ) ≤ aux_sym_10576 := h_step_19771 ▸ le_max_left _ _
  have hnle := aux_le_lem_1392 pb n hn aux_sym_10576 h_step_36965 (hpb ▸ h_step_19771 ▸ le_max_right _ _)
  rw [hdim] at hnle
  have aux_sym_1930 : n ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ pb.basis
    rw [← hn, h0, Int.cast_zero]
  have hI : Ideal.span {a, c} ≠ ⊥ := by
    intro h
    apply hc
    have : c ∈ Ideal.span {a, c} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at this
    exact this
  have aux_sym_6804 : Ideal.absNorm (Ideal.span {a, c}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have h_step_12390 : Ideal.absNorm (Ideal.span {c}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hc
  obtain ⟨s₀, t₀, hst⟩ := Ideal.mem_span_pair.1 (Ideal.absNorm_mem (Ideal.span {a, c}))
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {c}))
  obtain ⟨s, w, h_step_12413, hs⟩ := finrank_le_lem_70 θ pb hpb n hn s₀ (Ideal.absNorm (Ideal.span {c}) : ℤ)
    (by exact_mod_cast Nat.pos_of_ne_zero h_step_12390)
  rw [← h_step_19771] at hs
  push_cast at h_step_12413 hs
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs h
  have h_step_41001 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD1
  have hL : aux_sym_7133 F = 1 + Real.log |(discr F : ℝ)| := rfl
  have aux_sym_9303 : 1 ≤ aux_sym_7133 F := by rw [hL]; linarith
  have h_step_50534 : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.2 hD1
  have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_step_38452 : (1 : ℝ) ≤ 2 ^ finrank ℚ F := one_le_pow₀ (by norm_num)
  have h_step_11693 : aux_sym_10576 ≤ 2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)| := by
    rw [h_step_19771, pow_add]
    apply max_le
    · nlinarith
    · nlinarith
  have h_step_11388 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_step_46710 : Real.log aux_sym_10576 ≤ (finrank ℚ F + 3) * aux_sym_7133 F := by
    have e1 : Real.log (2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)|) =
        ((finrank ℚ F : ℝ) + 2) * Real.log 2 + Real.log |(discr F : ℝ)| / 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (abs_nonneg _)]
      push_cast
      ring
    have e2 := Real.log_le_log (by linarith) h_step_11693
    rw [e1] at e2
    have aux_sym_7858 := mul_le_mul_of_nonneg_left h_step_11388 (by positivity : (0 : ℝ) ≤ (finrank ℚ F : ℝ) + 2)
    have aux_sym_755 := mul_nonneg aux_sym_6653 h_step_41001
    rw [hL]
    nlinarith
  have heB : (auxDef_12330 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold auxDef_12330
    push_cast
    ring
  refine ⟨s, (n : 𝓞 F) * t₀ + g * w * a, n * (Ideal.absNorm (Ideal.span {a, c}) : ℤ), ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero aux_sym_1930 (by exact_mod_cast aux_sym_6804)
  · push_cast
    linear_combination (n : 𝓞 F) * hst - a * h_step_12413 + w * a * hg
  · have hnpos : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast aux_sym_1930)
    have h_step_7190 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a, c}) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero aux_sym_6804
    push_cast
    rw [abs_mul, Real.log_mul hnpos.ne' (by positivity), Nat.abs_cast, heB]
    have h_step_31351 : Real.log |(n : ℝ)| ≤
        (2 * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ))) * (Real.log 2 + Real.log aux_sym_10576) := by
      have := Real.log_le_log hnpos hnle
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at this
      push_cast at this
      exact this
    have hA : (0 : ℝ) ≤ 2 * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ)) := by positivity
    have f1 := mul_le_mul_of_nonneg_left (add_le_add h_step_11388 h_step_46710) hA
    have f2 := mul_le_mul_of_nonneg_left aux_sym_9303 hA
    have aux_sym_8159 : 2 * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ)) * ((finrank ℚ F : ℝ) + 4) ≤
        100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg aux_sym_6653 aux_sym_6653) aux_sym_6653, mul_nonneg aux_sym_6653 aux_sym_6653]
    have aux_sym_2616 := mul_le_mul_of_nonneg_right aux_sym_8159 (by linarith : (0 : ℝ) ≤ aux_sym_7133 F)
    nlinarith
  · have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have h_step_31800 : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span {c}) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2   h_step_12390
    have h_step_15952 : 1 ≤ aux_sym_10576 ^ finrank ℚ F := one_le_pow₀ h_step_36965
    have hX1 : 1 ≤ (finrank ℚ F : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * aux_sym_10576 ^ finrank ℚ F) := by
      have := one_le_mul_of_one_le_of_one_le    h_step_31800 h_step_15952
      exact one_le_mul_of_one_le_of_one_le aux_sym_1538 this
    have h_step_54919 := finrank_ideal_le_lem_10                     c
    have h_step_43566 : Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤
        finrank ℚ F * Real.log (max 1 (house    (c : F))) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by linarith) h_step_54919
    have h_step_40286 := Real.log_le_sub_one_of_pos  (by linarith : (0 : ℝ) < finrank ℚ F)
    have g1 := mul_le_mul_of_nonneg_left h_step_46710 aux_sym_6653
    have g2 := mul_le_mul_of_nonneg_left aux_sym_9303 aux_sym_6653
    have aux_sym_8159 : (finrank ℚ F : ℝ) * ((finrank ℚ F : ℝ) + 4) ≤ 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg aux_sym_6653 aux_sym_6653) aux_sym_6653, mul_nonneg aux_sym_6653 aux_sym_6653]
    have aux_sym_8244 := mul_le_mul_of_nonneg_right aux_sym_8159 (by linarith : (0 : ℝ) ≤ aux_sym_7133 F)
    unfold aux_sym_2211
    rw [heB]
    calc Real.log (max 1 (house (s : F)))
        ≤ Real.log ((finrank ℚ F : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * aux_sym_10576 ^ finrank ℚ F)) :=
          Real.log_le_log (by positivity) (max_le hX1 hs)
      _ = Real.log (finrank ℚ F : ℝ) + Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) +
            finrank ℚ F * Real.log aux_sym_10576 := by
          rw [Real.log_mul (by positivity) (by  positivity), Real.log_mul (by positivity) (by positivity),
            Real.log_pow]
          ring
      _ ≤ _ := by nlinarith

end aux_sym_5167.F
