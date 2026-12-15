module
public import Proofs.WittSubspace.Subspace2InfPlaceFin
public import Proofs.CoreArithmetic.Subspace2Kappa32

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module

theorem log_exp_sqrt_le_lem {d : ℕ} (hd : 1 ≤ d) {D : ℝ} (hD : 1 ≤ D) :
    (d : ℝ) * (Real.sqrt D * 2 ^ d + 2) ^ d ≤ Real.exp (kappa32 d * (1 + Real.log D)) := by
  have hs : Real.sqrt D ≤ D := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h_step_hyp_43548 : (2 : ℝ) ≤ 2 ^ d := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hpos : (0 : ℝ) ≤ 2 ^ d := by positivity
  have hH : Real.sqrt D * 2 ^ d + 2 ≤ 2 ^ (d + 1) * D := by
    have h1 : Real.sqrt D * 2 ^ d ≤ 2 ^ d * D := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs hpos
    have h2 : (2 : ℝ) ≤ 2 ^ d * D := h_step_hyp_43548.trans (le_mul_of_one_le_right hpos hD)
    rw [pow_succ]; linarith
  have hX2 : (2 : ℝ) ≤ 2 ^ (d + 1) * D := by
    have : (2 : ℝ) ≤ 2 ^ (d + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact this.trans (le_mul_of_one_le_right (by positivity) hD)
  have h_step_hyp_19662 : (d : ℝ) ≤ (2 ^ (d + 1) * D) ^ d := by
    have has_deriv_eq_lem_62 : (d : ℝ) ≤ 2 ^ d := by
      have := @Nat.lt_two_pow_self d
      exact_mod_cast this.le
    exact has_deriv_eq_lem_62.trans (pow_le_pow_left₀ (by norm_num) hX2 d)
  have core_arithmetic_exists_lem_630 : (d : ℝ) * (Real.sqrt D * 2 ^ d + 2) ^ d ≤ (2 ^ (d + 1) * D) ^ (2 * d) := by
    rw [two_mul, pow_add]
    exact mul_le_mul h_step_hyp_19662 (pow_le_pow_left₀ (by positivity) hH d) (by positivity) (by positivity)
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXe : 2 ^ (d + 1) * D ≤ (Real.exp 1 * D) ^ (d + 1) := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) he _) (le_self_pow₀ hD (by omega))
      (by linarith) (by positivity)
  calc (d : ℝ) * (Real.sqrt D * 2 ^ d + 2) ^ d ≤ (2 ^ (d + 1) * D) ^ (2 * d) := core_arithmetic_exists_lem_630
    _ ≤ ((Real.exp 1 * D) ^ (d + 1)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) hXe _
    _ = Real.exp (kappa32 d * (1 + Real.log D)) := by
      rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by linarith), ← pow_mul]
      congr 1
      unfold kappa32
      ring

variable {K : Type} [Field K] [NumberField K]

theorem inf_place_discr_le_of_nat_deg_lem :
    ∃ θ : 𝓞 K, (minpoly ℚ (θ : K)).natDegree = finrank ℚ K ∧
      ∀ w : InfinitePlace K, w (θ : K) ≤ Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 2 := by
  classical
  set B : NNReal := NNReal.sqrt ‖discr K‖₊ * 2 ^ finrank ℚ K + 1 with h_step_hyp_21066
  have h_subset_hyp_210 : (B : ℝ) = Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 1 := by
    simp [h_step_hyp_21066, Int.norm_eq_abs]
  have hB1 : (1 : ℝ) ≤ B := by
    rw [h_subset_hyp_210]
    exact le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  have h_eq_hyp_8044 : (1 : NNReal) ≤ B := by exact_mod_cast hB1
  have artin_galois_eq_lem_782 : minkowskiBound K ↑1 < (B : ENNReal) := by
    have h1 : minkowskiBound K ↑1 ≤
        ((NNReal.sqrt ‖discr K‖₊ * 2 ^ finrank ℚ K : NNReal) : ENNReal) := by
      rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
        FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
        mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis, ENNReal.coe_mul,
        ENNReal.coe_pow, ENNReal.coe_ofNat]
      gcongr ?_ * _
      exact mul_le_of_le_one_left zero_le
        (pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr one_le_two))
    refine lt_of_le_of_lt h1 (ENNReal.coe_lt_coe.mpr ?_)
    rw [h_step_hyp_21066]
    exact lt_add_one _
  have hfac : ∀ c : NNReal, 1 ≤ c → minkowskiBound K ↑1 < ((c * B : NNReal) : ENNReal) :=
    fun c hc => lt_of_lt_of_le artin_galois_eq_lem_782 (ENNReal.coe_le_coe.mpr (le_mul_of_one_le_left zero_le hc))
  have hH : (B : ℝ) + 1 = Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 2 := by
    rw [h_subset_hyp_210]; ring
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rcases w₀.isReal_or_isComplex with hw₀ | hw₀
  · obtain ⟨θ, hθ, h_norm_hyp_76⟩ :=
      exists_primitive_element_lt_of_isReal K hw₀ (hfac _ (one_le_convexBodyLTFactor K))
    refine ⟨θ, (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : K)).mp hθ, fun w => ?_⟩
    rw [← hH]
    have h := h_norm_hyp_76 w
    rw [max_eq_left h_eq_hyp_8044] at h
    linarith
  · obtain ⟨θ, hθ, h_norm_hyp_76⟩ :=
      exists_primitive_element_lt_of_isComplex K hw₀ (hfac _ (one_le_convexBodyLT'Factor K))
    refine ⟨θ, (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : K)).mp hθ, fun w => ?_⟩
    rw [← hH]
    have h := h_norm_hyp_76 w
    push_cast at h
    have hsq : Real.sqrt (1 + (B : ℝ) ^ 2) ≤ B + 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith

theorem abs_sum_le_of_inf_place_lem {ι : Type*} (w : InfinitePlace K) (s : Finset ι) (e : ι → ℝ)
    (v : ι → mixedSpace K) :
    normAtPlace w (∑ i ∈ s, e i • v i) ≤ ∑ i ∈ s, |e i| * normAtPlace w (v i) := by
  classical
  refine Finset.induction_on s (by simp) (fun j s hj ih => ?_)
  rw [Finset.sum_insert hj, Finset.sum_insert hj]
  exact (normAtPlace_add_le _ _ _).trans (by rw [normAtPlace_smul]; linarith)

theorem submodule_eq_lem_342 {ι : Type*} (b : ι → K)
    (hb : Submodule.span ℚ (Set.range b) = ⊤) :
    Submodule.span ℝ (Set.range fun i => mixedEmbedding K (b i)) = ⊤ := by
  have hmem : ∀ x : K, mixedEmbedding K x ∈
      Submodule.span ℝ (Set.range fun i => mixedEmbedding K (b i)) := by
    intro x
    have hx : x ∈ Submodule.span ℚ (Set.range b) := by rw [hb]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul q y _ hy =>
      have hq : mixedEmbedding K (q • y) = (q : ℝ) • mixedEmbedding K y := by
        refine Prod.ext (funext fun w => ?_) (funext fun w => ?_) <;>
          simp [Rat.smul_def, map_mul, map_ratCast, Complex.real_smul, smul_eq_mul]
      rw [hq]
      exact Submodule.smul_mem _ _ hy
  rw [eq_top_iff, ← (latticeBasis K).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [latticeBasis_apply]
  exact hmem _

theorem witt_subspace_eq_lem_2674 : IsInfPlaceDiscrFinrankExistsPred2 kappa32 := by
  intro d K _ _ hd ξ hξ
  subst hd
  classical
  obtain ⟨θ, IsPolyCoeffNatDegLePred6, hθ⟩ := inf_place_discr_le_of_nat_deg_lem (K := K)
  set m := (minpoly ℚ (θ : K)).natDegree with hm
  have h_submodule_hyp_24 : Submodule.span ℚ (Set.range fun i : Fin m => (θ : K) ^ (i : ℕ)) = ⊤ :=
    (linearIndependent_pow (K := ℚ) (S := K) (θ : K)).span_eq_top_of_card_eq_finrank'
      (by simpa using IsPolyCoeffNatDegLePred6)
  set v : Fin m → mixedSpace K := fun i => mixedEmbedding K ((θ : K) ^ (i : ℕ)) with h_step_hyp_52626
  have htop : Submodule.span ℝ (Set.range v) = ⊤ := submodule_eq_lem_342 _ h_submodule_hyp_24
  let val_fld_48 : mixedSpace K := (fun w => (ξ w.1).re, fun w => ξ w.1)
  have h_step_hyp_30254 : val_fld_48 ∈ Submodule.span ℝ (Set.range v) := by rw [htop]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h_step_hyp_30254
  set a : K := ∑ i, round (c i) • (θ : K) ^ (i : ℕ) with h_step_hyp_44200
  have ha : IsIntegral ℤ a := by
    have hO : a = ((∑ i, round (c i) • θ ^ (i : ℕ) : 𝓞 K) : K) := by
      rw [h_step_hyp_44200]; push_cast; rfl
    rw [hO]
    exact RingOfIntegers.isIntegral_coe _
  refine ⟨a, ha, fun w => ?_⟩
  have hφa : mixedEmbedding K a = ∑ i, ((round (c i) : ℤ) : ℝ) • v i := by
    rw [h_step_hyp_44200, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  have h_sum_hyp_8 : val_fld_48 - mixedEmbedding K a = ∑ i, (c i - round (c i)) • v i := by
    rw [← hc, hφa, ← Finset.sum_sub_distrib]
    simp_rw [sub_smul]
  have hnorm : ‖ξ w - w.embedding a‖ = normAtPlace w (val_fld_48 - mixedEmbedding K a) := by
    rcases w.isReal_or_isComplex with hw | hw
    · rw [normAtPlace_apply_of_isReal hw]
      have core_arithmetic_eq_of_has_deriv_lem_2 : ξ w = ((ξ w).re : ℂ) := Complex.ext rfl (by simp [hξ w hw])
      rw [core_arithmetic_eq_of_has_deriv_lem_2, ← embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real]
      simp [val_fld_48]
    · rw [normAtPlace_apply_of_isComplex hw]
      simp [val_fld_48]
  have core_arithmetic_eq_lem_15176 : ∀ i : Fin m, normAtPlace w (v i) = w (θ : K) ^ (i : ℕ) := fun i => by
    show normAtPlace w (mixedEmbedding K ((θ : K) ^ (i : ℕ))) = _
    rw [map_pow, map_pow, normAtPlace_apply]
  have hw0 : 0 ≤ w (θ : K) := by simpa using normAtPlace_nonneg w (mixedEmbedding K (θ : K))
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  set H : ℝ := Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 2 with h_step_hyp_47006
  have h_le_hyp_1782 : 1 ≤ H := by
    rw [h_step_hyp_47006]
    have := mul_nonneg (Real.sqrt_nonneg |(discr K : ℝ)|) (pow_nonneg zero_le_two (finrank ℚ K))
    linarith
  rw [hnorm, h_sum_hyp_8]
  calc normAtPlace w (∑ i, (c i - round (c i)) • v i)
      ≤ ∑ i, |c i - round (c i)| * normAtPlace w (v i) := abs_sum_le_of_inf_place_lem w _ _ _
    _ ≤ ∑ _i : Fin m, 1 * H ^ finrank ℚ K := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul ((abs_sub_round _).trans (by norm_num)) ?_
        (normAtPlace_nonneg _ _) zero_le_one
      rw [core_arithmetic_eq_lem_15176 i]
      have hi : (i : ℕ) ≤ finrank ℚ K := by have := i.2; omega
      exact (pow_le_pow_left₀ hw0 (hθ w) _).trans (pow_le_pow_right₀ h_le_hyp_1782 hi)
    _ = (finrank ℚ K : ℝ) * H ^ finrank ℚ K := by simp [IsPolyCoeffNatDegLePred6]
    _ ≤ Real.exp (kappa32 (finrank ℚ K) * (1 + Real.log |(discr K : ℝ)|)) :=
      log_exp_sqrt_le_lem Module.finrank_pos hD

end Arithmetic2.Roth.Subspace2
