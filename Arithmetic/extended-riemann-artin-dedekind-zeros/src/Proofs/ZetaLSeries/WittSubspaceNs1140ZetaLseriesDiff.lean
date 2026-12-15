module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmetic2070
public import Proofs.ArtinGalois.WittSubspaceNs1140ArtinGaloisLt
public import Proofs.ArtinGalois.WittSubspaceNs1140ArtinGaloisEq
public import Proofs.ZetaLSeries.ZetaLSeriesNs16ZetaLseriesNe
public import Proofs.ArtinGalois.ZetaLSeriesNs16ArtinGaloisIff
public import Proofs.ArtinGalois.CoreArithmeticNs70NormLePrime

@[expose] public section

namespace ArtinDedekindLSeries.WittSubspaceNs1140

open NumberField Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem zeta_lseries_prop_of_diff_lem (hH : DiffNormStruct) (hR : InfPlaceGaloisIdealStruct) (IsConvexMeasureExistsPred82 : DedekindZetaDiscrDiffStruct)
    (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf) (h_step_hyp_36616 : FinrankStruct152) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h_eq_hyp_8116 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ coreArithmeticDef_2070 ψ * Complex.exp (repSumDef (artinGaloisDef_1276 H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) (a b : ℕ)
    (ha : (a : ℂ) = (artinGaloisDef_1276 H ψ 1 + artinGaloisDef_1276 H ψ τ) / 2)
    (hb : (b : ℂ) = (artinGaloisDef_1276 H ψ 1 - artinGaloisDef_1276 H ψ τ) / 2) (Ξ : ℂ → ℂ) (h_step_hyp_60028 : Differentiable ℂ Ξ)
    (h_step_hyp_47190 : ∀ s : ℂ, 0 < s.re → Ξ s = s ^ coreArithmeticDef_2070 ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s) :
    ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ s ≠ 0 := by
  intro s hs
  classical
  have hfin : ψ ^ Nat.card H = 1 := by
    refine MonoidHom.ext fun h => ?_
    rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one', map_one, MonoidHom.one_apply]
  have hn : 0 < orderOf ψ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.card_pos, hfin⟩)
  have hcont := fun j : ℕ => norm_le_of_diff_lem_4 hH hR H (ψ ^ j)
  choose LinearRecurrenceNs82 h_le_hyp_7938 h_step_hyp_37098 _ using hcont
  have hxi := fun j : ℕ => artin_galois_lt_of_diff_lem hH hR H (ψ ^ j) (LinearRecurrenceNs82 j) (h_le_hyp_7938 j) (h_step_hyp_37098 j) φ τ hτ
  choose derivMvpolyPolyDef_2 norm_exists_lem_166 haj hbj h_step_hyp_37592 h_step_hyp_58632 h_step_hyp_1258 using hxi
  obtain ⟨M', h_step_hyp_48996, iN, matrix_linear_eq_lem_5150, hA', hB'⟩ :=
    ZetaLSeriesNs16.DedekindZetaStruct hR (ψ.ker.map H.subtype) φ τ hτ
  obtain ⟨val_fld_48, h_step_hyp_30254, h_step_hyp_37800, matrix_linear_eq_zero_lem_1192⟩ := IsConvexMeasureExistsPred82 M'
  have hnz := ZetaLSeriesNs16.zeta_lseries_ne_zero_of_dedekind_zeta_discr_lem M' (h_step_hyp_3308 M') val_fld_48 h_step_hyp_30254 h_step_hyp_37800 matrix_linear_eq_zero_lem_1192
  have hP1 : ∀ g, ∑ j ∈ Finset.range (orderOf ψ), artinGaloisDef_1276 H (ψ ^ j) g =
      artinGaloisDef_1276 (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ) g :=
    fun g => h_step_hyp_36616 _ H ψ g
  have h_sum_mem_hyp_140 : ∑ j ∈ Finset.range (orderOf ψ), coreArithmeticDef_2070 (ψ ^ j) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [coreArithmeticDef_2070]
    · intro j hj hj0
      simp only [coreArithmeticDef_2070, if_neg (pow_ne_one_of_lt_orderOf hj0 (Finset.mem_range.mp hj))]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  have h_sum_hyp_348 : ∑ j ∈ Finset.range (orderOf ψ), derivMvpolyPolyDef_2 j = InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), derivMvpolyPolyDef_2 j : ℕ) : ℂ) =
        ((InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hA', Nat.cast_sum]
      simp only [haj, ← Finset.sum_div, Finset.sum_add_distrib, hP1]
    exact_mod_cast h
  have h_sum_hyp_226 : ∑ j ∈ Finset.range (orderOf ψ), norm_exists_lem_166 j = InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), norm_exists_lem_166 j : ℕ) : ℂ) = ((InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hB', Nat.cast_sum]
      simp only [hbj, ← Finset.sum_div, Finset.sum_sub_distrib, hP1]
    exact_mod_cast h
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ z : ℂ, 1 < z.re → ∏ j ∈ Finset.range (orderOf ψ), h_step_hyp_37592 j z =
      z * (z - 1) * Gammaℝ z ^ InfinitePlace.nrRealPlaces M' * Gammaℂ z ^ InfinitePlace.nrComplexPlaces M' *
        dedekindZeta M' z := by
    intro z hz
    have h_step_hyp_21172 : 0 < z.re := by linarith
    rw [Finset.prod_congr rfl (fun j _ => h_step_hyp_1258 j z h_step_hyp_21172)]
    simp only [h_step_hyp_37098 _ z hz, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← Complex.exp_sum]
    have diff_on_diff_exists_lem_8 : ∑ j ∈ Finset.range (orderOf ψ), repSumDef (artinGaloisDef_1276 H (ψ ^ j)) z =
        repSumDef (artinGaloisDef_1276 (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ)) z := by
      have := CoreArithmeticNs70.sum_mem_lem_414 (Finset.range (orderOf ψ)) (fun _ => (1 : ℂ))
        (fun j => artinGaloisDef_1276 H (ψ ^ j)) hz
      simp only [one_mul] at this
      rw [← this]
      congr 1
      funext g
      exact hP1 g
    rw [h_sum_mem_hyp_140, h_sum_hyp_348, h_sum_hyp_226, diff_on_diff_exists_lem_8, matrix_linear_eq_lem_5150 z hz, ← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_pow,
      pow_add]
    ring
  have core_arithmetic_exists_lem_828 : ((|(discr M' : ℝ)| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero M')))
  have h_eq_hyp_4996 : Differentiable ℂ (fun z => ∏ j ∈ Finset.range (orderOf ψ), h_step_hyp_37592 j z) :=
    by
      have h := Differentiable.finset_prod (u := Finset.range (orderOf ψ)) (fun j _ => h_step_hyp_58632 j)
      convert h using 1
      funext z
      exact (Finset.prod_apply z _ _).symm
  have h_eq_hyp_7670 : Differentiable ℂ (fun z => (∏ j ∈ Finset.range (orderOf ψ), h_step_hyp_37592 j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) :=
    h_eq_hyp_4996.mul ((differentiable_const _).mul (differentiable_id.div_const 2)).cexp
  have hopen : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  have h_deriv_eq_hyp_16 : (fun z => (∏ j ∈ Finset.range (orderOf ψ), h_step_hyp_37592 j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) = val_fld_48 := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h_eq_hyp_7670.analyticAt z)
      (fun z _ => h_step_hyp_30254.analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    beta_reduce
    rw [matrix_linear_eq_zero_lem_1192 z hz', mvpoly_poly_tot_deg_le_lem_206 z hz', Complex.cpow_def_of_ne_zero core_arithmetic_exists_lem_828]
    ring
  have hPs : ∏ j ∈ Finset.range (orderOf ψ), h_step_hyp_37592 j s ≠ 0 := by
    intro h0
    apply hnz s hs
    rw [← congrFun h_deriv_eq_hyp_16 s]
    simp only [h0, zero_mul]
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : ∃ ideal_zmod_eventually_lem, ideal_zmod_eventually_lem = 1 % orderOf ψ := ⟨_, rfl⟩
  have h_ne_zero_hyp_600 : ideal_zmod_eventually_lem ∈ Finset.range (orderOf ψ) := by
    rw [hj0]; exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  have h_step_hyp_15342 : ψ ^ ideal_zmod_eventually_lem = ψ := by rw [hj0, pow_mod_orderOf, pow_one]
  have h_analytic_order_hyp : h_step_hyp_37592 ideal_zmod_eventually_lem s ≠ 0 := Finset.prod_ne_zero_iff.mp hPs ideal_zmod_eventually_lem h_ne_zero_hyp_600
  have h_step_hyp_35994 : derivMvpolyPolyDef_2 ideal_zmod_eventually_lem = a := by
    have h := haj ideal_zmod_eventually_lem
    rw [h_step_hyp_15342, ← ha] at h
    exact_mod_cast h
  have h_step_hyp_9888 : norm_exists_lem_166 ideal_zmod_eventually_lem = b := by
    have h := hbj ideal_zmod_eventually_lem
    rw [h_step_hyp_15342, ← hb] at h
    exact_mod_cast h
  have h_zmod_eq_hyp_14 : Ξ = h_step_hyp_37592 ideal_zmod_eventually_lem := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h_step_hyp_60028.analyticAt z)
      (fun z _ => (h_step_hyp_58632 ideal_zmod_eventually_lem).analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    rw [h_step_hyp_47190 z (by linarith), h_step_hyp_1258 ideal_zmod_eventually_lem z (by linarith), h_eq_hyp_8116 z hz', h_step_hyp_37098 ideal_zmod_eventually_lem z hz', h_step_hyp_15342, h_step_hyp_35994, h_step_hyp_9888]
  rw [h_zmod_eq_hyp_14]
  exact h_analytic_order_hyp

end ArtinDedekindLSeries.WittSubspaceNs1140
