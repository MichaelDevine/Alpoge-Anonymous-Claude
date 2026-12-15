module

public import Proofs.ArtinGalois.WittSubspaceNs1140ArtinGaloisEq
public import Proofs.ArtinGalois.WittSubspaceNs1140ArtinGaloisLt
public import Proofs.ZetaLSeries.WittSubspaceNs1140ZetaLseriesDiff
public import Proofs.ArtinGalois.CoreArithmeticNs70PrimeSpectrumIdeal
public import Proofs.ArtinGalois.ArtinGaloisNs1190ArtinGaloisLe
public import Proofs.ArtinGalois.CoreArithmeticNs70NormLePrime

@[expose] public section

namespace ArtinDedekindLSeries.WittSubspaceNs1140.ArtinGaloisNs2638

open NumberField Complex

theorem norm_eq_lem_426 {H : Type*} [Group H] [Finite H] (ψ : H →* ℂˣ) (h : H) :
    ‖(ψ h : ℂ)‖ = 1 := by
  have h1 : (ψ h : ℂ) ^ orderOf h = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have h2 : ‖(ψ h : ℂ)‖ ^ orderOf h = 1 := by rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (orderOf_pos h).ne').1 h2

theorem core_arithmetic_eq_lem_21582 (H : Type*) [Group H] [Finite H] : Finite (H →* ℂˣ) := by
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  let S := rootsOfUnity (Nat.card H) ℂ
  have : Finite (H →* S) := .of_injective _ DFunLike.coe_injective
  refine .of_surjective S.subtype.comp fun f => ?_
  have hS (a : H) : f a ∈ S := by
    rw [_root_.mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
  exact ⟨.codRestrict f S hS, MonoidHom.ext fun _ => by simp⟩

@[instance_reducible]
noncomputable def artinGaloisDef_358 (G : Type*) [Group G] [Finite G] : Fintype (Subgroup G) :=
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  Fintype.ofFinite _

@[instance_reducible]
noncomputable def artinGaloisDef_1154 (H : Type*) [Group H] [Finite H] : Fintype (H →* ℂˣ) :=
  haveI := core_arithmetic_eq_lem_21582 H
  Fintype.ofFinite _

attribute [local instance] artinGaloisDef_358 artinGaloisDef_1154

section MvpolyPolyStruct312

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
noncomputable def cardDef_52 (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) : ℂ :=
  if h : σ ∈ k.1 ∧ k.1 = Subgroup.zpowers σ then
    starRingEnd ℂ (k.2 ⟨σ, h.1⟩ : ℂ) / (Fintype.card G : ℂ) else 0

theorem artin_galois_eq_lem_4890 (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) :
    cardDef_52 σ⁻¹ k = starRingEnd ℂ (cardDef_52 σ k) := by
  obtain ⟨H, ψ⟩ := k
  by_cases h : σ ∈ H ∧ H = Subgroup.zpowers σ
  · have h' : σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹ :=
      ⟨H.inv_mem h.1, h.2.trans Subgroup.zpowers_inv.symm⟩
    have he : (⟨σ⁻¹, h'.1⟩ : H) = (⟨σ, h.1⟩ : H)⁻¹ := rfl
    dsimp only [cardDef_52]
    rw [dite_eq_left h, dite_eq_left h', he, map_inv, Units.val_inv_eq_inv_val,
      inv_eq_conj (norm_eq_lem_426 ψ _), map_div₀, map_natCast]
  · have h' : ¬ (σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹) := fun h' =>
      h ⟨by simpa using H.inv_mem h'.1, h'.2.trans Subgroup.zpowers_inv⟩
    dsimp only [cardDef_52]
    rw [dite_eq_right h, dite_eq_right h', map_zero]

theorem card_prop_of_sum_lem_2 (σ : G) (g : (Σ H : Subgroup G, (H →* ℂˣ)) → ℂ) :
    ∑ k, cardDef_52 σ k * g k = ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card G : ℂ) * g ⟨_, ψ⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (Subgroup.zpowers σ)]
  · refine Finset.sum_congr rfl fun ψ _ => ?_
    dsimp only [cardDef_52]
    rw [dite_eq_left ⟨Subgroup.mem_zpowers σ, rfl⟩]
  · intro H _ hH
    refine Finset.sum_eq_zero fun ψ _ => ?_
    dsimp only [cardDef_52]
    rw [dite_eq_right fun h => hH h.2, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem artin_galois_eq_of_sum_lem_42 (σ : G) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (coreArithmeticDef_2070 ψ : ℂ) = 1 := by
  rw [Finset.sum_eq_single 1]
  · simp [coreArithmeticDef_2070]
  · intro ψ _ h
    simp [coreArithmeticDef_2070, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

end MvpolyPolyStruct312

theorem card_sum_eq_lem_18 {G : Type} [Group G] [Fintype G] (val_fld_5022 : CardSumStruct2) (hMI : CardSumStruct12)
    (σ : G) (D : G → ℂ) (hD : ∀ x, D (x * σ * x⁻¹) = D σ) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g * D g = (Fintype.card G : ℂ) * D σ := by
  have hN : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 : ∀ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g) * D g =
      (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g) * D σ := by
    intro g
    have hW := val_fld_5022 G σ g
    rw [finsum_eq_sum_of_fintype] at hW
    rw [hW]
    split_ifs with h
    · obtain ⟨x, hx⟩ := isConj_iff.1 h
      rw [← hx, hD]
    · rw [zero_mul, zero_mul]
  have hsplit : ∀ ψ : Subgroup.zpowers σ →* ℂˣ, ∑ g, artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g =
      (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g, artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g) := fun ψ => by
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have hsum : ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g = (Fintype.card G : ℂ) := by
    rw [Finset.sum_eq_single 1]
    · rw [hsplit 1, hMI G, ite_eq_left rfl]
      simp [Nat.card_eq_fintype_card]
    · intro ψ _ h
      rw [hsplit ψ, hMI G, ite_eq_right h, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
        ∑ g, artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g * D g
      = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g) * D g := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g) * D σ := Finset.sum_congr rfl fun g _ => h1 g
    _ = (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          ∑ g, artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g) * D σ := by
        rw [← Finset.sum_mul, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = (Fintype.card G : ℂ) * D σ := by rw [hsum]

theorem diff_has_deriv_deriv_ne_zero_lem {H : Type*} [Group H] (ψ : H →* ℂˣ) : coreArithmeticDef_2070 ψ = 0 ∨ coreArithmeticDef_2070 ψ = 1 := by
  unfold coreArithmeticDef_2070
  split_ifs <;> simp

theorem deriv_eq_of_diff_has_deriv_lem_2 {F E L : ℂ → ℂ} {L' s : ℂ} {t : ℕ} (ht : t = 0 ∨ t = 1) (hs : 1 < s.re)
    (hL : HasDerivAt L L' s) (hE : DifferentiableAt ℂ E s) (h_step_hyp_4904 : E s ≠ 0)
    (hF : ∀ z : ℂ, 1 < z.re → F z = (z - 1) ^ t * Complex.exp (L z)) :
    deriv (fun z => F z * E z) s / (F s * E s) = (t : ℂ) / (s - 1) + L' + deriv E s / E s := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hX : Complex.exp (L s) ≠ 0 := Complex.exp_ne_zero _
  have hU : (fun z => F z * E z) =ᶠ[nhds s]
      fun z => (z - 1) ^ t * Complex.exp (L z) * E z := by
    have : ∀ᶠ z in nhds s, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [this] with z hz
    rw [hF z hz]
  have hd := ((((hasDerivAt_id s).sub_const 1).pow t).mul hL.cexp).mul hE.hasDerivAt
  rw [(hd.congr_of_eventuallyEq hU).deriv, hF s hs]
  simp only [Pi.pow_apply, Pi.mul_apply, id]
  rcases ht with rfl | rfl
  · simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, one_mul, zero_div]
    field_simp
  · simp only [pow_one, Nat.cast_one, one_mul, mul_one, Nat.sub_self, pow_zero]
    field_simp

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem artin_galois_exists_lem_814 (φ : M →+* ℂ) : ∃ τ : Gal(M/ℚ), ComplexEmbedding.IsConj φ τ := by
  by_cases h : ComplexEmbedding.IsReal φ
  · exact ⟨1, ComplexEmbedding.isConj_one_iff.2 h⟩
  · refine InfinitePlace.exists_isConj_of_isRamified (k := ℚ) ?_
    rw [InfinitePlace.isRamified_iff]
    exact ⟨InfinitePlace.isComplex_mk_iff.2 h,
      InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (Subsingleton.elim _ _))⟩

end ArtinDedekindLSeries.WittSubspaceNs1140.ArtinGaloisNs2638

namespace ArtinDedekindLSeries.WittSubspaceNs1140

open NumberField Complex ArtinGaloisNs2638

attribute [local instance] ArtinGaloisNs2638.artinGaloisDef_358 ArtinGaloisNs2638.artinGaloisDef_1154

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem artin_galois_nonempty_lem (hH : DiffNormStruct) (hR : InfPlaceGaloisIdealStruct) (IsConvexMeasureExistsPred82 : DedekindZetaDiscrDiffStruct)
    (h_step_hyp_3308 : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf) (h_step_hyp_36616 : FinrankStruct152) (val_fld_5022 : CardSumStruct2) (hMI : CardSumStruct12) :
    Nonempty (ConvexMeasureNs50 (AnalyticZeroFree.idealDiscrPrimeDef M)) := by
  choose F h_diff_hyp_104 h_eq_hyp_8116 polynomialRingsDef_1176 MatrixLinearNs502 h_step_hyp_11026 using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    norm_le_of_diff_lem_4 hH hR k.1 k.2
  choose E hE using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    CoreArithmeticNs70.deriv_sum_lt_of_diff_norm_lem hR k.1 k.2
  choose h_tot_deg_le_hyp_34 h_step_hyp_4904 h_step_hyp_52368 h_step_hyp_19198 h_step_hyp_53932 using hE
  choose polynomialRingsDef_178 h_mem_hyp_680 using h_step_hyp_52368
  choose IsSumEqPred54 h_step_hyp_39136 h_step_hyp_19502 using h_step_hyp_19198
  choose CoreArithmeticNs2082 val_fld_4704 using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    CoreArithmeticNs70.norm_le_lem_542 (artinGaloisDef_1276 k.1 k.2)
  obtain ⟨φ⟩ := (inferInstance : Nonempty (M →+* ℂ))
  obtain ⟨τ, hτ⟩ := artin_galois_exists_lem_814 φ
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ k (t : ℝ), Real.exp (-CoreArithmeticNs2082 k) * IsSumEqPred54 k ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖ := by
    intro k t
    have core_arithmetic_eq_of_has_deriv_lem_2 : (2 + t * I : ℂ).re = 2 := by simp
    rw [norm_mul, h_eq_hyp_8116 k _ (by rw [core_arithmetic_eq_of_has_deriv_lem_2]; norm_num), norm_mul, Complex.norm_exp]
    have h1 : 1 ≤ ‖(2 + t * I - 1 : ℂ) ^ coreArithmeticDef_2070 k.2‖ := by
      rw [norm_pow]
      apply one_le_pow₀
      have h := Complex.abs_re_le_norm (2 + t * I - 1 : ℂ)
      have h' : (2 + t * I - 1 : ℂ).re = 1 := by simp; norm_num
      rw [h', abs_one] at h
      exact h
    have h2 : Real.exp (-CoreArithmeticNs2082 k) ≤ Real.exp (repSumDef (artinGaloisDef_1276 k.1 k.2) (2 + t * I)).re := by
      apply Real.exp_le_exp.2
      have := val_fld_4704 k (2 + t * I) (by rw [core_arithmetic_eq_of_has_deriv_lem_2])
      have := Complex.abs_re_le_norm (repSumDef (artinGaloisDef_1276 k.1 k.2) (2 + t * I))
      have := neg_abs_le (repSumDef (artinGaloisDef_1276 k.1 k.2) (2 + t * I)).re
      linarith
    have h3 := h_step_hyp_19502 k (2 + t * I) (by rw [core_arithmetic_eq_of_has_deriv_lem_2])
    calc Real.exp (-CoreArithmeticNs2082 k) * IsSumEqPred54 k
        ≤ (1 * Real.exp (repSumDef (artinGaloisDef_1276 k.1 k.2) (2 + t * I)).re) * ‖E k (2 + t * I)‖ := by
          rw [one_mul]; exact mul_le_mul h2 h3 (h_step_hyp_39136 k).le (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
          (norm_nonneg _)
  have h_step_hyp_7750 : ∀ k, 0 < Real.exp (-CoreArithmeticNs2082 k) * IsSumEqPred54 k := fun k => mul_pos (Real.exp_pos _) (h_step_hyp_39136 k)
  obtain ⟨C, val_fld_5594, hCF, h_step_hyp_41544⟩ : ∃ C : ℝ, 0 < C ∧ (∀ k, |polynomialRingsDef_1176 k| * |polynomialRingsDef_178 k| ≤ C) ∧
      ∀ k, (Real.exp (-CoreArithmeticNs2082 k) * IsSumEqPred54 k)⁻¹ ≤ C := by
    have hnn : ∀ k, 0 ≤ |polynomialRingsDef_1176 k| * |polynomialRingsDef_178 k| + (Real.exp (-CoreArithmeticNs2082 k) * IsSumEqPred54 k)⁻¹ := fun k =>
      add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.2 (h_step_hyp_7750 k).le)
    have h_abs_hyp_36 : ∀ k, |polynomialRingsDef_1176 k| * |polynomialRingsDef_178 k| + (Real.exp (-CoreArithmeticNs2082 k) * IsSumEqPred54 k)⁻¹ ≤
        ∑ k, (|polynomialRingsDef_1176 k| * |polynomialRingsDef_178 k| + (Real.exp (-CoreArithmeticNs2082 k) * IsSumEqPred54 k)⁻¹) := fun k =>
      Finset.single_le_sum (f := fun k => |polynomialRingsDef_1176 k| * |polynomialRingsDef_178 k| + (Real.exp (-CoreArithmeticNs2082 k) * IsSumEqPred54 k)⁻¹)
        (fun k _ => hnn k) (Finset.mem_univ k)
    have hS : 0 ≤ ∑ k, (|polynomialRingsDef_1176 k| * |polynomialRingsDef_178 k| + (Real.exp (-CoreArithmeticNs2082 k) * IsSumEqPred54 k)⁻¹) :=
      Finset.sum_nonneg fun k _ => hnn k
    refine ⟨1 + ∑ k, (|polynomialRingsDef_1176 k| * |polynomialRingsDef_178 k| + (Real.exp (-CoreArithmeticNs2082 k) * IsSumEqPred54 k)⁻¹), by linarith,
      fun k => ?_, fun k => ?_⟩
    · have := h_abs_hyp_36 k
      have := inv_nonneg.2 (h_step_hyp_7750 k).le
      linarith
    · have := h_abs_hyp_36 k
      have := mul_nonneg (abs_nonneg (polynomialRingsDef_1176 k)) (abs_nonneg (polynomialRingsDef_178 k))
      linarith
  obtain ⟨B, h_sum_hyp_130⟩ : ∃ B : ℝ, ∀ k, MatrixLinearNs502 k ≤ B :=
    ⟨∑ k, |MatrixLinearNs502 k|, fun k => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |MatrixLinearNs502 k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k))⟩
  have diff_on_diff_exists_lem_8 : ∀ k {s : ℂ}, 1 < s.re → deriv (fun z => F k z * E k z) s / (F k s * E k s) =
      (coreArithmeticDef_2070 k.2 : ℂ) / (s - 1) + deriv (repSumDef (artinGaloisDef_1276 k.1 k.2)) s + deriv (E k) s / E k s :=
    fun k s hs => deriv_eq_of_diff_has_deriv_lem_2 (diff_has_deriv_deriv_ne_zero_lem k.2) hs
      (CoreArithmeticNs70.prime_spectrum_ideal_norm_ideal_prop_lem (artinGaloisDef_1276 k.1 k.2) hs).differentiableAt.hasDerivAt
      ((h_tot_deg_le_hyp_34 k) s) (h_step_hyp_4904 k s (by linarith)) (h_eq_hyp_8116 k)
  exact ⟨{
    idx := Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ)
    fn := fun k s => F k s * E k s
    coef := cardDef_52
    C := C
    B := B
    poly_nat_deg_le_of_diff_norm_lem := fun k => (h_diff_hyp_104 k).mul (h_tot_deg_le_hyp_34 k)
    prop_fld_1352 := fun k s hs => by
      obtain ⟨a, b, ha, hb, Ξ, h_step_hyp_60028, h_step_hyp_47190⟩ := artin_galois_lt_of_diff_lem hH hR k.1 k.2 (F k) (h_diff_hyp_104 k) (h_eq_hyp_8116 k) φ τ hτ
      have coeff_ne_zero_of_val_lem := zeta_lseries_prop_of_diff_lem hH hR IsConvexMeasureExistsPred82 h_step_hyp_3308 h_step_hyp_36616 k.1 k.2 (F k) (h_diff_hyp_104 k) (h_eq_hyp_8116 k) φ τ hτ a b ha hb Ξ h_step_hyp_60028
        h_step_hyp_47190 s hs.ne'
      rw [h_step_hyp_47190 s (by linarith)] at coeff_ne_zero_of_val_lem
      exact mul_ne_zero (right_ne_zero_of_mul coeff_ne_zero_of_val_lem) (h_step_hyp_4904 k s (by linarith))
    abelian_heights_le_lem_190 := fun k s hs => by
      have hX : (1 : ℝ) ≤ 1 + ‖s‖ := by have := norm_nonneg s; linarith
      have hF := h_step_hyp_11026 k s (by linarith)
      have hE := h_mem_hyp_680 k s hs
      have hp : (1 + ‖s‖) ^ MatrixLinearNs502 k ≤ (1 + ‖s‖) ^ B := Real.rpow_le_rpow_of_exponent_le hX (h_sum_hyp_130 k)
      have hp0 : 0 ≤ (1 + ‖s‖) ^ MatrixLinearNs502 k := Real.rpow_nonneg (by linarith) _
      have polynomial_rings_eq_lem_1442 : 0 ≤ (1 + ‖s‖) ^ B := Real.rpow_nonneg (by linarith) _
      show ‖F k s * E k s‖ ≤ C * (1 + ‖s‖) ^ B
      rw [norm_mul]
      calc ‖F k s‖ * ‖E k s‖ ≤ (|polynomialRingsDef_1176 k| * (1 + ‖s‖) ^ B) * |polynomialRingsDef_178 k| := by
            refine mul_le_mul ?_ (hE.trans (le_abs_self _)) (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) polynomial_rings_eq_lem_1442)
            calc ‖F k s‖ ≤ polynomialRingsDef_1176 k * (1 + ‖s‖) ^ MatrixLinearNs502 k := hF
              _ ≤ |polynomialRingsDef_1176 k| * (1 + ‖s‖) ^ MatrixLinearNs502 k := mul_le_mul_of_nonneg_right (le_abs_self _) hp0
              _ ≤ |polynomialRingsDef_1176 k| * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ = (|polynomialRingsDef_1176 k| * |polynomialRingsDef_178 k|) * (1 + ‖s‖) ^ B := by ring
        _ ≤ C * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_right (hCF k) polynomial_rings_eq_lem_1442
    lower := fun k t => by
      show 1 / C ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖
      refine le_trans ?_ (polynomial_rings_le_of_mvpoly_poly_lem_152 k t)
      exact (one_div_le val_fld_5594 (h_step_hyp_7750 k)).2 (by rw [one_div]; exact h_step_hyp_41544 k)
    prop_fld_1464 := artin_galois_eq_lem_4890
    core_arithmetic_eq_lem_24118 := fun σ s hs => by
      show HasSum _ (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, cardDef_52 σ k * (deriv (fun z => F k z * E k z) s / (F k s * E k s)))
      convert (CoreArithmeticNs70.ArtinGaloisNs1190.artin_galois_prop_lem_1742 σ hs).hasSum using 1
      change _ = sumGaloisDef σ s
      have hs1 : s - 1 ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have hk : ∀ ψ : Subgroup.zpowers σ →* ℂˣ,
          deriv (fun z => F ⟨_, ψ⟩ z * E ⟨_, ψ⟩ z) s / (F ⟨_, ψ⟩ s * E ⟨_, ψ⟩ s) =
            (coreArithmeticDef_2070 ψ : ℂ) / (s - 1) -
              ∑ g, artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g * sumGaloisDef g s := by
        intro ψ
        have h := h_step_hyp_53932 ⟨_, ψ⟩ s hs
        rw [diff_on_diff_exists_lem_8 ⟨_, ψ⟩ hs]
        dsimp only at h ⊢
        linear_combination h
      rw [card_prop_of_sum_lem_2 σ]
      simp only [hk]
      have e1 : ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
          starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card Gal(M/ℚ) : ℂ) *
            ((coreArithmeticDef_2070 ψ : ℂ) / (s - 1) -
              ∑ g, artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g * sumGaloisDef g s) =
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
            starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (coreArithmeticDef_2070 ψ : ℂ)) /
              ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
            ∑ g, artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g * sumGaloisDef g s) /
              (Fintype.card Gal(M/ℚ) : ℂ) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        field_simp
      have h2 := card_sum_eq_lem_18 val_fld_5022 hMI σ (fun g => sumGaloisDef g s)
        (fun x => CoreArithmeticNs70.artin_galois_eq_lem_9432 σ x s)
      beta_reduce at h2
      rw [e1, artin_galois_eq_of_sum_lem_42, h2]
      field_simp
      ring }⟩

end ArtinDedekindLSeries.WittSubspaceNs1140
