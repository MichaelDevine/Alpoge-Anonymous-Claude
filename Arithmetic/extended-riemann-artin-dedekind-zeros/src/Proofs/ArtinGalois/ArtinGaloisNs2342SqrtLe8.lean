module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ConvexMeasure.ArtinGaloisNs2342LogCardLe
public import Proofs.ArtinGalois.ArtinGaloisNs2342FinrankLogEq
public import Proofs.CoreArithmetic.ArtinGaloisNs2342CoreArithmeticLe
public import Proofs.ArtinGalois.ArtinGaloisNs498Eq8
public import Proofs.ArtinGalois.ArtinGaloisNs3036LinIndepEq
public import Proofs.ArtinGalois.QuantitativeSumMem1366

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs2342

theorem sqrt_le_lem_8 {u v : ℝ} (core_arithmetic_eq_lem_15176 : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < u + v)]

theorem convex_measure_le_lem_214 {t I x S : ℝ} (hI : 0 ≤ I) (hx : 0 ≤ x) (h : t ≤ I * (x ^ 2 * S)) :
    Real.sqrt t ≤ Real.sqrt I * (x * Real.sqrt S) := by
  have e : Real.sqrt I * (x * Real.sqrt S) = Real.sqrt (I * (x ^ 2 * S)) := by
    rw [Real.sqrt_mul hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
  rw [e]
  exact Real.sqrt_le_sqrt h

end ArtinDedekindLSeries.ArtinGaloisNs2342

namespace ArtinDedekindLSeries

open MeasureTheory
open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem ArtinGaloisNs1672.artin_galois_prop_lem_2758 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ v : R.supp → Fin ArtinGaloisNs846.I → SchemesCurvesNs564.ConvexMeasureNs1294 L, (∀ p b, (R.L' p).IsArtinGaloisExistsPred552 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.card_le_lem_296 p.1) (v p b)) →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) +
          ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172) ≤
        ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ 5 * Real.sqrt ArtinGaloisNs846.I := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c2, norm_le_lem_26⟩ := ArtinGaloisNs498.val_eq_lem_8 (L := L) β₀ A a K₀ Q cH
  refine ⟨max 4 c2, fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  have h_eq_hyp_1426 : 4 ≤ h_le_hyp_6298 := le_trans (le_max_left _ _) h_le_hyp_5986
  obtain ⟨core_arithmetic_le_lem_5742, hx2⟩ := norm_le_lem_26 h_le_hyp_6298 (le_trans (le_max_right _ _) h_le_hyp_5986) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := by linarith
  obtain ⟨PolynomialRingsNs1206, h_step_hyp_4904⟩ : ∃ PolynomialRingsNs1206 : ℝ, PolynomialRingsNs1206 = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs3124, h_diff_hyp⟩ : ∃ CoreArithmeticNs3124 : ℝ,
      CoreArithmeticNs3124 = 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := ⟨_, rfl⟩
  obtain ⟨core_arithmetic_le_lem_5916, -, hx3⟩ := ArtinGaloisNs2342.core_arithmetic_le_lem_4210 d (max 1 PolynomialRingsNs1206) (max 1 CoreArithmeticNs3124) (Real.log K₀) core_arithmetic_eq_lem_3242
    (le_max_left _ _) (le_max_left _ _) (Real.log_natCast_nonneg K₀)
  refine ⟨max (max core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916) 16, fun ArtinGaloisNs846 R hx v core_arithmetic_eq_lem_15176 X artinGaloisDef_1172 h_ideal_le_hyp_2 => ?_⟩
  haveI := ArtinGaloisNs846.val_fld_724
  have h_le_hyp_8630 : core_arithmetic_le_lem_5742 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_le_hyp_3644 : core_arithmetic_le_lem_5916 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_step_hyp_55622 : (16 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, h_step_hyp_57378, -⟩ := hx2 ArtinGaloisNs846 R h_le_hyp_8630
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have hx0 : (0 : ℝ) < ArtinGaloisNs846.x := by linarith
  have h_le_hyp_3590 : 0 ≤ Real.log ArtinGaloisNs846.x := Real.log_nonneg hx1
  have h_log_lt_hyp_16 : 0 < Real.log ArtinGaloisNs846.x := Real.log_pos (by linarith)
  have h_step_hyp_15620 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hcc : 1 ≤ c := le_trans R.prop_fld_356 R.prop_fld_2240
  have hT : (100 : ℝ) ≤ ArtinGaloisNs846.sc.T := ArtinGaloisNs846.sc.artin_galois_le_lem_1846
  have h_mem_hyp_1064 : ArtinGaloisNs846.sc.T ≤ ArtinGaloisNs846.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have h_le_hyp_9990 : ArtinGaloisNs846.sc.T ≤ ArtinGaloisNs846.h := le_trans h_mem_hyp_1064 ArtinGaloisNs846.prime_val_lt_lem_2.prop_fld_1688
  have hh : 0 < ArtinGaloisNs846.h := by linarith
  have h_mem_hyp_2814 : ArtinGaloisNs846.h ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_le_hyp_13990 : ArtinGaloisNs846.h ≤ ArtinGaloisNs846.sc.lo :=
    le_trans h_mem_hyp_2814 (le_trans (le_self_pow₀ (by nlinarith) (by omega)) ArtinGaloisNs846.prime_val_lt_lem_2.convex_measure_le_lem_1784)
  have h_le_hyp_3136 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.lo := by linarith
  have ha0 : 0 < ArtinGaloisNs846.a₀ := by show 0 < ArtinGaloisNs846.h * ArtinGaloisNs846.x; exact mul_pos hh hx0
  have h_log_le_hyp_370 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 + 1 := by
    unfold ArtinGaloisNs692.mvpolyPolyMvpolyDef_106; exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have h_le_hyp_3894 : 1 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by unfold ArtinGaloisNs692.mvpolyPolyMvpolyDef_106; exact Nat.ceil_pos.mpr (mul_pos hx0 (pow_pos h_log_lt_hyp_16 2))
  have h_le_hyp_2516 : (1 : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by exact_mod_cast h_le_hyp_3894
  have h_norm_lt_hyp_98 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_4.pos
  have h_step_hyp_35230 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
  have val_fld_2826 : 1 ≤ PolynomialRingsNs1206 := by
    have ha := R.prop_fld_306
    have h_le_hyp_11060 : (1 : ℝ) ≤ cH := by exact_mod_cast R.prop_fld_356
    rw [h_step_hyp_4904]; nlinarith
  have hxq : ArtinGaloisNs846.x ≤ (R.q₀ : ℝ) :=
    calc ArtinGaloisNs846.x = ArtinGaloisNs846.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ArtinGaloisNs846.x ^ PolynomialRingsNs1206 := Real.rpow_le_rpow_of_exponent_le hx1 val_fld_2826
      _ ≤ R.q₀ := by rw [h_step_hyp_4904]; exact R.prop_fld_724
  have h_log_le_hyp_652 : 2 ≤ Real.log R.q₀ := by
    rw [Real.le_log_iff_exp_le h_norm_lt_hyp_98]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h_log_lt_hyp_62 : 0 ≤ Real.log R.q₀ := by linarith
  have h_log_le_hyp_668 : Real.log R.q₀ ≤ Real.log 2 + max 1 PolynomialRingsNs1206 * Real.log ArtinGaloisNs846.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * ArtinGaloisNs846.x ^ PolynomialRingsNs1206) :=
      Real.log_le_log h_norm_lt_hyp_98 (by rw [h_step_hyp_4904]; exact R.prop_fld_2394)
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have := mul_le_mul_of_nonneg_right (le_max_right 1 PolynomialRingsNs1206) h_le_hyp_3590
    linarith
  have h_le_hyp_9648 : (100 : ℝ) ≤ R.Z := R.prop_fld_1142
  have h_log_le_hyp_792 : 0 ≤ Real.log R.Z := Real.log_nonneg (by linarith)
  have h_log_le_hyp_1012 : Real.log R.Z ≤ max 1 CoreArithmeticNs3124 * Real.log ArtinGaloisNs846.x := by
    have h1 := Real.log_le_log (by linarith) R.schemes_curves_le_lem_160
    rw [Real.log_rpow hx0] at h1
    have h2 : (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * Real.log ArtinGaloisNs846.x ≤
        max 1 CoreArithmeticNs3124 * Real.log ArtinGaloisNs846.x :=
      mul_le_mul_of_nonneg_right (by rw [← h_diff_hyp]; exact le_max_right 1 CoreArithmeticNs3124) h_le_hyp_3590
    push_cast at h1 h2 ⊢
    linarith
  have h_log_le_hyp_22 : ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 ≤ R.Z := by
    have h3 : ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 3 := by
      have : Real.log ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 2 := pow_le_pow_left₀ h_le_hyp_3590 h_step_hyp_15620 2
      calc ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ 2 := mul_le_mul_of_nonneg_left this hx0.le
        _ = ArtinGaloisNs846.x ^ 3 := by ring
    have h4 : ArtinGaloisNs846.x ^ (3 : ℕ) ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      have := R.prop_fld_306
      push_cast
      linarith
    have h5 : ArtinGaloisNs846.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hx0 _).le (one_le_pow₀ h_step_hyp_35230)) R.card_le_fld_14
    linarith
  have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast R.prime_fld.pos
  have h_log_le_hyp_1176 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have h_log_hyp_392 : Real.log (Q : ℝ) ≤ Real.log K₀ := Real.log_le_log h_lt_hyp_742 (by exact_mod_cast R.prop_fld_1034)
  have h_step_hyp_47926 := hx3 ArtinGaloisNs846.x h_le_hyp_3644 (Real.log R.q₀) (Real.log R.Z) ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (Real.log Q) h_log_lt_hyp_62 h_log_le_hyp_668 h_log_le_hyp_792 h_log_le_hyp_1012
    (Nat.cast_nonneg _) h_log_le_hyp_370 h_log_le_hyp_1176 h_log_hyp_392
  have h_eq_hyp_292 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n := by simp [ArtinGaloisNs1672.q']
  have h_le_hyp_7746 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have h_step_hyp_3212 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.lo ^ 3 := one_le_pow₀ h_le_hyp_3136
  have h_step_hyp_25678 : (R.q' : ℝ) * ArtinGaloisNs846.sc.lo ^ 3 ≤ ArtinGaloisNs846.q := by rw [h_eq_hyp_292]; exact R.prop_fld_1184
  have h_norm_le_hyp_102 : (R.q' : ℝ) ≤ ArtinGaloisNs846.q := by nlinarith
  have h_log_le_hyp_574 : Real.log R.q' ≤ Real.log ArtinGaloisNs846.q := Real.log_le_log h_le_hyp_7746 h_norm_le_hyp_102
  have h_log_hyp_70 : Real.log ArtinGaloisNs846.q ≤ 2 * ArtinGaloisNs846.x ^ 2 := ArtinGaloisNs846.log_eventually_lem_2
  have hN : (ArtinGaloisNs846.N : ℝ) ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin ArtinGaloisNs846.N)))
      (t := (Finset.univ : Finset (Fin ArtinGaloisNs846.I))) (f := ArtinGaloisNs846.core_arithmetic_eq_lem_17920) (by intro x _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have h' : (ArtinGaloisNs846.N : ℝ) = ∑ b : Fin ArtinGaloisNs846.I,
        (((Finset.univ.filter fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b).card : ℕ) : ℝ) := by exact_mod_cast h
    rw [h']
    calc ∑ b : Fin ArtinGaloisNs846.I, (((Finset.univ.filter fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b).card : ℕ) : ℝ)
        ≤ ∑ _b : Fin ArtinGaloisNs846.I, ArtinGaloisNs846.x := Finset.sum_le_sum fun b _ => ArtinGaloisNs846.card_le_fld_10 b
      _ = ArtinGaloisNs846.I * ArtinGaloisNs846.x := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpc : (R.poly_coeff_mem_of_mvpoly_lem : ℝ) ≤ 3 * Real.log R.q₀ := by
    unfold ArtinGaloisNs1672.poly_coeff_mem_of_mvpoly_lem ArtinGaloisNs1672.schemeSchemeDef_22 ArtinGaloisNs1672.coreArithmeticDef_826
    have hη : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004
    have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.val_fld_2190
    exact convex_measure_le_lem_2990 (div_pos hη (by linarith))
      (le_trans (div_le_self hη.le hM) (le_trans ArtinGaloisNs846.prop_fld_1322 (by norm_num))) h_log_le_hyp_652
  have hI0 : (0 : ℝ) ≤ ArtinGaloisNs846.I := Nat.cast_nonneg _
  have h_le_hyp_9248 : (Fintype.card R.ArtinGaloisNs1844 : ℝ) + ArtinGaloisNs846.I ≤ ArtinGaloisNs846.I * (ArtinGaloisNs846.x + 3 * Real.log R.q₀ + 1) := by
    have : Fintype.card R.ArtinGaloisNs1844 = ArtinGaloisNs846.N + ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem := by
      simp [ArtinGaloisNs1672.ArtinGaloisNs1844, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [this]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hpc hI0
    linarith
  have h_le_hyp_12744 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) = d := by rw [hd, ArtinGaloisNs3036.galois_finrank_card_eq_lem_4 ArtinGaloisNs846.w.toConvexMeasureReductionNs]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * d * (ArtinGaloisNs846.x + 3 * Real.log R.q₀ + 1) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; have := mul_nonneg core_arithmetic_exists_lem_828 (by linarith : (0 : ℝ) ≤ ArtinGaloisNs846.x + 3 * Real.log R.q₀ + 1); linarith
  have h_eq_hyp_6070 : ((Fintype.card R.ArtinGaloisNs1844 : ℝ) + ArtinGaloisNs846.I) * (d * (2 * ArtinGaloisNs846.x ^ 2)) ≤ ArtinGaloisNs846.I * (ArtinGaloisNs846.x ^ 2 * S) := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_9248 (mul_nonneg core_arithmetic_exists_lem_828 (by positivity : (0 : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ 2))
    rw [hS]; linarith
  have hP0 : (0 : ℝ) ≤ Fintype.card R.ArtinGaloisNs1844 := Nat.cast_nonneg _
  have hUp : MatrixLinearNs1134 fun o => ((fun k => X k o), fun b => artinGaloisDef_1172 b o) := h_ideal_le_hyp_2
  have h_step_hyp_39754 : MatrixLinearNs1134 (fun o b => artinGaloisDef_1172 b o) := convex_measure_eq_lem_7358 (E := fun o k => X k o) hUp
  have h_step_hyp_742 : ∀ b, MatrixLinearNs1134 (artinGaloisDef_1172 b) := fun b => ((convex_measure_iff_lem_316 (E := fun b o => artinGaloisDef_1172 b o)).1 h_step_hyp_39754).1 b
  let e : (R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) × (Fin ArtinGaloisNs846.I → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') ≃
      (R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) × (Fin ArtinGaloisNs846.I → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) ArtinGaloisNs846.q (-core_arithmetic_iff_lem_206 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z.2 (R.absDef_362 k))), z.2)
      invFun := fun z => (fun k => z.1 k - zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) ArtinGaloisNs846.q (-core_arithmetic_iff_lem_206 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z.2 (R.absDef_362 k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have h_mem_hyp_2146 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o) (fun o b => artinGaloisDef_1172 b o)) := convex_measure_eq_lem_4042 hUp e
  have h_mem_hyp_3324 : MatrixLinearNs1134 (fun o k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o) := convex_measure_eq_lem_6298 h_mem_hyp_2146
  have h_step_hyp_28282 : norm_integral_eq_of_measurable_lem (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ^ 2 = R.logCardDef := by
    unfold ArtinGaloisNs1672.CoreArithmeticNs1604
    rw [convex_measure_eq_lem_5852 h_mem_hyp_3324.1, log_card_eq_lem_12 h_mem_hyp_3324]
    unfold ArtinGaloisNs1672.logCardDef
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have h_step_hyp_31176 : R.logCardDef ≤ ArtinGaloisNs846.I * (ArtinGaloisNs846.x ^ 2 * S) := by
    unfold ArtinGaloisNs1672.logCardDef
    rw [h_le_hyp_12744]
    have h1 := mul_le_mul_of_nonneg_left h_log_hyp_70 (mul_nonneg hP0 core_arithmetic_exists_lem_828)
    have h0 := mul_nonneg hI0 (mul_nonneg core_arithmetic_exists_lem_828 (by positivity : (0 : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ 2))
    linarith
  have h_mem_hyp_3406 : norm_integral_eq_of_measurable_lem (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ≤ Real.sqrt ArtinGaloisNs846.I * (ArtinGaloisNs846.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (R.CoreArithmeticNs1604 X artinGaloisDef_1172))]
    exact ArtinGaloisNs2342.convex_measure_le_lem_214 hI0 hx0.le (by rw [h_step_hyp_28282]; exact h_step_hyp_31176)
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (fun o => ((fun b => zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Q ^ R.r') (ArtinGaloisNs846.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o)),
      fun k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o)) (fun o => ((fun k => X k o), fun b => artinGaloisDef_1172 b o)) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have h_le_hyp_11880 : ∀ b, artinGaloisDef_1172 b ω = artinGaloisDef_1172 b ω' := fun b => congrFun h2 b
    simp only [ArtinGaloisNs1672.artinGaloisDef_902, AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.zmodDef_188, AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, hX, h_le_hyp_11880]
  have hL2 : Loc (fun o => ((fun b => zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Q ^ R.r') (ArtinGaloisNs846.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o)),
      fun k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o)) := by
    obtain ⟨I, hI⟩ := hUp.1
    exact ⟨I, fun ω ω' hω => h_eq_hyp_9734 ω ω' (hI hω)⟩
  have hcard : Real.log (Fintype.card ((R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) × (Fin ArtinGaloisNs846.I → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'))) =
      Fintype.card R.ArtinGaloisNs1844 * (Fintype.card ArtinGaloisNs846.w.D * Real.log ArtinGaloisNs846.q) +
        ArtinGaloisNs846.I * (Fintype.card ArtinGaloisNs846.w.D * Real.log R.q') := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
    try ring
  have h_step_hyp_19752 : norm_integral_eq_of_measurable_lem (R.MatrixLinearNs1124 X artinGaloisDef_1172) ^ 2 ≤ ArtinGaloisNs846.I * (ArtinGaloisNs846.x ^ 2 * S) := by
    unfold ArtinGaloisNs1672.MatrixLinearNs1124
    rw [convex_measure_eq_lem_5852 hL2]
    refine le_trans (log_card_sum_le_lem_82 hUp.1 h_eq_hyp_9734) ?_
    rw [log_card_eq_lem_12 hUp, hcard, h_le_hyp_12744]
    have e1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_log_hyp_70 core_arithmetic_exists_lem_828) hP0
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_log_le_hyp_574.trans h_log_hyp_70) core_arithmetic_exists_lem_828) hI0
    linarith only [e1, e2, h_eq_hyp_6070]
  have val_fld_2760 : norm_integral_eq_of_measurable_lem (R.MatrixLinearNs1124 X artinGaloisDef_1172) ≤ Real.sqrt ArtinGaloisNs846.I * (ArtinGaloisNs846.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (R.MatrixLinearNs1124 X artinGaloisDef_1172))]
    exact ArtinGaloisNs2342.convex_measure_le_lem_214 hI0 hx0.le h_step_hyp_19752
  have hwt : ∀ p : CoreArithmeticNs226 L, 0 ≤ ArtinGaloisNs846.w.galoisLogCardDef p := fun p => by
    simp only [Ext.galoisLogCardDef]
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_abs_le_hyp_186 : ∀ p ∈ R.card_le_of_mvpoly_poly_lem_20, (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    intro p hp
    have hK : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact h.2
    · have := R.prop_fld_1034; omega
  have hmn : ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ≤ R.sc'.n := by rw [R.n'_eq]; unfold ArtinGaloisNs692.mvpolyPolyMvpolyDef_106; exact Nat.ceil_mono h_log_le_hyp_22
  obtain ⟨ConvexMeasureNs1340, h_step_hyp_33862⟩ : ∃ ConvexMeasureNs1340 : ℝ, ConvexMeasureNs1340 = Real.sqrt (d * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.Z + 1) := ⟨_, rfl⟩
  have h_eq_zero_hyp_18 : 0 ≤ d * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.Z + 1 := by
    exact add_nonneg (mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 (Nat.cast_nonneg ArtinGaloisNs846.mvpolyPolyMvpolyDef_106)) h_log_le_hyp_792) zero_le_one
  have matrix_linear_exists_lem_288 : ∀ p ∈ R.card_le_of_mvpoly_poly_lem_20, norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) ≤
      ArtinGaloisNs846.card_le_lem_296 p.1 * (Real.sqrt ArtinGaloisNs846.I * (ConvexMeasureNs1340 + ArtinGaloisNs846.x * Real.sqrt S)) := by
    intro p hp
    have h_step_hyp_29356 : (5 : ℝ) ≤ (p.1.1.P : ℕ) := by exact_mod_cast (R.pl p.1 p.2).core_arithmetic_le_lem_6742
    have hP0 : (0 : ℝ) < (p.1.1.P : ℕ) := by linarith only [h_step_hyp_29356]
    have h_eq_hyp_4822 : 0 < ArtinGaloisNs846.card_le_lem_296 p.1 := by
      unfold ArtinGaloisNs692.card_le_lem_296; exact div_pos (mul_pos (by linarith only [h_le_hyp_2516]) ha0) hP0
    have h_step_hyp_2238 := R.prop_fld_1178 p.1 p.2
    have hZT : R.Z ≤ R.sc'.T :=
      le_trans (le_self_pow₀ (by linarith only [h_le_hyp_9648] : (1 : ℝ) ≤ R.Z) (by omega : h_le_hyp_6298 ≠ 0)) h_step_hyp_2238.2.1
    have h_step_hyp_48522 : (R.L' p).g.β ≤ ArtinGaloisNs846.card_le_lem_296 p.1 := by
      show (R.pl p.1 p.2).g.β ≤ _
      rw [R.prop_fld_414, R.β_eq]
      unfold ArtinGaloisNs692.card_le_lem_296 ArtinGaloisNs692.a₀
      have h_eq_hyp_1520 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
        have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h_abs_le_hyp_186 p hp
        exact le_trans this (pow_le_pow_right₀ h_step_hyp_35230 (by norm_num))
      have hhx : 0 < ArtinGaloisNs846.h * ArtinGaloisNs846.x := mul_pos hh hx0
      calc ArtinGaloisNs846.h * ArtinGaloisNs846.x / (R.q₀ : ℝ) ^ 3 ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hhx.le hP0 h_eq_hyp_1520
        _ ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * (ArtinGaloisNs846.h * ArtinGaloisNs846.x) / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_left hhx.le h_le_hyp_2516) hP0.le
    have core_arithmetic_prop_lem_2528 : ∀ b, ArtinGaloisNs2378 ArtinGaloisNs846.w R.sc' R.matrixDef_284 R.B' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) := fun b => by
      obtain ⟨-, -, -, hon, -⟩ := core_arithmetic_eq_lem_15176 p b
      exact ⟨h_le_hyp_3894, hmn, (R.L' p).g, (R.L' p).exp_eventually_lem_18, (R.L' p).prop_fld_2382, hon⟩
    have hb : ∀ b, norm_integral_eq_of_measurable_lem ((R.L' p).A • R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) R.q' (artinGaloisDef_1172 b)) ^ 2 ≤
        ArtinGaloisNs846.card_le_lem_296 p.1 ^ 2 * (d * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.Z + 1) := by
      intro b
      obtain ⟨-, -, hAv, hon, -⟩ := core_arithmetic_eq_lem_15176 p b
      have := ArtinGaloisNs2342.log_card_le_lem_196 (R.L' p) R.prop_fld_838 hZT h_eq_hyp_4822 hon h_le_hyp_3894 hmn hAv h_step_hyp_48522 h_step_hyp_57378 (h_step_hyp_742 b)
      rw [hd]; exact this
    have hy : ∀ b, ConvexMeasureConeNs14 ((R.L' p).A • R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) R.q' (artinGaloisDef_1172 b)) := fun b =>
      (R.ℛ.coreArithmeticDef_824 (artinGaloisDef_1172 b) (core_arithmetic_prop_lem_2528 b) h_step_hyp_57378 (h_step_hyp_742 b)).smul _
    have hf : ∀ b, ConvexMeasureConeNs2 (artinGaloisDef_1172 b) ((R.L' p).A • R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) R.q' (artinGaloisDef_1172 b)) := fun b =>
      ArtinGaloisNs2342.convex_measure_eq_lem_7566 ArtinGaloisNs846.w (R.ℛ.fix (artinGaloisDef_1172 b) (core_arithmetic_prop_lem_2528 b) h_step_hyp_57378 (h_step_hyp_742 b)) _
    have prod_prop_lem := ArtinGaloisNs2342.sum_eq_lem_1196 ArtinGaloisNs846.w (X := artinGaloisDef_1172) h_step_hyp_39754
      (fun b => (R.L' p).A • R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) R.q' (artinGaloisDef_1172 b)) hy hf
    have h_step_hyp_17274 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun b => (R.L' p).A • R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) R.q' (artinGaloisDef_1172 b)) ≤
        ArtinGaloisNs846.card_le_lem_296 p.1 * (Real.sqrt ArtinGaloisNs846.I * ConvexMeasureNs1340) := by
      apply ArtinGaloisNs2342.sqrt_le_lem_8
        (mul_nonneg h_eq_hyp_4822.le (mul_nonneg (Real.sqrt_nonneg _) (by rw [h_step_hyp_33862]; exact Real.sqrt_nonneg _)))
      rw [prod_prop_lem]
      calc ∑ b, norm_integral_eq_of_measurable_lem ((R.L' p).A • R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) R.q' (artinGaloisDef_1172 b)) ^ 2
          ≤ ∑ _b : Fin ArtinGaloisNs846.I, ArtinGaloisNs846.card_le_lem_296 p.1 ^ 2 * (d * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.Z + 1) :=
            Finset.sum_le_sum fun b _ => hb b
        _ = (ArtinGaloisNs846.card_le_lem_296 p.1 * (Real.sqrt ArtinGaloisNs846.I * ConvexMeasureNs1340)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
              Real.sq_sqrt hI0, h_step_hyp_33862, Real.sq_sqrt h_eq_zero_hyp_18]
            ring
    calc norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)
        ≤ norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun b => (R.L' p).A • R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) R.q' (artinGaloisDef_1172 b)) +
            norm_integral_eq_of_measurable_lem ((ArtinGaloisNs846.card_le_lem_296 p.1).toNNReal • R.CoreArithmeticNs1604 X artinGaloisDef_1172) := ArtinGaloisNs2342.convex_measure_le_lem_1508 _ _
      _ ≤ ArtinGaloisNs846.card_le_lem_296 p.1 * (Real.sqrt ArtinGaloisNs846.I * ConvexMeasureNs1340) + ArtinGaloisNs846.card_le_lem_296 p.1 * (Real.sqrt ArtinGaloisNs846.I * (ArtinGaloisNs846.x * Real.sqrt S)) := by
            rw [convex_measure_eq_lem_6884, Real.coe_toNNReal _ h_eq_hyp_4822.le]
            exact add_le_add h_step_hyp_17274 (mul_le_mul_of_nonneg_left h_mem_hyp_3406 h_eq_hyp_4822.le)
      _ = ArtinGaloisNs846.card_le_lem_296 p.1 * (Real.sqrt ArtinGaloisNs846.I * (ConvexMeasureNs1340 + ArtinGaloisNs846.x * Real.sqrt S)) := by ring
  have h_sum_hyp_88 : ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 / ((p.1.1.P : ℕ) : ℝ) ≤
      2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) := by
    have h := ArtinGaloisNs2342.log_sum_le_lem_28 ArtinGaloisNs846.w (R.q₀ ^ 2) (R.card_le_of_mvpoly_poly_lem_20.map (Function.Embedding.subtype _))
      (by
        intro p hp
        obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hp
        exact h_abs_le_hyp_186 p' hp')
    rw [Finset.sum_map] at h
    have hl : Real.log (((R.q₀ ^ 2 : ℕ) : ℕ) : ℝ) = 2 * Real.log R.q₀ := by
      push_cast; rw [Real.log_pow]; norm_num
    rw [hl] at h
    exact h
  have h_step_hyp_52394 : ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 ≤ Real.log (Q : ℝ) := by
    have h := ArtinGaloisNs2342.log_sum_le_lem_58 ArtinGaloisNs846.w Q (R.artinGaloisDef_78.map (Function.Embedding.subtype _))
      (by
        intro p hp
        obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hp
        exact (Finset.mem_filter.1 hp').2)
    rw [Finset.sum_map] at h
    exact h
  have hK0 : 0 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ * (Real.sqrt ArtinGaloisNs846.I * (ConvexMeasureNs1340 + ArtinGaloisNs846.x * Real.sqrt S)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0.le) (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (by rw [h_step_hyp_33862]; exact Real.sqrt_nonneg _) (mul_nonneg hx0.le (Real.sqrt_nonneg _))))
  have h_step_hyp_51620 : ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) ≤
      2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) *
        (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ * (Real.sqrt ArtinGaloisNs846.I * (ConvexMeasureNs1340 + ArtinGaloisNs846.x * Real.sqrt S))) :=
    calc ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)
        ≤ ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 / ((p.1.1.P : ℕ) : ℝ) *
            (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ * (Real.sqrt ArtinGaloisNs846.I * (ConvexMeasureNs1340 + ArtinGaloisNs846.x * Real.sqrt S))) :=
          Finset.sum_le_sum fun p hp => by
            have h1 := mul_le_mul_of_nonneg_left (matrix_linear_exists_lem_288 p hp) (hwt p.1)
            unfold ArtinGaloisNs692.card_le_lem_296 at h1
            calc _ ≤ _ := h1
              _ = _ := by ring
      _ = (∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 / ((p.1.1.P : ℕ) : ℝ)) *
            (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ * (Real.sqrt ArtinGaloisNs846.I * (ConvexMeasureNs1340 + ArtinGaloisNs846.x * Real.sqrt S))) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_sum_hyp_88 hK0
  have h_step_hyp_22374 : 0 ≤ ArtinGaloisNs846.matrix_linear_mem_lem_514 := by unfold ArtinGaloisNs692.matrix_linear_mem_lem_514; exact mul_nonneg (by positivity) ha0.le
  have hQ : ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172) ≤
      Real.log (Q : ℝ) * (ArtinGaloisNs846.matrix_linear_mem_lem_514 * (Real.sqrt ArtinGaloisNs846.I * (ArtinGaloisNs846.x * Real.sqrt S))) := by
    rw [← Finset.sum_mul]
    have hu : norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172) ≤ ArtinGaloisNs846.matrix_linear_mem_lem_514 * (Real.sqrt ArtinGaloisNs846.I * (ArtinGaloisNs846.x * Real.sqrt S)) := by
      unfold ArtinGaloisNs1672.artinGaloisDef_656
      rw [convex_measure_eq_lem_6884, Real.coe_toNNReal _ h_step_hyp_22374]
      exact mul_le_mul_of_nonneg_left val_fld_2760 h_step_hyp_22374
    exact mul_le_mul h_step_hyp_52394 hu (convex_measure_eq_zero_lem_728 _) h_log_le_hyp_1176
  have hI' : 0 ≤ ArtinGaloisNs846.a₀ * Real.sqrt ArtinGaloisNs846.I := mul_nonneg ha0.le (Real.sqrt_nonneg _)
  calc ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172) +
        ∑ p ∈ R.artinGaloisDef_78, ArtinGaloisNs846.w.galoisLogCardDef p.1 * norm_integral_eq_of_measurable_lem (R.artinGaloisDef_656 X artinGaloisDef_1172)
      ≤ 2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) *
          (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ * (Real.sqrt ArtinGaloisNs846.I * (ConvexMeasureNs1340 + ArtinGaloisNs846.x * Real.sqrt S))) +
        Real.log (Q : ℝ) * (ArtinGaloisNs846.matrix_linear_mem_lem_514 * (Real.sqrt ArtinGaloisNs846.I * (ArtinGaloisNs846.x * Real.sqrt S))) := add_le_add h_step_hyp_51620 hQ
    _ = ArtinGaloisNs846.a₀ * Real.sqrt ArtinGaloisNs846.I *
          ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * (2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀)) *
              (Real.sqrt (d * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.Z + 1) +
                ArtinGaloisNs846.x * Real.sqrt (2 * d * (ArtinGaloisNs846.x + 3 * Real.log R.q₀ + 1))) +
            Real.log (Q : ℝ) * (2 * ArtinGaloisNs846.x ^ 2) * (ArtinGaloisNs846.x * Real.sqrt (2 * d * (ArtinGaloisNs846.x + 3 * Real.log R.q₀ + 1)))) := by
        rw [← hS, ← h_step_hyp_33862]; unfold ArtinGaloisNs692.matrix_linear_mem_lem_514; ring
    _ ≤ ArtinGaloisNs846.a₀ * Real.sqrt ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 5 := mul_le_mul_of_nonneg_left h_step_hyp_47926 hI'
    _ = ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ 5 * Real.sqrt ArtinGaloisNs846.I := by ring

end ArtinDedekindLSeries
