module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CombinatoricsGraphNs678MatrixLinearNs104
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1030CoreArithmeticEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1030

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

theorem convex_measure_eq_of_mono_lem_22 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (core_arithmetic_eq_zero_lem_46 : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : AbelianHeightsNs136.ConvexMeasureSitesNs2 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, witt_subspace_eq_zero_lem_174, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [witt_subspace_eq_zero_lem_174 j k hj, core_arithmetic_eq_zero_lem_46], fun j k coeff_ne_zero_of_val_lem => hsupp j k ?_⟩
  intro h0
  apply coeff_ne_zero_of_val_lem
  simp only [h0, core_arithmetic_eq_zero_lem_46]

theorem core_arithmetic_eq_lem_19516 (P : AbelianHeightsNs136) (f : ℝ≥0 → ℝ≥0) (core_arithmetic_eq_zero_lem_46 : f 0 = 0) (h η : ℝ) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => f (P j k)) h η = fun j μ => f (P.convex_measure_eq_lem_2594 h η j μ) := by
  funext j μ
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs <;> simp [core_arithmetic_eq_zero_lem_46]

theorem convex_measure_prop_lem_32 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {lo U U' δ δ' : ℝ} (h : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc p y lo U δ) (hU : U' ≤ U) (hδ : δ ≤ δ') :
    ConvexMeasureNs1482.ArtinGaloisMemNs2 sc p y lo U' δ' := by
  unfold ConvexMeasureNs1482.ArtinGaloisMemNs2 at h ⊢
  intro Q _ hQ h_le_hyp_7830 J
  exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (h Q hQ (fun α => ⟨(h_le_hyp_7830 α).1, (h_le_hyp_7830 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

theorem log_exp_norm_eventually_lem {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have h_le_hyp_1836 : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have diff_on_diff_exists_lem_8 : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) h_le_hyp_1836)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right h_le_hyp_1836 ht
  linarith

theorem combinatorics_graph_le_lem_2544 {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1030

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem core_arithmetic_eq_lem_11916 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → AbelianHeightsNs136)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ∀ Y : CoreArithmeticStruct356 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em,
    ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (Sum.elim (fun α => (coreArithmeticDef_464 (a α) (1 / 2)).convex_measure_eq_lem_2594 h η) fun α => (coreArithmeticDef_1882 (a α) (1 / 2)).convex_measure_eq_lem_2594 h η)
      (tensorLiouvilleDef_10 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
        (MatrixLinearNs370.convex_measure_eq_lem_4216 _) (ConvexMeasureNs1482.IsZmodZmodPropPred24 (1 / 2) (fun _ : σ => q₂) Y.y))
      (3 * sc.n * Real.log sc.Y) (U - c * Real.log sc.T) (δ + ConvexMeasureNs1482.tendstoDef sc 9) := by
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := CoreArithmeticNs1030.log_le_lem_1520 hH
  refine ⟨max mvpoly_poly_coeff_le_lem_92 20, fun ce hce => ?_⟩
  have h_le_hyp_11062 : mvpoly_poly_coeff_le_lem_92 ≤ ce := le_trans (le_max_left _ _) hce
  have h_le_hyp_3372 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨c₁, hc₁⟩ := hC ce h_le_hyp_11062
  refine ⟨c₁ + 10000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_4022 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_eq_hyp_7168 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) H.step.pow_le
  have h_le_hyp_3220 : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) h_eq_hyp_7168 (by positivity)
  have h_le_hyp_4048 : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have h_log_hyp_372 := CoreArithmeticNs1030.log_exp_norm_eventually_lem h_le_hyp_4048
  have h_log_height_hyp_12 : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow val_fld_2864]; ring
  have h_le_hyp_4558 : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ h_le_hyp_10286 (by norm_num))
  have h_eq_hyp_5222 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right h_le_hyp_4558 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_step_hyp_56632 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := by
    refine ⟨?_, by linarith [H.step.coreArithmeticDef_1150], ?_⟩
    · have h1 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
      have h2 : (100 : ℝ) ^ 2500 ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (10 : ℝ) ^ 5000 = 100 ^ 2500 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := h3
        _ ≤ 100 ^ c := h2
        _ ≤ Θ ^ c := h1
        _ ≤ sc.T := H.step.pow_le
    · rw [H.prime_val_lt_lem_2.polynomial_rings_iff_lem_178, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg val_fld_2864.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 h_le_hyp_3372)
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.step.names]
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.core_arithmetic_le_lem_1444]
  have hθ : (1 / 2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have h_ne_zero_hyp_2022 : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_le_hyp_13692
    have e : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by push_cast; ring
    rw [e]; linarith
  have hp : ∀ α j μ, (a α).convex_measure_eq_lem_2594 h η j μ ≤ 1 := fun α j μ => by
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    exacts [(H.core_arithmetic_le_lem_1480 α).2.1 _ _, zero_le_one]
  have hq4 : (q₂ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (Nat.cast_nonneg _)) H.val_fld_118
  have h_mem_hyp_3974 : Real.log q + 30 * Real.log sc.T ≤ U := by linarith [H.log_le_fld_12, H.combinatorics_graph_le_lem_2790]
  have h_le_hyp_7224 : ∀ z : ℝ, 0 ≤ z → z ≤ z * sc.T ^ 10 := fun z hz => le_mul_of_one_le_right hz (one_le_pow₀ val_fld_5822)
  have matrix_linear_eq_lem_12938 : (q₃ : ℝ) ≤ q₁' := (h_le_hyp_7224 _ (Nat.cast_nonneg _)).trans H.val_fld_96
  have c2 : (q₁' : ℝ) ≤ q₂ := (h_le_hyp_7224 _ (Nat.cast_nonneg _)).trans H.val_fld_706
  have c1 : (q₂ : ℝ) ≤ q := (h_le_hyp_7224 _ (Nat.cast_nonneg _)).trans H.val_fld_118
  have hh : 0 < h := lt_of_lt_of_le (pow_pos val_fld_2864 c) H.prime_val_lt_lem_2.prop_fld_1688
  have hη : 0 < η := H.step.coeff_eq_lem_930
  have val_fld_128 : η ≤ 1 / 50 := by linarith [H.step.convex_measure_le_lem_2342]
  have h_step_hyp_44966 : η⁻¹ ≤ sc.T - 1 := by linarith [H.step.eta]
  have hmn : m ≤ sc.n := by exact_mod_cast H.combinatorics_graph_le_lem_680
  have matrix_linear_prop_of_val_abs_lem : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (g : ℕ → ℝ → ℝ≥0) (α : σ), (∀ j μ, g j μ = f ((a α).convex_measure_eq_lem_2594 h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ U + 30 * Real.log sc.T →
      Nonempty (w.ConvexMeasureNs1206 sc Q g) := by
    intro f hf core_arithmetic_eq_zero_lem_46 hf1 g α hg Q _ hQ h_le_hyp_7830
    have IsSumExistsPred28 : g = fun j μ => f ((a α).convex_measure_eq_lem_2594 h η j μ) := funext fun j => funext fun μ => hg j μ
    subst IsSumExistsPred28
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (a α j k)) H.prime_val_lt_lem_2 hη val_fld_128 h_step_hyp_44966 hmn
      (CoreArithmeticNs1030.convex_measure_eq_of_mono_lem_22 (H.core_arithmetic_le_lem_1480 α) f hf core_arithmetic_eq_zero_lem_46 hf1)).1 Q ?_ (by linarith)
    · rwa [CoreArithmeticNs1030.core_arithmetic_eq_lem_19516 _ _ core_arithmetic_eq_zero_lem_46] at key
    · calc sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ := H.val_fld_6168
        _ ≤ q₁' := matrix_linear_eq_lem_12938
        _ ≤ q₂ := c2
        _ ≤ q := c1
        _ ≤ q * sc.T ^ 10 := h_le_hyp_7224 _ (Nat.cast_nonneg _)
        _ ≤ Q := hQ
  have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((a α).convex_measure_eq_lem_2594 h η)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun j μ => min ((a α).convex_measure_eq_lem_2594 h η j μ) (1 / 2))) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun j μ => (a α).convex_measure_eq_lem_2594 h η j μ - 1 / 2)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (a α).convex_measure_eq_lem_2594 h η)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) •
          ((a α).convex_measure_eq_lem_2594 h η + fun j μ => min ((a α).convex_measure_eq_lem_2594 h η j μ) (1 / 2)))) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) •
          ((a α).convex_measure_eq_lem_2594 h η + fun j μ => (a α).convex_measure_eq_lem_2594 h η j μ - 1 / 2))) := by
    intro Q _ hQ h_le_hyp_7830 α
    have h_step_hyp_19758 := hQ α
    have h_eq_hyp_5512 := (h_le_hyp_7830 α).2
    refine ⟨matrix_linear_prop_of_val_abs_lem (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) h_step_hyp_19758 h_eq_hyp_5512,
      matrix_linear_prop_of_val_abs_lem (fun z => min z (1 / 2)) (fun _ _ h_eq_hyp_7932 => min_le_min_right _ h_eq_hyp_7932) (by simp)
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) h_step_hyp_19758 h_eq_hyp_5512,
      matrix_linear_prop_of_val_abs_lem (fun z => z - 1 / 2) (fun _ _ h_eq_hyp_7932 => tsub_le_tsub_right h_eq_hyp_7932 _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) h_step_hyp_19758 h_eq_hyp_5512,
      matrix_linear_prop_of_val_abs_lem (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ h_eq_hyp_7932 => mul_le_mul_of_nonneg_left h_eq_hyp_7932 (by positivity)) (mul_zero _)
        (fun z hz => CoreArithmeticNs1030.combinatorics_graph_le_lem_2544 (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) h_step_hyp_19758 h_eq_hyp_5512,
      matrix_linear_prop_of_val_abs_lem (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 2)))
        (fun _ _ h_eq_hyp_7932 => mul_le_mul_of_nonneg_left (add_le_add h_eq_hyp_7932 (min_le_min_right _ h_eq_hyp_7932)) (by positivity)) (by simp)
        (fun z hz => CoreArithmeticNs1030.combinatorics_graph_le_lem_2544 ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) h_step_hyp_19758 h_eq_hyp_5512,
      matrix_linear_prop_of_val_abs_lem (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 2)))
        (fun _ _ h_eq_hyp_7932 => mul_le_mul_of_nonneg_left (add_le_add h_eq_hyp_7932 (tsub_le_tsub_right h_eq_hyp_7932 _)) (by positivity)) (by simp)
        (fun z hz => CoreArithmeticNs1030.combinatorics_graph_le_lem_2544 ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) h_step_hyp_19758 h_eq_hyp_5512⟩
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := by
    obtain ⟨CoreArithmeticInjNs2, h_prod_le_hyp_18⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
    exact ((sc.computable_exists_lem_38 CoreArithmeticInjNs2 h_prod_le_hyp_18).1).trans (sc.computable_exists_lem_38 CoreArithmeticInjNs2 h_prod_le_hyp_18).2
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) H.prime_val_lt_lem_2.prop_fld_1688
  have h_mem_hyp_2814 : sc.T ≤ h * sc.T := le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740
  have h_le_hyp_6028 : (5 : ℝ) ≤ sc.Y := by
    have : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    linarith [H.prime_val_lt_lem_2.convex_measure_le_lem_1784]
  have hcell : ∀ α, ∃ ζ : ZmodLogZmodStruct w sc q₂ (fun j μ => (a α).convex_measure_eq_lem_2594 h η j μ - 1 / 2), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro α
    have key := (hc₁ c (by omega) B x w sc h η m (coreArithmeticDef_1882 (a α) (1 / 2)) H.prime_val_lt_lem_2 hη val_fld_128 h_step_hyp_44966 hmn
      (CoreArithmeticNs1030.core_arithmetic_eq_lem_9228 (H.core_arithmetic_le_lem_1480 α) _)).2 q₂ ?_ ?_
    · rwa [CoreArithmeticNs1030.core_arithmetic_eq_lem_14854] at key
    · calc (5 : ℝ) ^ m * sc.T ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ val_fld_2864.le h_mem_hyp_2814 c) (pow_nonneg val_fld_2864.le _)
              (pow_nonneg (by linarith) _)
            exact (pow_le_pow_right₀ (by norm_num) hmn).trans (pow_le_pow_left₀ (by norm_num) h_le_hyp_6028 _)
        _ ≤ q₃ := H.val_fld_6168
        _ ≤ q₁' := matrix_linear_eq_lem_12938
        _ ≤ q₂ := c2
    · have h_lt_hyp_804 : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
      have := Real.log_le_log h_lt_hyp_804 c1
      linarith [H.log_le_fld_12]
  have key := ConvexMeasureNs1482.convex_measure_prop_of_log_card_lem_18 (p := fun α => (a α).convex_measure_eq_lem_2594 h η) (θ := (1 / 2 : ℝ≥0)) (q' := fun _ : σ => q₂)
    h_step_hyp_56632 hσ hU' hθ h_ne_zero_hyp_2022 hp (fun _ => hq4) (fun _ => h_mem_hyp_3974) Y.y hex hcell Y.abv
  simp only [CoreArithmeticNs1030.core_arithmetic_eq_lem_17082, CoreArithmeticNs1030.core_arithmetic_eq_lem_14854]
  refine CoreArithmeticNs1030.convex_measure_prop_lem_32 key ?_ ?_
  · have h_step_hyp_48100 : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
    have := mul_le_mul_of_nonneg_right h_step_hyp_48100 h_le_hyp_4022
    linarith
  · have : ConvexMeasureNs1482.tendstoDef sc 4 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
      unfold ConvexMeasureNs1482.tendstoDef
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    linarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678
