module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodEqBij
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

private theorem log_exp_le_lem_188 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

private theorem log_le_lem_1078 : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

private theorem core_arithmetic_le_lem_5544 {x S₁ h_step_hyp_30626 : ℝ} (hx : 1 ≤ x) (hxS : x ≤ S₁) (hS₁ : 10 ^ 9 ≤ S₁)
    (hδ : 1 / S₁ ≤ h_step_hyp_30626) :
    20 * √x * (1 + Real.log (√x / h_step_hyp_30626)) + 2 ≤ 100 * √x * Real.log S₁ ∧
      100 * √x * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have prop_fld_1244 : 0 < h_step_hyp_30626 := lt_of_lt_of_le (by positivity) hδ
  have val_fld_4420 : 3 ≤ Real.log S₁ := log_exp_le_lem_188 hS₁
  set L := Real.log S₁ with hL
  set t := √x with ht
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt hxS
  have h_log_hyp_156 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log matrix_linear_exists_lem_1318 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / h_step_hyp_30626 ≤ S₁ := by
    rw [div_le_iff₀ prop_fld_1244]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (t / h_step_hyp_30626) ≤ 1 + 1.5 * L := by
    have h1 : t / h_step_hyp_30626 ≤ t * S₁ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv matrix_linear_exists_lem_1318.le
    have h2 : Real.log (t / h_step_hyp_30626) ≤ Real.log (t * S₁) := Real.log_le_log (by positivity) h1
    rw [Real.log_mul matrix_linear_exists_lem_1318.ne' hS0.ne'] at h2
    linarith
  refine ⟨?_, ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 20 * t)
    have : 0 ≤ t * (L - 3) := mul_nonneg matrix_linear_exists_lem_1318.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have h_step_hyp_10218 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have h_log_hyp_118 : Real.log u ≤ 10.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_le_lem_1078
      linarith
    have h_le_hyp_4022 : 0 ≤ L := by linarith
    have e1 : 100 * t * L ≤ 100 * u * L := by
      have := mul_le_mul_of_nonneg_right htu h_le_hyp_4022
      nlinarith
    have e2 : 100 * u * L ≤ 200 * u * (10.4 + u / 31622) := by
      rw [h_step_hyp_10218]; have := mul_le_mul_of_nonneg_left h_log_hyp_118 (by positivity : (0 : ℝ) ≤ 200 * u)
      nlinarith
    have matrix_linear_eq_lem_9940 : 200 * u * (10.4 + u / 31622) ≤ u ^ 2 / 2 := by
      have : 0 ≤ u * (u - 31622) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    rw [← hu]; linarith

private theorem convex_measure_le_lem_728 {sc : CoreArithmeticNs3364} (hT : 1 ≤ sc.T) {k : ℕ} (hk : k ≤ 5) : ConvexMeasureNs1482.tendstoDef sc k ≤ o₁ sc := by
  unfold o₁ ConvexMeasureNs1482.tendstoDef
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 : ℝ) / 3) ^ 5 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem log_card_le_lem_160 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_hyp_30626 : ℝ}
    (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    ∀ s : AbelianHeightsNs16 w sc h η P q D R o ε,
      ∃ s' : AbelianHeightsNs16 w sc h η P q' (D + 2 * S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * h_step_hyp_30626) (ε + o₁ sc),
        s'.y = core_arithmetic_prop_of_inj_lem 1 q' s.y ∧ ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) s.y lo U δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_hyp_30626 q' _ hT _ hS hP deriv_card_coeff_prop_lem hz matrix_linear_eq_lem_13028 hcz hr hR
    h_le_hyp_8990 hD h_mem_hyp_3974 hlo _ h_lt_hyp_20 h_step_hyp_62604 h_ne_zero_hyp_748 hcard0 s
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_card_hyp_100 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard0
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) matrix_linear_eq_lem_13028) hcz
  have polynomial_rings_eq_lem_774 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_le_hyp_10924 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have h_log_hyp_70 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_mem_hyp_3974 α]
  have h_step_hyp_25678 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
    have := h_step_hyp_62604 α
    nlinarith [h_le_hyp_10924 α]
  have h_log_le_hyp_586 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [h_le_hyp_10924 α]) (h_step_hyp_25678 α)).trans (h_log_hyp_70 α)
  choose ζ' hζ' using fun α => (hS (P α) (hP α)).2 (q' α) (h_ne_zero_hyp_748 α) (h_log_le_hyp_586 α)
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have prop_fld_1538 : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (polynomial_rings_eq_lem_774 α)) (by linarith))
  have hMU : ∀ α, M α + 1 ≤ U + 30 * Real.log sc.T := fun α => by
    have h_log_le_hyp_50 : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le val_fld_2864]
      have := Real.exp_one_lt_d9
      have h_step_hyp_48100 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have h_le_hyp_11718 : (10 : ℝ) ≤ sc.T := h_step_hyp_48100.trans hT.1
      linarith
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [h_mem_hyp_3974 α]
    · rw [max_eq_left hle]; push_cast at hlo; linarith
  obtain ⟨CoreArithmeticNs2378, hQf⟩ : ∃ CoreArithmeticNs2378 : σ → ℕ, ∀ α, CoreArithmeticNs2378 α = ⌈Real.exp (M α)⌉₊ := ⟨_, fun _ => rfl⟩
  have h_lt_hyp_742 : ∀ α, 0 < CoreArithmeticNs2378 α := fun α => by rw [hQf]; exact Nat.ceil_pos.mpr (Real.exp_pos _)
  have : ∀ α, NeZero (CoreArithmeticNs2378 α) := fun α => ⟨(h_lt_hyp_742 α).ne'⟩
  have h_exp_hyp_30 : ∀ α, Real.exp (M α) ≤ CoreArithmeticNs2378 α := fun α => by rw [hQf]; exact Nat.le_ceil _
  have h_log_le_hyp_744 : ∀ α, M α ≤ Real.log (CoreArithmeticNs2378 α) := fun α => by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast h_lt_hyp_742 α)]; exact h_exp_hyp_30 α
  have h_log_hyp_536 : ∀ α, Real.log (CoreArithmeticNs2378 α) ≤ M α + 1 := fun α => by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast h_lt_hyp_742 α), Real.exp_add]
    have h1 : 1 ≤ Real.exp (M α) := Real.one_le_exp (prop_fld_1538 α)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h3 : ((CoreArithmeticNs2378 α : ℕ) : ℝ) < Real.exp (M α) + 1 := by
      rw [hQf]; exact Nat.ceil_lt_add_one (Real.exp_pos _).le
    nlinarith
  have h_ne_zero_hyp_2010 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log val_fld_2864]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ CoreArithmeticNs2378 α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [polynomial_rings_eq_lem_774 α]), h_ne_zero_hyp_2010]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ CoreArithmeticNs2378 α := h_exp_hyp_30 α
  have h_step_hyp_20778 : ∀ α, lo ≤ Real.log (CoreArithmeticNs2378 α) := fun α =>
    le_trans (by rw [hM]; exact le_max_left _ _) (h_log_le_hyp_744 α)
  have h_log_le_hyp_132 : ∀ α, Real.log (CoreArithmeticNs2378 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_log_hyp_536 α, hMU α]
  have J : ∀ α, w.ConvexMeasureNs1206 sc (CoreArithmeticNs2378 α) ((P α).convex_measure_eq_lem_2594 h η) := fun α =>
    ((hS (P α) (hP α)).1 (CoreArithmeticNs2378 α) (h_step_hyp_20778 α) (h_log_le_hyp_132 α)).some
  have hcell := ConvexMeasureNs1482.convex_measure_prop_of_log_card_lem_70 (a := fun α => (P α).convex_measure_eq_lem_2594 h η) (Q := CoreArithmeticNs2378) h_step_hyp_62604 hQ
    (fun α => (h_log_le_hyp_132 α).trans h_lt_hyp_20) hT hcard J s.good hζ'
  have h_le_hyp_12680 : 0 < S₁ := by linarith [hr.prop_fld_2148]
  have h_step_hyp_48008 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  obtain ⟨hb1, hb2⟩ := core_arithmetic_le_lem_5544 h_step_hyp_48008 h_le_hyp_8990 hr.prop_fld_2148 hr.prop_fld_1112
  set s0 := √((Fintype.card σ : ℝ) * z) with hs0
  have h_step_hyp_26216 : 1 ≤ s0 := by rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt h_step_hyp_48008
  have h_le_hyp_270 : s0 ≤ S₁ := by
    rw [hs0]
    calc √((Fintype.card σ : ℝ) * z) ≤ √(S₁ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hr.prop_fld_2148])
      _ = S₁ := Real.sqrt_sq h_le_hyp_12680.le
  have hH : Real.log (∏ α, (q α : ℝ)) ≤ s0 ^ 2 := by
    rw [hs0, Real.sq_sqrt (by positivity), Real.log_prod (fun α _ => by linarith [polynomial_rings_eq_lem_774 α])]
    calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      _ = (Fintype.card σ : ℝ) * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS0 : 0 ≤ S := by linarith [hr.prop_fld_1016]
  have hD' : D ≤ S / 10 ^ 9 := hD.trans (div_le_div_of_nonneg_left hS0 (by norm_num) (by norm_num))
  have log_height_finrank_le_lem_62 := PolynomialRingsNs52.log_prop_of_prod_lem_2 hr 1 (by push_cast; linarith [hr.prop_fld_2148]) q' h_step_hyp_26216 h_le_hyp_270 hH
    (by linarith) (by push_cast; linarith) hD' s.rat
  refine ⟨⟨ζ', hζ', core_arithmetic_prop_of_inj_lem 1 q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · refine PolynomialRingsNs52.witt_subspace_prop_lem_1006 log_height_finrank_le_lem_62 (by push_cast; linarith) le_rfl (by push_cast; linarith)
  · intro X hX
    have a1 := MatrixLinearExpansionNs.core_arithmetic_prop_of_inj_lem 1 q' s.sum_ne_zero_of_abs_lem X hX
    have a2 := hcell X hX
    have he : ConvexMeasureNs1482.tendstoDef sc 2 ≤ o₁ sc := convex_measure_le_lem_728 val_fld_5822 (by norm_num)
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    calc dist ((core_arithmetic_prop_of_inj_lem 1 q' s.y).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y X)
        ≤ dist ((core_arithmetic_prop_of_inj_lem 1 q' s.y).Y X) ((core_arithmetic_prop_of_inj_lem 1 q' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X) +
          dist ((core_arithmetic_prop_of_inj_lem 1 q' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X)
            ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y X) := dist_triangle _ _ _
      _ ≤ (ε + o₁ sc) * √(Fintype.card σ) := by linarith
  · intro δ hab
    have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
        (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
        ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (convexMeasureDef_770 h η P α)) := fun Q _ _ h_eq_hyp_6570 α =>
      (hS (P α) (hP α)).1 (Q α) (h_eq_hyp_6570 α).1 (h_eq_hyp_6570 α).2
    have := ConvexMeasureNs1482.convex_measure_prop_of_log_card_lem_54 hT hcard h_lt_hyp_20 h_step_hyp_62604 h_mem_hyp_3974 s.y hex hab
    exact convex_measure_prop_lem_32 le_rfl (by linarith [convex_measure_le_lem_728 (sc := sc) val_fld_5822 (k := 2) (by norm_num)]) this

end ArtinDedekindLSeries.CoreArithmeticNs2200
