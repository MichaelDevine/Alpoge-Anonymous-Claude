module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618IdealNormIdeal
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart90
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbelianHeightsLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNot

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs806
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

theorem convex_measure_eq_lem_6976 {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (h : n ≤ n') : ConvexMeasureNs1910 n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (le_trans h hm)⟩

theorem sum_mem_lem_1024 (g : CoreArithmeticNs2422) (s : Finset ℕ) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.absDef_114 i) :
    ∑ j ∈ s, (g.absDef_114 j).indicator (1 : ℝ → ℝ≥0) μ = if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi fun j _ hj =>
      Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.disjoint_le_lem_10 hj) h' hμ) _]
    simp [hi, Set.indicator_of_mem hμ]
  · rw [if_neg hi]
    exact Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem
      (fun h' => Set.disjoint_left.mp (g.disjoint_le_lem_10 (by rintro rfl; exact hi hj)) h' hμ) _

theorem artin_galois_mem_lem_214 (g : CoreArithmeticNs2422) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.CoreArithmeticNs2604 (g.sumDef_520 i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold CoreArithmeticNs2422.sumDef_520
    split_ifs
    · rw [sum_mem_lem_1024 g _ hμ, sum_mem_lem_1024 g _ hμ']
    · rfl
  · unfold CoreArithmeticNs2422.sumDef_520
    split_ifs
    · refine Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hμ j ?_) _
      exact lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 h
    · rfl

theorem witt_subspace_le_of_log_exp_lem {t a : ℝ} (ht : 1 ≤ t) {m k : ℕ} (h : a ≤ t ^ k) :
    a * (t ^ (m + k))⁻¹ ≤ (t ^ m)⁻¹ := by
  have abs_exists_of_submodule_lem_2 : 0 < t ^ k := pow_pos (by linarith) _
  have htm : 0 < t ^ m := pow_pos (by linarith) _
  rw [pow_add, mul_inv, ← mul_assoc, mul_comm a, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.mpr htm.le)
    (by rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ h abs_exists_of_submodule_lem_2.le)

theorem artin_galois_le_lem_106 {x T : ℝ} (hT : 1 ≤ T) (h : x ^ 10 ≤ T) : x ≤ T ∧ x ^ 2 ≤ T := by
  constructor
  · by_cases hx : x ≤ 1
    · linarith
    · exact le_trans (le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)) h
  · by_cases hx : x ^ 2 ≤ 1
    · linarith
    · have : x ^ 2 ≤ (x ^ 2) ^ 5 := le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)
      calc x ^ 2 ≤ (x ^ 2) ^ 5 := this
        _ = x ^ 10 := by ring
        _ ≤ T := h

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs806

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2042 (hH : IsExpGaloisExistsPred L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ h_le_hyp_11838 : ℕ, c₂ ≤ h_le_hyp_11838 ∧ ∀ cF : ℕ, h_le_hyp_11838 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ sc₂ : CoreArithmeticNs3364, IsArtinGaloisLePred184 w sc sc₂ g c₂ cF →
      ∀ p ∈ Ps, ∃ K : ArtinGaloisNs1510 w c₂ cF sc₂ (coreArithmeticDef_1476 g sc.T) sc.T σ p κ,
        K.iA = iA ∧ K.Γ = coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ∧
          K.IsArtinGaloisPropPred120 (absDef_88 (Ps := Ps) g sc.T sc.n q) (absDef_386 g σ sc.n iA artinGaloisDef_970 S) := by
  obtain ⟨cH, h_le_hyp_11060, matrix_eq_zero_lem_168⟩ := artin_galois_le_lem_2174 hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨c₁, hc₁⟩ := matrix_eq_zero_lem_168 cF hcF
  obtain ⟨c₃, hc₃⟩ := ArtinGaloisNs806.artin_galois_le_lem_2170 (L := L) cF
  refine ⟨max c₁ c₃, fun c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s h sc₂ hI p hp => ?_⟩
  obtain ⟨sc₁, ⟨h_ne_zero_hyp_1156, h_mem_hyp_3100, h_step_hyp_28314, h_step_hyp_47854⟩, h_ideal_le_hyp_20, h_deriv_norm_le_hyp, h_step_hyp_19634, h_step_hyp_2430, h_le_hyp_9454, h_step_hyp_26972, h_step_hyp_13234, h_step_hyp_23306⟩ :=
    hc₁ c (le_of_max_le_left hc) w sc sc₂ g h.exp_eventually_lem_18 h.eta hI
  have h_step_hyp_57970 := hc₃ c (le_of_max_le_right hc) w sc g σ κ iA artinGaloisDef_970 S q X V Ps s h fun α => (J α 1).log_le_fld_12
  obtain ⟨⟨h_step_hyp_8722, h2n, h_log_le_hyp_594, h_lt_hyp_424, h_step_hyp_50432⟩, h_step_hyp_2120, ⟨h_deriv_norm_hyp, h_step_hyp_35702, h_step_hyp_56256⟩, h_le_hyp_1760, h_step_hyp_21992, h_card_lt_hyp⟩ := hI
  obtain ⟨h_coeff_sum_eq_hyp_2, h_step_hyp_33788, h_eq_hyp_4996, -⟩ := h.IsDisjointAbsPrimeEventuallyPred p hp
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_tendsto_hyp_58 : sc.T ≤ sc₂.T := by rw [h_step_hyp_50432]; exact le_self_pow₀ val_fld_5822 (by norm_num)
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ sc₂.T := le_trans val_fld_5822 h_tendsto_hyp_58
  have h_le_hyp_4366 : (100 : ℝ) ≤ sc₂.T := le_trans hT h_tendsto_hyp_58
  have h_le_hyp_7728 : Real.exp (g.K * g.η) ≤ sc.T := h.exp_eventually_lem_18.2.1.2.1
  have h_step_hyp_61750 : sc.T ^ c ≤ g.β := h.exp_eventually_lem_18.2.1.2.2.1
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_61750
  have h_le_hyp_13716 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := h.exp_eventually_lem_18.2.2.2
  obtain ⟨h_lt_hyp_1864, h_eq_hyp_720⟩ := ArtinGaloisNs806.artin_galois_le_lem_106 val_fld_5822 h_le_hyp_13716
  have hP2 : 2 ≤ artinGaloisDef_310 p := (p.1.P).2.two_le
  have hP1 : (1 : ℝ) ≤ (artinGaloisDef_310 p : ℝ) := by exact_mod_cast le_trans (by norm_num) hP2
  have h_le_hyp_12744 : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have core_arithmetic_eq_lem_3242 : 1 ≤ Fintype.card w.D := by rw [h_le_hyp_12744]; exact Module.finrank_pos
  have h_step_hyp_50318 : (artinGaloisDef_310 p : ℝ) ≤ sc.T :=
    le_trans (le_self_pow₀ hP1 (by omega)) h_eq_hyp_4996
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h_step_hyp_43548 : (Fintype.card w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card w.D)).le
    refine le_trans h_step_hyp_43548 (le_trans ?_ h_eq_hyp_4996)
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
  have h_eq_hyp_8870 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← h_le_hyp_12744]; exact h_step_hyp_60940
  have h_le_hyp_8556 : (Fintype.card κ : ℝ) ≤ sc.T := h.card
  set Q := artinGaloisDef_1616 p with hQ
  have h_step_hyp_9322 : 1 ≤ Q := one_le_pow₀ hP1
  have h_step_hyp_55370 : Q ≤ sc.T := by
    refine le_trans (pow_le_pow_right₀ hP1 ?_) h_eq_hyp_4996
    have := (ideal_norm_ideal_finrank_le_lem_8 p).2.2
    rw [← h_le_hyp_12744] at this
    exact le_trans (Nat.sub_le _ _) this
  have htop : ∀ α, logDef_6 (coreArithmeticDef_1476 g sc.T) (iA α) Q ≤ (coreArithmeticDef_1476 g sc.T).K := by
    intro α
    have h_step_hyp_53404 : iA α ≤ g.K := le_trans (h.tiles α).1 (h.tiles α).2
    have hfl : ⌊Real.log Q / g.η⌋₊ ≤ ⌈Real.log sc.T / g.η⌉₊ :=
      le_trans (Nat.floor_mono (div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) h_step_hyp_55370) g.val_fld_6058.le)) (Nat.floor_le_ceil _)
    show iA α + ⌊Real.log Q / g.η⌋₊ - 1 ≤ g.K + ⌈Real.log sc.T / g.η⌉₊
    omega
  have h_sum_hyp_174 : ∀ α, ConvexMeasureNs1910 sc.n (IsLogExpNeZeroPred (coreArithmeticDef_1476 g sc.T) (iA α) Q) := fun α =>
    ArtinGaloisNs806.convex_measure_eq_lem_6976 (log_exp_ne_zero_lem_4 (coreArithmeticDef_1476 g sc.T) (iA α) h_step_hyp_9322).2.1 sc.core_arithmetic_le_lem_838
  have h_step_hyp_41384 : ∀ α, (coreArithmeticDef_1476 g sc.T).CoreArithmeticNs2604 (IsLogExpNeZeroPred (coreArithmeticDef_1476 g sc.T) (iA α) Q) := fun α =>
    ArtinGaloisNs806.artin_galois_mem_lem_214 _ (htop α)
  have h_val_hyp_138 : ∀ α, ∀ m μ, IsLogExpNeZeroPred (coreArithmeticDef_1476 g sc.T) (iA α) Q m μ ≤ 1 := fun α =>
    (log_exp_ne_zero_lem_4 (coreArithmeticDef_1476 g sc.T) (iA α) h_step_hyp_9322).2.2.1
  have h_le_hyp_6396 : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 core_arithmetic_eq_lem_1284
  have hadm : ∀ N : ℕ, sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ N →
      sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N := by
    intro N hN
    rw [h_step_hyp_47854, h_mem_hyp_3100, h_ideal_le_hyp_20, Real.rpow_natCast] at hN
    rcases le_or_gt 0 (sc.Y ^ sc.n) with h_mem_hyp_2608 | h_mem_hyp_2608
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_6396 (by omega)) h_mem_hyp_2608) hN
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h_mem_hyp_2608.le (pow_nonneg (by linarith) _))
        (Nat.cast_nonneg _)
  let U : w.ArtinGaloisNs2060 sc₁ σ κ (fun α => IsLogExpNeZeroPred (coreArithmeticDef_1476 g sc.T) (iA α) Q) g.β cF :=
    { IsPolyLtPred := fun α N _ hN diff_on_diff_exists_lem_8 => Classical.choose
        (h_step_hyp_23306 σ (IsLogExpNeZeroPred (coreArithmeticDef_1476 g sc.T) (iA α) Q) N (h_sum_hyp_174 α) (h_step_hyp_41384 α) (h_val_hyp_138 α) (hadm N hN)
          (by rw [← h_ideal_le_hyp_20]; exact diff_on_diff_exists_lem_8)) }
  have he₂ : sc₂.e ≤ 1 / 100 := by
    rw [h_step_hyp_2120, one_div]
    exact inv_anti₀ (by norm_num) (le_trans h_le_hyp_4366 (le_self_pow₀ core_arithmetic_eq_lem_1284 (by omega)))
  have h_eq_hyp_3684 : 0 ≤ sc₂.e := sc₂.polynomial_rings_lt_lem_40.le
  have h_le_hyp_5262 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have he : 3600 * (Fintype.card κ : ℝ) * sc₁.e ≤ sc₂.e := by
    rw [h_step_hyp_19634, h_step_hyp_2120]
    refine ArtinGaloisNs806.witt_subspace_le_of_log_exp_lem core_arithmetic_eq_lem_1284 ?_
    calc 3600 * (Fintype.card κ : ℝ) ≤ sc₂.T ^ 2 * sc₂.T := by
          have h_eq_hyp_8478 : (3600 : ℝ) ≤ sc₂.T ^ 2 :=
            le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_4366 2)
          exact mul_le_mul h_eq_hyp_8478 (le_trans h_le_hyp_8556 h_tendsto_hyp_58) h_le_hyp_5262 (pow_nonneg (by linarith) 2)
      _ = sc₂.T ^ 3 := by ring
      _ ≤ sc₂.T ^ 10 := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
  have hε : (Fintype.card κ : ℝ) * sc₁.e + sc₂.e / 2 ≤ 1 / 10 := by
    have h_le_hyp_8472 : 0 ≤ sc₁.e := sc₁.polynomial_rings_lt_lem_40.le
    have : 0 ≤ (Fintype.card κ : ℝ) * sc₁.e := mul_nonneg h_le_hyp_5262 h_le_hyp_8472
    linarith
  have hG : (50 * w.artinGaloisDef_1328 * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2 * sc₁.G ≤ sc₂.G := by
    have h_ne_zero_hyp_1506 : 0 ≤ sc₁.G := by linarith [sc₁.polynomial_rings_le_lem_1844, sc₁.artin_galois_le_lem_1846]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h_ne_zero_hyp_1506) h_step_hyp_26972
    have hc : 2500 * w.artinGaloisDef_1328 ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc₂.T := by
      calc 2500 * w.artinGaloisDef_1328 ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 2 * sc.T * sc.T ^ 4 := by
            have val_fld_6406 : (2500 : ℝ) ≤ sc.T ^ 2 :=
              le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
            have e1 : 2500 * w.artinGaloisDef_1328 ^ 2 ≤ sc.T ^ 2 * sc.T :=
              mul_le_mul val_fld_6406 h_eq_hyp_720 (sq_nonneg _) (pow_nonneg val_fld_2864.le 2)
            have e2 : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 4 := pow_le_pow_left₀ h_le_hyp_5262 h_le_hyp_8556 4
            exact mul_le_mul e1 e2 (pow_nonneg h_le_hyp_5262 4) (mul_nonneg (pow_nonneg val_fld_2864.le 2) val_fld_2864.le)
        _ = sc.T ^ 7 := by ring
        _ ≤ sc.T ^ 30 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
        _ = sc₂.T := h_step_hyp_50432.symm
    calc (50 * w.artinGaloisDef_1328 * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2
        = (2500 * w.artinGaloisDef_1328 ^ 2 * (Fintype.card κ : ℝ) ^ 4) * sc₂.T ^ 2 := by ring
      _ ≤ sc₂.T * sc₂.T ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = sc₂.T ^ 3 := by ring
  have ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₁.e * sc₁.T ^ 2 ≤ (sc₂.T ^ 5)⁻¹ := by
    rw [h_step_hyp_19634, h_ideal_le_hyp_20, show c₂ + 10 = 5 + (c₂ + 5) by omega]
    have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T ^ (c₂ + 5) := by
      calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T * sc₂.T ^ 2 * sc₂.T ^ 2 := by
            have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ sc₂.T := by linarith
            have h_step_hyp_54196 : (1000 : ℝ) ≤ sc₂.T :=
              le_trans (by norm_num) (le_trans (pow_le_pow_left₀ (by norm_num) hT 2)
                (by rw [h_step_hyp_50432]; exact pow_le_pow_right₀ val_fld_5822 (by norm_num)))
            have e1 : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 ≤ sc₂.T * sc₂.T ^ 2 :=
              mul_le_mul h_step_hyp_54196 (pow_le_pow_left₀ h_ne_zero_hyp_1506 (le_trans h_eq_hyp_8870 h_tendsto_hyp_58) 2) (pow_nonneg h_ne_zero_hyp_1506 2) matrix_linear_exists_lem_1318
            exact mul_le_mul e1 le_rfl (pow_nonneg matrix_linear_exists_lem_1318 2) (mul_nonneg matrix_linear_exists_lem_1318 (pow_nonneg matrix_linear_exists_lem_1318 2))
        _ = sc₂.T ^ 5 := by ring
        _ ≤ sc₂.T ^ (c₂ + 5) := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
    calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ * sc₂.T ^ 2
        = (1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2) * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ := by ring
      _ ≤ (sc₂.T ^ 5)⁻¹ := ArtinGaloisNs806.witt_subspace_le_of_log_exp_lem core_arithmetic_eq_lem_1284 this
  have h_step_hyp_58940 : U.CoreArithmeticNs3170 sc₂ (sc₂.T ^ 5)⁻¹ := by
    refine CombinatoricsGraphNs232.ArtinGaloisNs2060.IsMatrixLinearPropPred w U (CombinatoricsGraphNs232.ArtinGaloisNs718.artin_galois_le_lem_506 (w := w) h_card_lt_hyp.2.2.1) ?_ (h_ne_zero_hyp_1156.trans h_step_hyp_8722.symm)
      (h_mem_hyp_3100.trans h2n.symm) h_deriv_norm_le_hyp (h_step_hyp_47854.trans h_lt_hyp_424.symm) (le_of_eq h_ideal_le_hyp_20.symm) ?_ hε he h_step_hyp_13234 ?_ hG
      (inv_le_one_of_one_le₀ (one_le_pow₀ core_arithmetic_eq_lem_1284)) ho
    · rw [h_ideal_le_hyp_20]; exact le_trans h_lt_hyp_1864 h_tendsto_hyp_58
    · intro α; rw [h2n]; exact h_sum_hyp_174 α
    · exact le_trans (le_trans h_le_hyp_8556 h_tendsto_hyp_58) (le_trans (by linarith) (Real.add_one_le_exp _))
  have hx1 : 1 < artinGaloisDef_1158 g sc.T := by
    unfold artinGaloisDef_1158
    have h_le_hyp_11280 := mul_le_mul h_le_hyp_2972 hT (by norm_num) g.val_fld_5168.le
    have : (1 : ℝ) < g.β * sc.T := by linarith
    exact one_lt_pow₀ this (by norm_num)
  obtain ⟨h_step_hyp_59420, h_step_hyp_32088, -⟩ := core_arithmetic_le_lem_6390 hP2 hx1
  have h_step_hyp_31076 : (artinGaloisDef_310 p : ℝ) ≤ g.β * sc.T := le_trans h_step_hyp_50318 (le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972)
  have h_le_hyp_1610 : c₂ ≤ cF := by omega
  have h_le_hyp_15252 : sc.T⁻¹ ≤ (coreArithmeticDef_1476 g sc.T).η := h.eta
  have h_step_hyp_63368 : (sc₂.n : ℝ) * Real.log sc₂.Y ≤ sc.T := by rw [h2n, h_lt_hyp_424]; exact sc.log_le_fld_60
  have h_step_hyp_1962 : ∀ α, (coreArithmeticDef_1476 g sc.T).β * Real.exp (iA α * (coreArithmeticDef_1476 g sc.T).η) ≤
      (coreArithmeticDef_1476 g sc.T).β * sc.T := fun α =>
    mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_trans (h.tiles α).1 (h.tiles α).2) g.val_fld_6058.le)) h_le_hyp_7728) g.val_fld_5168.le
  have h_ne_zero_hyp_1824 : sc₁.ω = sc₂.ω ∧ sc₁.n = sc₂.n ∧ sc₁.Y = sc₂.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ :=
    ⟨h_ne_zero_hyp_1156.trans h_step_hyp_8722.symm, h_mem_hyp_3100.trans h2n.symm, h_step_hyp_47854.trans h_lt_hyp_424.symm, h_ideal_le_hyp_20, h_deriv_norm_le_hyp⟩
  refine ⟨⟨h_card_lt_hyp, h_le_hyp_1610, h_step_hyp_50432, hT, h_le_hyp_15252, h_le_hyp_13716, h_coeff_sum_eq_hyp_2, h_step_hyp_33788, h_eq_hyp_4996, h_le_hyp_8556, h_step_hyp_63368, iA, htop, h_step_hyp_1962, sc₁, h_ne_zero_hyp_1824,
    U, h_step_hyp_58940, coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T), ⟨_, rfl⟩, h_step_hyp_59420, ?_⟩, rfl, rfl, ?_, ?_⟩
  · refine le_trans h_step_hyp_32088.le ?_
    show (artinGaloisDef_310 p : ℝ) * (g.β * sc.T) ^ 3 ≤ (g.β * sc.T) ^ 4
    rw [pow_succ' (g.β * sc.T) 3]
    exact mul_le_mul_of_nonneg_right h_step_hyp_31076 (pow_nonneg (mul_nonneg g.val_fld_5168.le val_fld_2864.le) 3)
  · intro i
    have := ArtinGaloisNs806.artin_galois_le_lem_1476 g sc.T σ sc.n sc.core_arithmetic_le_lem_838 κ Ps iA artinGaloisDef_970 S h.depth h.below i
    rw [h2n]; exact this
  · intro γ
    obtain ⟨h0, hY, diff_on_diff_exists_lem_8⟩ := h_step_hyp_57970 γ
    refine ⟨h0, ?_, diff_on_diff_exists_lem_8⟩
    show sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ _
    rw [h_step_hyp_47854, h_mem_hyp_3100, h_ideal_le_hyp_20, h_step_hyp_50432]
    exact hY

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
