module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.CoreArithmetic.ConvexMeasureNs922LogLe1206
public import Proofs.ConvexMeasure.ConvexMeasureNs922ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs922ConvexMeasureNot
public import Proofs.ConvexMeasure.ConvexMeasureNs922ConvexMeasureNe
public import Proofs.CoreArithmetic.ConvexMeasureNs922CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1452ConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs392
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

theorem convex_measure_eq_lem_2318 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.ConvexMeasureNs1206 sc q a) : (cast (congrArg (fun c => w.ConvexMeasureNs1206 sc q c) h) J).toArtinGaloisNs814.toConvexMeasureNs1988 = J.toArtinGaloisNs814.toConvexMeasureNs1988 := by
  subst h
  rfl

theorem convex_measure_prop_of_log_lem_64 (hTS : MatrixLinearNs28.IsLogExistsPred12) (h_step_hyp_10084 : AnalyticZeroFree.IsExpGaloisExistsPred) (h_step_hyp_31388 : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.ConvexMeasureNs1206 sc q (IsSumLtPred18 g f)) (J' : ∀ l : Fin (r + 1), w.ConvexMeasureNs1206 sc q' (IsSumLtPred10 g f r l)),
      PolynomialRingsNs52.MatrixLinearExpansionNs (zmodDef_10 r 0 J q' ϖ R)
        (ConvexMeasureNs1988.smul (10 * r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (J' α.2).toArtinGaloisNs814.toConvexMeasureNs1988))
        (Θ ^ (-(A : ℝ)))) :
    ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ (U : Finset ℕ) (n' : ℕ), r ≤ n' → n' ≤ sc.n →
      (∀ i ∈ U, i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.ConvexMeasureNs1206 sc q (IsSumLtPred18 g fun i => if i ∈ U then n' else 0))
      (J' : ∀ l : Fin (r + 1), w.ConvexMeasureNs1206 sc q' (IsSumLtPred8 g U r l)),
      PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.card_prop_lem_8 (5 * r : ℝ≥0) (zmodDef_10 r 0 J q' ϖ R))
        (ConvexMeasureNs1988.smul (r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (J' α.2).toArtinGaloisNs814.toConvexMeasureNs1988))
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨h_step_hyp_15184, hF⟩ := h_step_hyp_31388
  obtain ⟨h_step_hyp_14778, hR⟩ := ConvexMeasureNs922.exp_exists_lem_12 h_step_hyp_10084
  refine ⟨max (max h_step_hyp_15184 h_step_hyp_14778) 2, ?_⟩
  intro ce hce A
  obtain ⟨C₁, c₁, h1⟩ := hF ce (by omega) (A + 1)
  obtain ⟨matrixDef_284, h_le_hyp_12520⟩ := hR ce (by omega)
  obtain ⟨cF, h_step_hyp_58720⟩ := CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 h_step_hyp_10084 ce
  obtain ⟨IsSumEqPred54, hE⟩ := ConvexMeasureNs922.core_arithmetic_le_lem_936 A
  refine ⟨max C₁ 1, max (max (max c₁ matrixDef_284) (max cF IsSumEqPred54)) 11, ?_⟩
  intro w sc g h_card_lt_hyp h_mem_hyp_874 hG h_step_hyp_56632 h_le_hyp_8320 he Θ r hr1 hrn h_le_hyp_2382 hΘ prop_fld_1586 h_le_hyp_15186 h_step_hyp_40198 hη ϖ i₀ hi₀ hK hϖ U n' h_finrank_hyp_52 h_step_hyp_29268 hU
    R hR1 h_le_hyp_668 q q' _ _ norm_le_lem_540 h_step_hyp_62604 diff_on_diff_exists_lem_8 hq' J J'
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_hyp_55652 : sc.T ≤ g.β := le_trans (le_self_pow₀ val_fld_5822 (by omega)) h_mem_hyp_874.2.2.1
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hY : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [ConvexMeasureNs922.log_le_lem_1206 sc]) _
  have h_le_hyp_12118 : ∀ k, k ≤ max (max (max c₁ matrixDef_284) (max cF IsSumEqPred54)) 11 →
      (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ max (max (max c₁ matrixDef_284) (max cF IsSumEqPred54)) 11 :=
    fun k hk => pow_le_pow_right₀ h_mem_hyp_3552 hk
  have h_mem_hyp_258 : (1 : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast le_max_right C₁ 1)
  have h_le_hyp_11268 : ∀ k, k ≤ max (max (max c₁ matrixDef_284) (max cF IsSumEqPred54)) 11 → sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q' := by
    intro k hk
    have h_eq_hyp_8490 : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤
        sc.Y ^ sc.n * (g.β * sc.T) ^ max (max (max c₁ matrixDef_284) (max cF IsSumEqPred54)) 11 :=
      mul_le_mul_of_nonneg_left (h_le_hyp_12118 k hk) hY
    have h2' := le_mul_of_one_le_left
      (mul_nonneg hY (pow_nonneg (by linarith : (0 : ℝ) ≤ g.β * sc.T) (max (max (max c₁ matrixDef_284) (max cF IsSumEqPred54)) 11))) h_mem_hyp_258
    rw [mul_assoc] at hq'
    linarith
  have h_log_hyp_70 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have h_step_hyp_58010 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have h_log_le_hyp_568 : Real.log q' ≤ sc.T := by linarith
  have h_le_hyp_9324 : (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h3 : (1 : ℝ) ≤ 3 ^ r * (r + 1) := by
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := r)
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have h_ne_zero_hyp_1986 : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg val_fld_2864.le _)
    calc (q' : ℝ) * sc.T ^ 10 = (q' * sc.T ^ 10) * 1 := by ring
      _ ≤ (q' * sc.T ^ 10) * (3 ^ r * (r + 1)) := mul_le_mul_of_nonneg_left h3 h_ne_zero_hyp_1986
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_step_hyp_62604
  have hf_le : ∀ i, (fun i => if i ∈ U then n' else 0) i ≤ sc.n := by
    intro i
    dsimp only
    split_ifs <;> omega
  have h_step_hyp_19262 : ∀ i, (fun i => if i ∈ U then n' else 0) i ≠ 0 →
      i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
    intro i hi
    dsimp only at hi
    by_cases h : i ∈ U
    · exact hU i h
    · simp [h] at hi
  have hst : ∀ l : ℕ, ConvexMeasureNs1910 sc.n (IsSumLtPred10 g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => ConvexMeasureNs922.convex_measure_exists_lem_366 (ConvexMeasureNs922.convex_measure_mem_lem_410 g U n' r l) h_step_hyp_29268
  have hle : ∀ l : ℕ, ∀ j μ, IsSumLtPred10 g (fun i => if i ∈ U then n' else 0) r l j μ ≤ 1 :=
    fun l => ConvexMeasureNs922.convex_measure_le_lem_3120 g _ hr1 l
  have hon : ∀ l : ℕ, g.CoreArithmeticNs2604 (IsSumLtPred10 g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => ConvexMeasureNs922.convex_measure_le_lem_976 g _ r l
  have h_mem_hyp_2884 : g.β⁻¹ ≤ sc.τ := h_card_lt_hyp.1.2
  have h_step_hyp_40286 : ArtinGaloisNs1314 cF sc g sc.T := ConvexMeasureNs922.combinatorics_graph_prop_lem_716 (by omega) h_mem_hyp_874
  have h_le_hyp_14450 : (g.β * sc.T) ^ cF ≤ sc.G := (h_le_hyp_12118 cF (by omega)).trans hG
  have val_fld_1388 : ∀ l : Fin (r + 1), w.ConvexMeasureNs1206 sc q' (IsSumLtPred10 g (fun i => if i ∈ U then n' else 0) r l) := fun l =>
    (h_step_hyp_58720 w sc g h_step_hyp_40286 h_le_hyp_14450 he h_mem_hyp_2884 _ q' (hst l) (hon l) (hle l) (h_le_hyp_11268 cF (by omega)) h_log_le_hyp_568).some
  have h_step_hyp_55328 : ∀ l : Fin (r + 1),
      w.ConvexMeasureNs1206 sc q' (fun j μ => IsSumLtPred10 g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := fun l =>
    (h_step_hyp_58720 w sc g h_step_hyp_40286 h_le_hyp_14450 he h_mem_hyp_2884 _ q' (ConvexMeasureNs922.artin_galois_eq_lem_208 _ (hst l)) (ConvexMeasureNs922.convex_measure_eq_lem_5388 _ (hon l))
      (fun j μ => tsub_le_self.trans (hle l j μ)) (h_le_hyp_11268 cF (by omega)) h_log_le_hyp_568).some
  have hi₀' : ⌈(C₁ : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    have hl : 0 ≤ Real.log Θ := Real.log_nonneg h_le_hyp_10286
    have hC : (C₁ : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left C₁ 1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hl) g.val_fld_6058.le
  have h_le_hyp_7012 : (C₁ : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c₁ ≤ q' := by
    have hC : (C₁ : ℝ) ^ r ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_max_left C₁ 1) r
    have hb : 0 ≤ (g.β * sc.T) ^ c₁ := pow_nonneg (by linarith) _
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hC hY) (h_le_hyp_12118 c₁ (by omega)) hb
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hY)).trans hq'
  have hA := h1 w sc g (ConvexMeasureNs922.convex_measure_eq_lem_2612 (by omega) h_card_lt_hyp) (ConvexMeasureNs922.combinatorics_graph_prop_lem_716 (by omega) h_mem_hyp_874)
    ((h_le_hyp_12118 c₁ (by omega)).trans hG) h_step_hyp_56632 ((pow_le_pow_right₀ val_fld_2938 (by omega)).trans h_le_hyp_8320) he Θ r hr1 hrn h_le_hyp_2382 hΘ
    ((pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans prop_fld_1586) h_le_hyp_15186 h_step_hyp_40198 hη ϖ i₀ hi₀' hK hϖ
    (fun i => if i ∈ U then n' else 0) hf_le h_step_hyp_19262 R hR1 h_le_hyp_668 q q' h_step_hyp_62604 diff_on_diff_exists_lem_8 h_le_hyp_7012 J val_fld_1388
  have h_eq_hyp_4032 := PolynomialRingsNs52.MatrixLinearExpansionNs.card_prop_lem_8 (5 * r : ℝ≥0) hA
  have hB := ConvexMeasureNs922.convex_measure_prop_lem_1342 (w := w) (10 * r : ℝ≥0) (1 / 2)
    (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (val_fld_1388 α.2).toArtinGaloisNs814.toConvexMeasureNs1988)
  rw [show (10 * r : ℝ≥0) * (1 / 2) = 5 * r by apply NNReal.eq; push_cast; ring] at hB
  have h_step_hyp_48338 : ConvexMeasureNs326 h_step_hyp_14778 sc g := ConvexMeasureNs922.convex_measure_eq_lem_2612 (by omega) h_card_lt_hyp
  have h_step_hyp_28538 : ArtinGaloisNs1314 matrixDef_284 sc g sc.T := ConvexMeasureNs922.combinatorics_graph_prop_lem_716 (by omega) h_mem_hyp_874
  have h_step_hyp_61504 : (g.β * sc.T) ^ matrixDef_284 ≤ sc.G := (h_le_hyp_12118 matrixDef_284 (by omega)).trans hG
  have artin_galois_le_lem_3434 : ∀ l : Fin (r + 1),
      PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.card_prop_lem_8 (1 / 2) (val_fld_1388 l).toArtinGaloisNs814.toConvexMeasureNs1988) (h_step_hyp_55328 l).toArtinGaloisNs814.toConvexMeasureNs1988 (ConvexMeasureNs1482.tendstoDef sc 4) := fun l =>
    h_le_hyp_12520 w sc g h_step_hyp_48338 h_step_hyp_28538 h_step_hyp_61504 h_step_hyp_56632 he _ n' h_step_hyp_29268 (ConvexMeasureNs922.convex_measure_mem_lem_410 g U n' r l) (hle l) (hon l) i₀ _
      (ConvexMeasureNs922.exp_le_of_log_lem_24 g hK) (ConvexMeasureNs922.log_exp_le_lem_162 g sc.artin_galois_le_lem_1846) (ConvexMeasureNs922.log_exists_of_exp_lem g U n' r l i₀ ϖ hϖ hU)
      q q' norm_le_lem_540 h_le_hyp_9324 diff_on_diff_exists_lem_8 (h_le_hyp_11268 matrixDef_284 (by omega)) (val_fld_1388 l) (h_step_hyp_55328 l)
  have h_step_hyp_51018 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := Real.rpow_nonneg val_fld_2864.le _
  have hC := ConvexMeasureNs1452.card_eq_lem_636 (θ := 1 / 2) h_step_hyp_51018 (fun α : Unit × Fin (r + 1) => val_fld_1388 α.2)
    (fun α => h_step_hyp_55328 α.2) (fun α => artin_galois_le_lem_3434 α.2)
  have hC' := PolynomialRingsNs52.MatrixLinearExpansionNs.smul (10 * r : ℝ≥0) hC
  have artin_galois_exists_of_submodule_matrix_lem : ∀ l : Fin (r + 1), IsSumLtPred8 g U r l =
      (10 : ℝ≥0) • (fun j μ => IsSumLtPred10 g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := by
    intro l
    rw [ConvexMeasureNs922.convex_measure_mem_lem_498 g U hr1 h_finrank_hyp_52 l, smul_smul]
    norm_num
  have hD := ConvexMeasureNs1452.card_eq_lem_188 (10 : ℝ≥0) (fun α : Unit × Fin (r + 1) => h_step_hyp_55328 α.2)
    (fun α => cast (congrArg (fun b => w.ConvexMeasureNs1206 sc q' b) (artin_galois_exists_of_submodule_matrix_lem α.2)) (J' α.2))
  have hD' := PolynomialRingsNs52.MatrixLinearExpansionNs.smul (r : ℝ≥0) hD
  have h_eq_hyp_7726 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) =>
      (cast (congrArg (fun b => w.ConvexMeasureNs1206 sc q' b) (artin_galois_exists_of_submodule_matrix_lem α.2)) (J' α.2)).toArtinGaloisNs814.toConvexMeasureNs1988) =
      ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (J' α.2).toArtinGaloisNs814.toConvexMeasureNs1988 := by
    congr 1
    funext α
    exact convex_measure_eq_lem_2318 (artin_galois_exists_of_submodule_matrix_lem α.2) (J' α.2)
  intro X hX
  have e1 := h_eq_hyp_4032 X hX
  have e2 := hB X hX
  have matrix_linear_eq_lem_9940 := hC' X hX
  have matrix_linear_eq_lem_662 := hD' X hX
  rw [h_eq_hyp_7726] at matrix_linear_eq_lem_662
  have hd : (ConvexMeasureNs1988.smul (10 * r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (h_step_hyp_55328 α.2).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X =
      (ConvexMeasureNs1988.smul (r : ℝ≥0) (ConvexMeasureNs1988.smul 10 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (h_step_hyp_55328 α.2).toArtinGaloisNs814.toConvexMeasureNs1988))).Y X := by
    show (10 * r : ℝ≥0) • _ = (r : ℝ≥0) • (10 : ℝ≥0) • _
    rw [smul_smul, mul_comm]
  rw [← hd] at matrix_linear_eq_lem_662
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = ((r + 1 : ℕ) : ℝ) := by simp
  rw [hcard] at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  have h_exp_le_hyp_114 := hE sc ce (by omega) he Θ r h_le_hyp_2382 hΘ ((pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans prop_fld_1586)
  have h_eq_hyp_6180 := dist_triangle4 ((PolynomialRingsNs52.card_prop_lem_8 (5 * r : ℝ≥0) (zmodDef_10 r 0 J q' ϖ R)).Y X)
    ((PolynomialRingsNs52.card_prop_lem_8 (5 * r : ℝ≥0) (ConvexMeasureNs1988.smul (10 * r : ℝ≥0)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (val_fld_1388 α.2).toArtinGaloisNs814.toConvexMeasureNs1988))).Y X)
    ((ConvexMeasureNs1988.smul (10 * r : ℝ≥0) (PolynomialRingsNs52.card_prop_lem_8 (1 / 2)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (val_fld_1388 α.2).toArtinGaloisNs814.toConvexMeasureNs1988))).Y X)
    ((ConvexMeasureNs1988.smul (10 * r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (h_step_hyp_55328 α.2).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X)
  have h_eq_hyp_1658 := dist_triangle ((PolynomialRingsNs52.card_prop_lem_8 (5 * r : ℝ≥0) (zmodDef_10 r 0 J q' ϖ R)).Y X)
    ((ConvexMeasureNs1988.smul (10 * r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (h_step_hyp_55328 α.2).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X)
    ((ConvexMeasureNs1988.smul (r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Unit × Fin (r + 1) => (J' α.2).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X)
  linarith

end ArtinDedekindLSeries.Full.ConvexMeasureNs392
