module
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3944

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.ConvexMeasureNs188

open Classical

theorem matrixLinearDef_886 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (CoreArithmeticNs286 : ℕ) (D R o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ CoreArithmeticNs286 →
    (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ S : CoreArithmeticStruct474 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.ConvexMeasureNs1206 sc Q₁ ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g a)).convex_measure_eq_lem_2594 h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      3 * (100 / ((Real.toNNReal (2 / 5 * h)) : ℝ)) ≤ 2 / 5 * (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  refine ⟨0, fun ce _ => ⟨0, fun C _ A => ⟨max 1 (⌈A⌉₊ + 2), ?_⟩⟩⟩
  intro c hc Θ B x w sc h η m r σ₀ _ _ g q q' _ _ CoreArithmeticNs286 D R o ε U δ hE hS
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ coeff_ne_zero_of_val_lem
  intros
  haveI := coeff_ne_zero_of_val_lem
  have hΘ : (100 : ℝ) ≤ Θ := hS.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_eq_hyp_4984 : 0 < Θ := by linarith
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc
  have h_step_hyp_61688 : ⌈A⌉₊ + 2 ≤ c := le_trans (le_max_right _ _) hc
  have h_exp_le_hyp_2 : Θ ^ c ≤ sc.T := hS.pow_le
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_hyp_10286) h_exp_le_hyp_2
  have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
  have hh : Θ ^ c ≤ h := h_exp_le_hyp_2.trans (h_mem_hyp_1064.trans hE.prop_fld_1688)
  have h_step_hyp_34548 : A + 2 ≤ (c : ℝ) := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ + 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast h_step_hyp_61688
    push_cast at h2
    linarith
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ (A + 2) ≤ h := by
    calc Θ ^ (A + 2) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 h_step_hyp_34548
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ h := hh
  have ha0 : 0 < Θ ^ A := Real.rpow_pos_of_pos h_eq_hyp_4984 A
  have h_le_hyp_2356 : (10000 : ℝ) ≤ Θ ^ 2 := by
    calc (10000 : ℝ) = 100 ^ 2 := by norm_num
      _ ≤ Θ ^ 2 := by gcongr
  have hh' : Θ ^ A * 10000 ≤ h := by
    rw [Real.rpow_add h_eq_hyp_4984, Real.rpow_two] at deriv_coeff_nat_deg_le_lem_6
    exact (mul_le_mul_of_nonneg_left h_le_hyp_2356 ha0.le).trans deriv_coeff_nat_deg_le_lem_6
  have h_le_hyp_2020 : 0 < h := lt_of_lt_of_le (by positivity) hh'
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos)
  rw [Real.coe_toNNReal _ (by linarith), Real.rpow_neg h_eq_hyp_4984.le]
  have hinv : 10000 ≤ (Θ ^ A)⁻¹ * h := by
    rw [le_inv_mul_iff₀ ha0]
    exact hh'
  have h_step_hyp_37166 : 0 < (Θ ^ A)⁻¹ := inv_pos.2 ha0
  have key : 3 * (100 / (2 / 5 * h)) ≤ 2 / 5 * (Θ ^ A)⁻¹ := by
    rw [show 3 * (100 / (2 / 5 * h)) = 750 / h by field_simp; ring, div_le_iff₀ h_le_hyp_2020]
    calc (750 : ℝ) ≤ 2 / 5 * 10000 := by norm_num
      _ ≤ 2 / 5 * ((Θ ^ A)⁻¹ * h) := by gcongr
      _ = 2 / 5 * (Θ ^ A)⁻¹ * h := by ring
  calc 3 * (100 / (2 / 5 * h)) ≤ 2 / 5 * (Θ ^ A)⁻¹ := key
    _ = 2 / 5 * ((Θ ^ A)⁻¹ * 1) := by ring
    _ ≤ 2 / 5 * ((Θ ^ A)⁻¹ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by gcongr

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3944
