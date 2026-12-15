module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.FullConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs130ExpLeLog
public import Proofs.CoreArithmetic.CoreArithmeticNs2072CoreArithmetic100
public import Proofs.CoreArithmetic.BaseLogIff2
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic3648
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs556CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3296

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

set_option maxHeartbeats 800000 in
theorem log_le_lem_940 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r M : ℕ) (g : ℤ → ℕ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η M → r + 1 ≤ M → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m (fun _ : Unit => g) → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : w.ConvexMeasureNs1206 sc Q₁ ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 g).convex_measure_eq_lem_2594 h η))
      (J₀ : ∀ l : Fin (r + 1), w.ConvexMeasureNs1206 sc Q₀ ((IsCoreArithmeticLtPred40 r g l).convex_measure_eq_lem_2594 h η)),
    ∀ R : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
      MatrixLinearExpansionNs (Full.zmodDef_10 r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (ConvexMeasureNs1988.smul (10 * r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β : Unit × Fin (r + 1) => (J₀ β.2).toArtinGaloisNs814.toConvexMeasureNs1988))
        (Θ ^ (-A)) := by
  obtain ⟨h_step_hyp_15184, h_step_hyp_31388⟩ := Full.coreArithmeticDef_8 hT hH
  refine ⟨h_step_hyp_15184, fun ce hce A => ?_⟩
  obtain ⟨C, cF, hF⟩ := h_step_hyp_31388 ce hce ⌈A⌉₊
  obtain ⟨c', hD⟩ := CoreArithmeticNs130.log_le_lem_786 h_step_hyp_15184 (max cF C)
  refine ⟨c' + cF + C + 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r M g h_step_hyp_62178 hSt hrM hr1 hrm hmn h_lin_indep_not_hyp h_step_hyp_56632 Q₁ Q₀ _ _ hQ h_log_hyp_64 h_step_hyp_34450 J J₀ R hR1 h_le_hyp_668
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_step_hyp_56632.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hSt.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_le_hyp_4388
  have h_eq_hyp_7168 : Θ ^ c ≤ sc.T := hSt.pow_le
  have h_le_hyp_462 : Θ ^ c' ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans h_eq_hyp_7168
  have h_le_hyp_8756 : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans h_eq_hyp_7168
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans h_step_hyp_62178.prop_fld_1688
  have hh : 0 < h := by linarith
  have hη : 0 < η := hSt.coeff_eq_lem_930
  have val_fld_128 : η ≤ 1 / 50 := hSt.convex_measure_le_lem_2342.trans (by norm_num)
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hSt.prop_fld_2204 h_step_hyp_62178.inj_le_lem_42)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have h_eq_hyp_3768 := CutOutInWeight.CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx (show c' ≤ c by omega) h_step_hyp_62178
  have h_step_hyp_17040 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_hyp_10286
  have hi₀ : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) < (C : ℝ) * Real.log Θ / η + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_hyp_17040) hη.le)
    have h2 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ (C : ℝ) * Real.log Θ + η := by
      have := mul_le_mul_of_nonneg_right h1.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      exact this
    have h3 : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have h4 := mul_le_mul_of_nonneg_right h3 h_step_hyp_17040
    have h5 : η ≤ 1 := by linarith [hSt.convex_measure_le_lem_2342]
    linarith
  obtain ⟨h_step_hyp_6722, h_eq_hyp_6304, h_mem_hyp_2032⟩ := hD ce B x sc h η Θ hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊ h_eq_hyp_3768 hce h_step_hyp_56632 h_le_hyp_4388 h_le_hyp_462
    hSt.eta hi₀ rfl
  have h_le_hyp_2972 : (1 : ℝ) ≤ (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β := (one_le_pow₀ val_fld_5822).trans h_eq_hyp_6304.2.2.1
  have h_step_hyp_57952 : (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β ≤ h := by
    show h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      linarith))
  have h_le_hyp_5008 : (1 : ℝ) ≤ (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T := by nlinarith
  have h_log_hyp_106 : ((Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_le_hyp_5008 (le_max_left cF C)).trans h_mem_hyp_2032
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_le_hyp_4734).trans h_step_hyp_62178.prop_fld_2206
  have h_le_hyp_8320 : sc.G ^ cF ≤ sc.ω.Λ := (pow_le_pow_right₀ val_fld_2938 (by omega)).trans h_step_hyp_62178.prop_fld_1084
  have hrn : r ≤ sc.n := hrm.trans (by exact_mod_cast hmn)
  have h_le_hyp_2382 : (r : ℝ) ≤ Θ := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hrM
    push_cast at h1
    linarith [hSt.names]
  have h_log_hyp_580 : Real.log ((Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ≤ Θ :=
    (Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right h_step_hyp_57952 val_fld_2864.le)).trans hSt.hT
  have hϖ : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) = 2 / 5 * ((Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * Real.exp ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) * (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).η)) := by
    rw [Real.coe_toNNReal _ (by linarith)]
    show 2 / 5 * h = 2 / 5 * (h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) * Real.exp (((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η))
    rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have matrix_eq_lem_224 : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≤ sc.n := fun i => (h_lin_indep_not_hyp.1 () _).trans (by exact_mod_cast hmn)
  have h_eq_hyp_9116 : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≠ 0 → i < (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).K ∧
      (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).absDef_114 i ⊆ Set.Icc (3 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) (4 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) := by
    intro i hi
    rw [Real.coe_toNNReal _ (by linarith)]
    exact CoreArithmeticNs2072.log_lt_of_exp_lem_4 hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ (h_lin_indep_not_hyp.2 ()) i hi
  have h_le_hyp_12870 : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) * sc.G ^ 2 ≤ R := by
    rw [Real.coe_toNNReal _ (by linarith)]
    exact hR1
  have h_step_hyp_33500 : (C : ℝ) ≤ sc.Y := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) C
    have h2C : (1 + 1 : ℝ) ^ C ≤ Θ ^ C := pow_le_pow_left₀ (by norm_num) (by linarith) C
    have h3 : Θ ^ C ≤ Θ ^ c := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
    have h4 : sc.T ≤ h * sc.T := le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740
    have h5 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ h_le_hyp_4734 (by omega)
    have core_arithmetic_eq_lem_23628 : (h * sc.T) ^ c ≤ sc.Y := h_step_hyp_62178.convex_measure_le_lem_1784.trans sc.combinatorics_graph_le_lem_1604
    linarith
  have h_le_hyp_11368 : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ h_le_hyp_4734).trans h_step_hyp_62178.convex_measure_le_lem_1784).trans sc.combinatorics_graph_le_lem_1604
  have h_mem_hyp_2608 : (0 : ℝ) ≤ sc.Y := by linarith
  have h_mem_hyp_258 : (C : ℝ) ^ r ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_33500 r).trans (pow_le_pow_right₀ h_le_hyp_11368 hrn)
  have h_le_hyp_12984 : ((Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right h_step_hyp_57952 val_fld_2864.le) cF).trans
      (pow_le_pow_right₀ h_le_hyp_4734 (by omega))
  have h_step_hyp_39882 : sc.Y ^ sc.n * sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ h_le_hyp_11368 (by omega)
  have h_det_ne_zero_hyp_2 : (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ Q₀ := by
    calc (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * (h * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right h_mem_hyp_258 (pow_nonneg h_mem_hyp_2608 _)) h_le_hyp_12984 (pow_nonneg (by linarith) _)
            (mul_nonneg (pow_nonneg h_mem_hyp_2608 _) (pow_nonneg h_mem_hyp_2608 _))
      _ ≤ sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c := mul_le_mul_of_nonneg_right h_step_hyp_39882 (pow_nonneg (by linarith) _)
      _ ≤ Q₀ := h_step_hyp_34450
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = Full.IsSumLtPred18 (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) →
      ∀ (a' : Fin (r + 1) → ℕ → ℝ → ℝ≥0), (∀ l, a' l = Full.IsSumLtPred10 (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l) →
      ∀ (J : w.ConvexMeasureNs1206 sc Q₁ a) (J₀ : ∀ l, w.ConvexMeasureNs1206 sc Q₀ (a' l)),
      MatrixLinearExpansionNs (Full.zmodDef_10 r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (ConvexMeasureNs1988.smul (10 * r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β : Unit × Fin (r + 1) => (J₀ β.2).toArtinGaloisNs814.toConvexMeasureNs1988))
        (Θ ^ (-((⌈A⌉₊ : ℕ) : ℝ))) := by
    intro a ha a' ha' J J₀
    obtain rfl : a' = fun l : Fin (r + 1) => Full.IsSumLtPred10 (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l := funext ha'
    subst ha
    exact hF w sc (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) h_step_hyp_6722 (AnalyticZeroFree.CombinatoricsGraphNs556.combinatorics_graph_prop_lem_716 h_eq_hyp_6304 (le_max_left cF C)) h_log_hyp_106 h_step_hyp_56632 h_le_hyp_8320 h_step_hyp_62178.polynomial_rings_iff_lem_178
      Θ r hr1 hrn h_le_hyp_2382 h_le_hyp_4388 h_le_hyp_8756 hSt.coreArithmeticDef_1150 h_log_hyp_580 (show η ≤ 1 / 10 by linarith [hSt.convex_measure_le_lem_2342]) _ ⌈(C : ℝ) * Real.log Θ / η⌉₊ le_rfl le_rfl
      hϖ (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) matrix_eq_lem_224 h_eq_hyp_9116 R h_le_hyp_12870 h_le_hyp_668 Q₁ Q₀ hQ h_log_hyp_64 h_det_ne_zero_hyp_2 J J₀
  have h_eq_hyp_1326 := key _ (by rw [Base.core_arithmetic_eq_lem_25748, CoreArithmeticNs2072.log_eq_of_exp_lem_8 hη ⌈(C : ℝ) * Real.log Θ / η⌉₊ (h_lin_indep_not_hyp.2 ())]) _
    (fun l => (CoreArithmeticNs2072.log_eq_of_exp_lem_6 hh hη val_fld_128 ⌈(C : ℝ) * Real.log Θ / η⌉₊ (h_lin_indep_not_hyp.2 ()) r l).symm) J J₀
  intro X hX
  refine (h_eq_hyp_1326 X hX).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (neg_le_neg (Nat.le_ceil A))

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3296
