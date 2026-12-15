module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.ConvexMeasureNs1482CardZmodEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1988CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1988Log26

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3816

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem convex_measure_le_lem_1448 {Θ T : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 1000 ≤ c) (deriv_coeff_nat_deg_le_lem_6 : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hc' : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  calc Θ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
    _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)
    _ = (Θ ^ c) ^ (1 / 1000 : ℝ) := by rw [Real.rpow_mul h0, Real.rpow_natCast]
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (pow_nonneg h0 c) deriv_coeff_nat_deg_le_lem_6 (by norm_num)

theorem core_arithmetic_le_lem_2554 {Θ T a : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (deriv_coeff_nat_deg_le_lem_6 : Θ ^ c ≤ T) (ha : 3 * a ≤ c) :
    T ^ (-(1 / 3 : ℝ)) ≤ Θ ^ (-a) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hpos : 0 < Θ ^ ((c : ℝ) * (1 / 3)) := Real.rpow_pos_of_pos (by linarith) _
  have hle : Θ ^ ((c : ℝ) * (1 / 3)) ≤ T ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_mul h0, Real.rpow_natCast]
    exact Real.rpow_le_rpow (pow_nonneg h0 c) deriv_coeff_nat_deg_le_lem_6 (by norm_num)
  have val_fld_2864 : 0 ≤ T := le_trans (pow_nonneg h0 c) deriv_coeff_nat_deg_le_lem_6
  calc T ^ (-(1 / 3 : ℝ)) = (T ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg val_fld_2864 _
    _ ≤ (Θ ^ ((c : ℝ) * (1 / 3)))⁻¹ := inv_anti₀ hpos hle
    _ = Θ ^ (-((c : ℝ) * (1 / 3))) := (Real.rpow_neg h0 _).symm
    _ ≤ Θ ^ (-a) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)

theorem card_le_lem_390 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (CoreArithmeticNs286 : ℕ) (D R o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ CoreArithmeticNs286 →
    (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : CoreArithmeticStruct474 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α : σ₀ × Fin (r + 1) => (IsCoreArithmeticLtPred40 r (g α.1) α.2).convex_measure_eq_lem_2594 h η)
        (coreArithmeticDef_2248 r S.st.y q' (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨h_step_hyp_47712, hU⟩ := CoreArithmeticNs1988.card_le_lem_876 hH hT
  refine ⟨max h_step_hyp_47712 20, fun ce hce => ?_⟩
  obtain ⟨h_step_hyp_26762, hU⟩ := hU ce (le_of_max_le_left hce)
  obtain ⟨IsSumEqPred54, hE⟩ := CoreArithmeticNs1988.log_card_le_lem_124 hH ce
  refine ⟨max h_step_hyp_26762 0, fun C hC A => ?_⟩
  obtain ⟨h_le_hyp_6934, hU⟩ := hU C (le_of_max_le_left hC) (A + 1)
  refine ⟨max (max h_le_hyp_6934 IsSumEqPred54) (2500 + ⌈3 * |A| + 3⌉₊), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ CoreArithmeticNs286 D R o ε U δ h_step_hyp_62178 h_step_hyp_55878 h1r hrm hmn h_step_hyp_33998 h_lt_hyp_1032 h_le_hyp_6070 h_step_hyp_62604 hlq hq' h_le_hyp_8984 h_le_hyp_6664
    hε0 prop_fld_734 hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 prop_fld_1244 val_fld_4958 polynomial_rings_le_lem_644 S
  have val_fld_5594 : 0 ≤ C := le_trans (le_max_right _ _) hC
  have hcU : h_le_hyp_6934 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_step_hyp_39136 : IsSumEqPred54 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_le_hyp_2026 : 2500 + ⌈3 * |A| + 3⌉₊ ≤ c := le_trans (le_max_right _ _) hc
  have h_le_hyp_10296 : 2500 ≤ c := le_trans (Nat.le_add_right _ _) h_le_hyp_2026
  have h_step_hyp_61688 : 3 * |A| + 3 ≤ (c : ℝ) := by
    have h1 : (3 * |A| + 3 : ℝ) ≤ (⌈3 * |A| + 3⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((2500 + ⌈3 * |A| + 3⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast h_le_hyp_2026
    push_cast at h2
    linarith
  have h_le_hyp_3372 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have h_le_hyp_4388 : 100 ≤ Θ := h_step_hyp_55878.ge
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ c ≤ sc.T := h_step_hyp_55878.pow_le
  have prop_fld_1586 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_hyp_10286 (by omega)) deriv_coeff_nat_deg_le_lem_6
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_7102 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := convex_measure_le_lem_1448 h_le_hyp_10286 (by omega) deriv_coeff_nat_deg_le_lem_6
  have hTi : ConvexMeasureNs1482.IsTendstoEqPred20 sc := by
    refine ⟨?_, le_trans h_step_hyp_55878.coreArithmeticDef_1150 h_le_hyp_7102, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (5000 : ℕ) = 2 * 2500 by norm_num, pow_mul]; norm_num
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 _
        _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_hyp_10286 h_le_hyp_10296
        _ ≤ sc.T := deriv_coeff_nat_deg_le_lem_6
    · rw [h_step_hyp_62178.polynomial_rings_iff_lem_178, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg val_fld_2864.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 h_le_hyp_3372)
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans h_step_hyp_55878.names h_le_hyp_7102
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_eq_hyp_6 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  intro Q _ hQq h_eq_hyp_6570 J
  have h_step_hyp_44270 : ∀ α, (q' : ℝ) * sc.T ^ 10 ≤ Q α := hQq
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    obtain ⟨a⟩ := coeff_ne_zero_of_val_lem
    exact ⟨(a, 0)⟩
  obtain ⟨α₀, -, hα₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty Q
  set K : ℕ := ⌈sc.T ^ 4⌉₊ with hK
  have val_fld_1524 : sc.T ^ 4 ≤ (K : ℝ) := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ 2 * sc.T ^ 4 := by
    have := Nat.ceil_lt_add_one (pow_nonneg val_fld_2864.le 4)
    have h1 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
    rw [← hK] at this
    linarith
  have hK1 : (1 : ℝ) ≤ K := le_trans (one_le_pow₀ val_fld_5822) val_fld_1524
  set Q₀ : ℕ := Finset.univ.sup Q * K with h_step_hyp_43780
  have h_lt_hyp_676 : (0 : ℝ) < Q α₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α₀))
  have h_eq_hyp_7466 : (Q₀ : ℝ) = Q α₀ * K := by rw [h_step_hyp_43780, hα₀]; push_cast; ring
  have h_le_hyp_7212 : (Q α₀ : ℝ) ≤ Q₀ := by rw [h_eq_hyp_7466]; nlinarith
  have h_lt_hyp_814 : (0 : ℝ) < Q₀ := lt_of_lt_of_le h_lt_hyp_676 h_le_hyp_7212
  haveI : NeZero Q₀ := ⟨by
    intro h0
    rw [h0] at h_lt_hyp_814
    simp at h_lt_hyp_814⟩
  have h_mem_hyp_1032 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ := by
    intro α
    have h1 : Q α ≤ Finset.univ.sup Q := Finset.le_sup (Finset.mem_univ α)
    have h2 : (Q α : ℝ) ≤ Q α₀ := by rw [← hα₀]; exact_mod_cast h1
    rw [h_eq_hyp_7466]
    exact mul_le_mul h2 val_fld_1524 (pow_nonneg val_fld_2864.le 4) h_lt_hyp_676.le
  have h_log_le_hyp_1158 : Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T := by
    rw [h_eq_hyp_7466, Real.log_mul h_lt_hyp_676.ne' (by linarith)]
    have h1 := (h_eq_hyp_6570 α₀).2
    have h2 : Real.log (K : ℝ) ≤ Real.log (2 * sc.T ^ 4) := Real.log_le_log (by linarith) hK2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  have h_log_le_hyp_986 : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : 0 ≤ C * sc.n := mul_nonneg val_fld_5594 (Nat.cast_nonneg _)
    have h2 : (5 : ℝ) ≤ c := by
      have : (2500 : ℝ) ≤ c := by exact_mod_cast h_le_hyp_10296
      linarith
    have h3 : 5 * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h2 h_log_height_hyp_12
    have h4 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
    linarith
  have h_le_hyp_1156 : (q' : ℝ) * sc.T ^ 10 ≤ Q₀ := le_trans (h_step_hyp_44270 α₀) h_le_hyp_7212
  have h_log_le_hyp_946 : 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ :=
    le_trans (h_eq_hyp_6570 α₀).1 (Real.log_le_log h_lt_hyp_676 h_le_hyp_7212)
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have h_ne_zero_hyp_1986 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have h_step_hyp_59784 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ := by
    exact le_trans hq' (le_trans (le_mul_of_one_le_right h_ne_zero_hyp_1986 h_ne_zero_hyp_2010) h_le_hyp_1156)
  obtain ⟨J₀⟩ := hE c h_step_hyp_39136 Θ B x w sc h η m r σ₀ g h_step_hyp_62178 h_step_hyp_55878 h1r hrm hmn h_step_hyp_33998 h_lt_hyp_1032 h_le_hyp_6070 hTi Q₀ h_step_hyp_59784 h_log_le_hyp_986
  have h₀ := hU c hcU Θ B x w sc h η m r σ₀ g q q' CoreArithmeticNs286 D R o ε U δ h_step_hyp_62178 h_step_hyp_55878 h1r hrm hmn h_step_hyp_33998 h_lt_hyp_1032 h_le_hyp_6070 h_step_hyp_62604 hlq hq'
    h_le_hyp_8984 h_le_hyp_6664 hε0 prop_fld_734 hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 prop_fld_1244 val_fld_4958 polynomial_rings_le_lem_644 hTi S Q₀ h_le_hyp_1156 h_log_le_hyp_946 h_log_le_hyp_1158 J₀
  have hq4 : ∀ α, ((fun _ : σ₀ × Fin (r + 1) => q') α : ℝ) * sc.T ^ 4 ≤ Q α := by
    intro α
    have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left h1 h_ne_zero_hyp_1986) (h_step_hyp_44270 α)
  have hd := ConvexMeasureNs1482.computable_abs_le_lem (Q₀ := fun _ : σ₀ × Fin (r + 1) => Q₀) (Q := Q) hTi hσ
    (coreArithmeticDef_2248 r S.st.y q' (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286) (fun _ => h_log_le_hyp_986) J₀ h₀ hq4 (fun α => h_mem_hyp_1032 α) J
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hd ?_
  have he : ConvexMeasureNs1482.tendstoDef sc 1 ≤ Θ ^ (-(A + 1)) := by
    have : ConvexMeasureNs1482.tendstoDef sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by simp [ConvexMeasureNs1482.tendstoDef]
    rw [this]
    exact core_arithmetic_le_lem_2554 h_le_hyp_10286 deriv_coeff_nat_deg_le_lem_6 (by have := le_abs_self A; linarith)
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add (by linarith), Real.rpow_neg_one]
    have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h_le_hyp_4388) h1
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul_of_nonneg_right (by linarith) hs

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3816
