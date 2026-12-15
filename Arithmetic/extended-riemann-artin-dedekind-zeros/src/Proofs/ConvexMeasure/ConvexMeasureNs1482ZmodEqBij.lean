module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart108
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1482CardZmodEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs508ZmodEq38
public import Proofs.ConvexMeasure.ConvexMeasureNs2118ZmodEq8
public import Proofs.ConvexMeasure.ConvexMeasureNs2118ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs620ConvexMeasureExpPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem zmod_eq_of_bij_lem_2 {Q₀ q' : σ → ℕ} (d : ∀ α, ZMod (q' α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => IsZmodZmodEqPred20 a d := by
  have e : (fun a : (∀ α, ZMod (Q₀ α)) => IsZmodZmodEqPred20 a d) =
      ⇑(Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))) := by
    funext a; rfl
  rw [e]; exact Equiv.bijective _


private theorem convex_measure_prop_of_log_card_lem_82 (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q' : σ → ℕ} [∀ α, NeZero (q' α)] (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (h_step_hyp_43780 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (h_le_hyp_12938 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α) (h_log_hyp : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J₀ : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (p α)) (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p α))
    (h₀ : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) y (δ * √(Fintype.card σ))) :
    Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (core_arithmetic_prop_of_inj_lem 1 q' y)
      ((δ + tendstoDef sc 1) * √(Fintype.card σ)) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_6406 : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ val_fld_5822 (by norm_num))
  have prop_fld_1538 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_le_hyp_8384 : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ := by positivity
  have h_le_hyp_1618 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) val_fld_6406
  have h_step_hyp_4534 : ∀ α, (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := fun α => by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact h_step_hyp_43780 α
  have h_step_hyp_58010 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_mem_hyp_2086 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_lt_hyp_814 : ∀ α, (0 : ℝ) < Q₀ α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₀ α))
  have h_step_hyp_43328 : ∀ α, Real.log (q α) ≤ sc.T := fun α => by
    have h_le_hyp_11202 : (q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (h_mem_hyp_2086 α).le (one_le_pow₀ val_fld_5822)) (h_step_hyp_43780 α)
    exact le_trans (Real.log_le_log (h_mem_hyp_2086 α) h_le_hyp_11202) (le_trans (h_log_hyp α) h_step_hyp_58010)
  have h₁ := ConvexMeasureNs2118.zmod_eq_of_log_lem (sc := sc) q' J₀ y h₀ h_le_hyp_1618 h_le_hyp_8384 h_step_hyp_4534 h_step_hyp_43328
  have hn := ConvexMeasureNs2118.convex_measure_prop_of_log_card_lem_22 hT hσ hQ h_log_hyp J₀ J
  have hMod := ConvexMeasureNs2118.card_eq_of_log_lem_4 hT hσ h_log_hyp J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl
  have hw := ConvexMeasureNs2118.inj_card_zmod_ne_zero_lem (Q₀ := Q₀) val_fld_5822 hq h_le_hyp_12938
  have h_le_hyp_8702 : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ val_fld_5822 (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 val_fld_2864.le
        _ = sc.T ^ 4 := by ring
    have h_step_hyp_29554 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ h_step_hyp_58010
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have h₂ := PolynomialRingsNs52.computable_abs_le_lem (act' := fun B (V : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => IsZmodZmodEqPred20 B V.1)
    (fun d => zmod_eq_of_bij_lem_2 (Q₀ := Q) d.1) (ConvexMeasureNs2118.zmod_eq_lem_842 (Q₀ := Q₀) (Q := Q)) 1 hn hMod h_le_hyp_8702 hτ1
    (by simpa only using hw) h₁
  have h₃ := convex_measure_prop_lem_1648 (h_step_hyp_41042 := IsZmodZmodEqPred20) (fun _ _ => rfl) h₂
  refine polynomial_rings_prop_lem_1776 h₃ ?_
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_log_hyp α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add val_fld_2864 _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
          _ = sc.T := Real.rpow_one _
  have hb := ConvexMeasureNs2118.sum_le_lem_506 hT prop_fld_1538 hσ h_le_hyp_8702 (by rw [mul_assoc]) hS0 hS
  nlinarith [hb]

theorem convex_measure_prop_of_log_card_lem_54 (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (h_mem_hyp_3974 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p α)))
    (h : ArtinGaloisMemNs2 sc p y lo U δ) : ArtinGaloisMemNs2 sc p (core_arithmetic_prop_of_inj_lem 1 q' y) lo (U - 10 * Real.log sc.T) (δ + tendstoDef sc 2) := by
  intro Q _ hQq h_le_hyp_1918 J
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_norm_hyp_30 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_mem_hyp_2086 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_lt_hyp_742 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  set Q₀ : σ → ℕ := fun α => ⌈max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4)⌉₊ with h_step_hyp_5042
  have h_step_hyp_42698 : ∀ α, max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) ≤ Q₀ α := fun α => Nat.le_ceil _
  have h_lt_hyp_814 : ∀ α, (0 : ℝ) < Q₀ α := fun α =>
    lt_of_lt_of_le (lt_of_lt_of_le (mul_pos (h_mem_hyp_2086 α) (pow_pos val_fld_2864 10)) (le_max_left _ _)) (h_step_hyp_42698 α)
  have h_step_hyp_49316 : ∀ α, NeZero (Q₀ α) := fun α => ⟨by exact_mod_cast (h_lt_hyp_814 α).ne'⟩
  have h_ne_zero_hyp_1046 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => le_trans (le_max_left _ _) (h_step_hyp_42698 α)
  have h_le_hyp_14684 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => le_trans (le_max_right _ _) (h_step_hyp_42698 α)
  have mvpolyPolyIdealDef_116 : ∀ k : ℕ, sc.T ^ k = Real.exp (k * Real.log sc.T) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log val_fld_2864]
  have h_log_hyp_568 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    have hlq : 0 ≤ Real.log (q α) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α)))
    have e1 : (q α : ℝ) ≤ Real.exp (U - 30 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (h_mem_hyp_2086 α)).mp (by linarith [h_mem_hyp_3974 α])
    have e2 : (Q α : ℝ) ≤ Real.exp (U - 10 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (h_lt_hyp_742 α)).mp (by linarith [(h_le_hyp_1918 α).2])
    have hm1 : (q α : ℝ) * sc.T ^ 10 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [mvpolyPolyIdealDef_116 10]
      calc (q α : ℝ) * Real.exp ((10 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 30 * Real.log sc.T) * Real.exp ((10 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
        _ = Real.exp (U - 20 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (U - 6 * Real.log sc.T) := Real.exp_le_exp.mpr (by linarith)
    have matrix_linear_eq_zero_lem_508 : (Q α : ℝ) * sc.T ^ 4 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [mvpolyPolyIdealDef_116 4]
      calc (Q α : ℝ) * Real.exp ((4 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 10 * Real.log sc.T) * Real.exp ((4 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
        _ = Real.exp (U - 6 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    have val_fld_2826 : 1 ≤ Real.exp (U - 6 * Real.log sc.T) := Real.one_le_exp (by linarith [h_mem_hyp_3974 α])
    have val_fld_6406 : (2 : ℝ) ≤ sc.T ^ 6 :=
      le_trans (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ val_fld_5822 (by norm_num))
    have h_le_hyp_642 : Real.exp U = Real.exp (U - 6 * Real.log sc.T) * sc.T ^ 6 := by
      rw [mvpolyPolyIdealDef_116 6, ← Real.exp_add]; congr 1; push_cast; ring
    have hlt : (Q₀ α : ℝ) < max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) + 1 :=
      Nat.ceil_lt_add_one (le_trans (mul_pos (h_mem_hyp_2086 α) (pow_pos val_fld_2864 10)).le (le_max_left _ _))
    have hmax := max_le hm1 matrix_linear_eq_zero_lem_508
    refine (Real.log_le_iff_le_exp (h_lt_hyp_814 α)).mpr ?_
    rw [h_le_hyp_642]
    nlinarith
  have h_log_le_hyp_920 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    refine le_trans (h_le_hyp_1918 α).1 (Real.log_le_log (h_lt_hyp_742 α) ?_)
    refine le_trans ?_ (h_le_hyp_14684 α)
    exact le_mul_of_one_le_right (h_lt_hyp_742 α).le (one_le_pow₀ val_fld_5822)
  have h_step_hyp_39224 := hex Q₀ h_ne_zero_hyp_1046 (fun α => ⟨h_log_le_hyp_920 α, by linarith [h_log_hyp_568 α]⟩)
  let J₀ : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (p α) := fun α => (h_step_hyp_39224 α).some
  have h₀ := h Q₀ h_ne_zero_hyp_1046 (fun α => ⟨h_log_le_hyp_920 α, h_log_hyp_568 α⟩) J₀
  have h_log_hyp : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_log_hyp_568 α]
  have h_le_hyp_12938 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α => by
    have h_le_hyp_7746 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
    calc (q' α : ℝ) * sc.T ^ 4 ≤ (q' α : ℝ) * sc.T ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) h_le_hyp_7746
      _ ≤ Q α := hQq α
  have he : tendstoDef sc 1 ≤ tendstoDef sc 2 := by
    unfold tendstoDef; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  exact polynomial_rings_prop_lem_1776 (convex_measure_prop_of_log_card_lem_82 hT hσ hq y h_ne_zero_hyp_1046 h_le_hyp_14684 h_le_hyp_12938 h_log_hyp J₀ J h₀)
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ArtinDedekindLSeries.ConvexMeasureNs1482
