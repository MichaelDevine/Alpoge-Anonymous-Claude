module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart64
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

namespace ArtinGaloisNs2016

variable (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364)

theorem artin_galois_eq_lem_1236 (h_step_hyp_58908 : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364) : NeZero w.m0 := ⟨Nat.pos_iff_ne_zero.mp w.val_fld_6436.val_fld_5288⟩

instance h_step_hyp_27904 : NeZero D.N₀ :=
  ⟨Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero⟩

instance val_fld_6640 (α : κ) : NeZero (D.M α) := by
  have h := NeZero.ne (sumDef_204 α)
  rw [D.prop_fld_952 α] at h
  exact ⟨mul_ne_zero (NeZero.ne D.N₀) (right_ne_zero_of_mul (left_ne_zero_of_mul h))⟩

instance h_step_hyp_56658 : NeZero D.v₁ := by
  refine ⟨fun h => ?_⟩
  have h1 := D.prop_fld_1288
  rw [h, Nat.cast_zero] at h1
  have h2 : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.artin_galois_le_lem_1846]) c
  linarith

instance h_step_hyp_5876 (α : κ) : NeZero (D.v' α) := by
  have h := NeZero.ne matrix_linear_exists_lem_1364
  rw [D.prop_fld_516 α] at h
  exact ⟨right_ne_zero_of_mul h⟩

def artinGaloisDef_1618 (X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) (i : κ × Fin D.N) : towerBound → convexMeasureDef_696 w.D (D.M i.1) :=
  fun o => zmodDef_256 w.m0 (D.M i.1) (X i o)

def IsArtinGaloisEqPred1792 (a : ℕ) (s : CoreArithmeticNs3364) : Prop :=
  s.ω = D.val_fld_3164.ω ∧ s.n = D.val_fld_3164.n ∧ s.lo = D.val_fld_3164.lo ∧ s.Y = D.val_fld_3164.Y ∧ s.T = D.val_fld_3164.T ∧ s.τ = D.val_fld_3164.τ ∧
    s.G = D.val_fld_3164.G ∧ s.e = (D.val_fld_3164.T ^ a)⁻¹ ∧ w.ArtinGaloisNs1530 a s D.g

def IsArtinGaloisEqPred1026 (s s₁ : CoreArithmeticNs3364) : Prop :=
  s₁.n = 1 ∧ s₁.ω = s.ω ∧ s₁.T = s.T ∧ s₁.e = s.e ∧ s₁.τ = s.τ ∧ s₁.G = s.G ∧ s₁.lo = s.lo ∧ s₁.Y = s.Y

def IsLogCardExistsPred8 (w : CombinatoricsGraphNs232 L) (s sU : CoreArithmeticNs3364) : Prop :=
  sU.ω = s.ω ∧ sU.n = s.n ∧ sU.lo = s.lo ∧ sU.Y = s.Y ∧ sU.T = s.T ∧ sU.τ = s.τ ∧
    sU.e = s.T ^ 2 * s.e ∧ sU.G = 50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * s.T * s.G ∧
    60 * (Fintype.card w.D : ℝ) * s.e ≤ sU.e ∧ (Fintype.card w.D : ℝ) * s.e + sU.e / 2 ≤ 1 / 10 ∧
    Real.log (s.G / s.e) ≤ sU.T

theorem artin_galois_prop_lem_2554 (a : ℕ) (ha : 20 ≤ a) (hc₁ : 4 * a + 4 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) :
    ∃ s s₁ sU : CoreArithmeticNs3364, IsArtinGaloisEqPred1792 D a s ∧ IsArtinGaloisEqPred1026 s s₁ ∧ IsLogCardExistsPred8 w s sU := by
  obtain ⟨-, -, -, -, -, -, h_mem_hyp_2884, hτ, he, -, -, -, h_card_lt_hyp⟩ := D.val_fld_4912
  set sc := D.val_fld_3164 with mvpoly_poly_supp_mem_lem_114
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hac : a ≤ c₁ := by omega
  have h_step_hyp_35408 : 0 < sc.T ^ a := pow_pos val_fld_2864 a
  have hG : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith
  have prop_fld_2202 : (100 : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.hundred
  have hd : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.convex_measure_le_lem_1108
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_lt_hyp_1864 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := h_card_lt_hyp.2.2.2
  have h_analytic_hyp_30 : w.ArtinGaloisNs2642 a sc D.g sc.T := CombinatoricsGraphNs232.ArtinGaloisNs2642.convex_measure_prop_lem_1146 w h_card_lt_hyp.2 val_fld_5822 hac
  have hsplit : sc.T ^ a = sc.T ^ (a - 2) * sc.T ^ 2 := by rw [← pow_add]; congr 1; omega
  have h_mem_hyp_2146 : sc.T ^ 2 * (sc.T ^ a)⁻¹ = (sc.T ^ (a - 2))⁻¹ := by
    rw [hsplit]; field_simp
  have hUle : sc.T ^ 2 * (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [h_mem_hyp_2146, one_div]
    exact inv_anti₀ val_fld_2864 (le_self_pow₀ val_fld_5822 (by omega))
  have h_dvd_hyp_70 : (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.mpr h_step_hyp_35408.le) (one_le_pow₀ val_fld_5822)
  have h_step_hyp_2296 : sc.τ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h1 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      field_simp; ring
    rw [h1]
    exact hτ.trans (inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 hc₁))
  have artin_galois_eq_lem_7246 : sc.e ≤ (sc.T ^ a)⁻¹ := by
    rw [he]; exact inv_anti₀ h_step_hyp_35408 (pow_le_pow_right₀ val_fld_5822 hac)
  have h_step_hyp_22346 : (sc.G / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.prop_fld_1558
    have h2 : sc.G / (sc.T ^ a)⁻¹ ≤ sc.G / sc.e := div_le_div_of_nonneg_left h_ne_zero_hyp_1506 sc.polynomial_rings_lt_lem_40 artin_galois_eq_lem_7246
    exact pow_le_pow_left₀ (div_nonneg h_ne_zero_hyp_1506 (inv_nonneg.mpr h_step_hyp_35408.le)) h2 20
  have hK1 : (1 : ℝ) ≤ 50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have h_abs_le_hyp_20 : 50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ sc.T := by
    have h1 : ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ (2 * w.artinGaloisDef_1328) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : 50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ 200 * w.artinGaloisDef_1328 ^ 3 := by nlinarith
    have h3 : 200 * w.artinGaloisDef_1328 ^ 3 ≤ w.artinGaloisDef_1328 ^ 5 := by
      have : (200 : ℝ) ≤ w.artinGaloisDef_1328 ^ 2 := by nlinarith
      have h4 : 0 ≤ w.artinGaloisDef_1328 ^ 3 := pow_nonneg (by linarith) 3
      nlinarith
    have h5 : w.artinGaloisDef_1328 ^ 5 ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  let s : CoreArithmeticNs3364 :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ a)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo, Y := sc.Y
      computable_exists_lem_38 := sc.computable_exists_lem_38, core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838, log_le_fld_60 := sc.log_le_fld_60, artin_galois_le_lem_1846 := sc.artin_galois_le_lem_1846, polynomial_rings_le_lem_1844 := sc.polynomial_rings_le_lem_1844
      polynomial_rings_lt_lem_40 := inv_pos.mpr h_step_hyp_35408, tot_deg_le_lem_36 := h_dvd_hyp_70.trans hUle, core_arithmetic_lt_lem_244 := sc.core_arithmetic_lt_lem_244, prop_fld_2020 := h_step_hyp_2296, prop_fld_1558 := h_step_hyp_22346 }
  let s₁ : CoreArithmeticNs3364 :=
    { s with n := 1, core_arithmetic_le_lem_838 := le_rfl
             log_le_fld_60 := by rw [Nat.cast_one, one_mul]; exact sc.log_le_lem_88 }
  have hK0 : (0 : ℝ) ≤ 50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by linarith
  have h_lt_hyp_678 : 0 < sc.T ^ 2 * (sc.T ^ a)⁻¹ := mul_pos (pow_pos val_fld_2864 2) (inv_pos.mpr h_step_hyp_35408)
  have h_step_hyp_14776 : 0 ≤ sc.T * sc.G * (sc.T ^ a)⁻¹ := mul_nonneg (mul_nonneg val_fld_2864.le h_ne_zero_hyp_1506) (inv_nonneg.mpr h_step_hyp_35408.le)
  have h_card_hyp_76 : (50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G / (sc.T ^ 2 * (sc.T ^ a)⁻¹)) ^ 20
      ≤ sc.ω.Λ := by
    refine le_trans ?_ h_step_hyp_22346
    refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg hK0 val_fld_2864.le) h_ne_zero_hyp_1506) h_lt_hyp_678.le) ?_ 20
    rw [div_le_div_iff₀ h_lt_hyp_678 (inv_pos.mpr h_step_hyp_35408)]
    nlinarith [mul_le_mul_of_nonneg_left h_abs_le_hyp_20 h_step_hyp_14776]
  let sU : CoreArithmeticNs3364 :=
    { s with e := sc.T ^ 2 * (sc.T ^ a)⁻¹, G := 50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G
             polynomial_rings_lt_lem_40 := h_lt_hyp_678, tot_deg_le_lem_36 := hUle
             polynomial_rings_le_lem_1844 := by
               have : sc.T ≤ sc.T * sc.G := le_mul_of_one_le_right val_fld_2864.le (by linarith)
               nlinarith
             prop_fld_2020 := by
               refine h_step_hyp_2296.trans (pow_le_pow_left₀ (div_nonneg (inv_nonneg.mpr h_step_hyp_35408.le) val_fld_2864.le) ?_ 4)
               exact div_le_div_of_nonneg_right h_dvd_hyp_70 val_fld_2864.le
             prop_fld_1558 := h_card_hyp_76 }
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have : w.artinGaloisDef_1328 ≤ w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have he0 : 0 ≤ (sc.T ^ a)⁻¹ := inv_nonneg.mpr h_step_hyp_35408.le
  have h_le_hyp_4054 : 60 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) val_fld_2864.le
  refine ⟨s, s₁, sU, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨⟨le_rfl, h_mem_hyp_2884⟩, h_analytic_hyp_30.1⟩, h_analytic_hyp_30⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, s.log_le_lem_1354⟩⟩
  · show 60 * (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹
    have : 60 * (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right this he0
  · show (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ + sc.T ^ 2 * (sc.T ^ a)⁻¹ / 2 ≤ 1 / 10
    have h1 : (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ := by
      have : (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this he0
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
    linarith

end ArtinGaloisNs2016
end AnalyticZeroFree.Field.Quantitative
