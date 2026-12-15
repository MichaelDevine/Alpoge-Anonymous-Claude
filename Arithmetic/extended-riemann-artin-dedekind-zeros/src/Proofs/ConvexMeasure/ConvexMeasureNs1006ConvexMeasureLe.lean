module
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1006

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

variable {Φ : Type}

def IsConvexMeasureLePred34 (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (x : ArtinGaloisNs1314 Φ β r) : AbelianHeightsNs136 := fun j k =>
  (((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2) j k +
      mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2) j k) / (((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r)

theorem convex_measure_eq_zero_lem_704 {η : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    (∀ j k, CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k ≤ 1) ∧ (∀ k, Antitone fun j => CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k) ∧
      ∀ j k, r ≤ j → CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k = 0 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun k j j' h_step_hyp_38906 => ?_, fun j k hj => ?_⟩
  · unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · dsimp only
    unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
    split_ifs <;> first
      | exact Real.toNNReal_le_toNNReal (by gcongr)
      | exact le_refl _
      | exact zero_le
      | omega
  · have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr']
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have h_le_hyp_10940 : ¬ j < r := by omega
    unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
    split_ifs <;> simp_all

theorem convex_measure_prop_lem_1058 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : CombinatoricsGraphNs h η β r k₀) {k : ℤ}
    (hk : IsExpLePred8 h η β k) : IsSumLePred60 η k₀ k := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.val_fld_6058
  have hβ := hN.prop_fld_1198
  have h_ne_zero_hyp_1696 := hN.val_fld_5168
  unfold convexMeasureDef_756 at h1 h2
  unfold polynomial_rings_eq_lem_5404 at h2
  have he1 : 1 < Real.exp (k * η) := by
    have e : 7 / 5 * h * (1 - β) = h * (7 / 5 * (1 - β)) := by ring
    rw [e] at h1
    have := le_of_mul_le_mul_left h1 hh
    linarith
  have h_lt_hyp_660 : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hη.le
    have := Real.exp_le_one_iff.mpr this
    linarith
  have core_arithmetic_exists_lem_758 : (0 : ℤ) < k := by exact_mod_cast h_lt_hyp_660
  refine ⟨le_trans hN.prop_fld_1722 core_arithmetic_exists_lem_758.le, ?_⟩
  have matrix_linear_eq_lem_6442 : Real.exp ((k + 1) * η) < 2 := by
    have e : 7 / 5 * h * (1 + β) = h * (7 / 5 * (1 + β)) := by ring
    rw [e] at h2
    have := le_of_mul_le_mul_left h2 hh
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact matrix_linear_eq_lem_6442
  have h4 : (k : ℝ) < Real.log 2 / η := by
    rw [lt_div_iff₀ hη]
    nlinarith
  exact Int.lt_ceil.mpr h4

theorem convex_measure_prop_lem_1054 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : CombinatoricsGraphNs h η β r k₀) (x : ArtinGaloisNs1314 Φ β r) :
    (IsConvexMeasureLePred34 h η β r k₀ x).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := by
  obtain ⟨hle, hanti, witt_subspace_eq_zero_lem_174⟩ := convex_measure_eq_zero_lem_704 (η := η) (k₀ := k₀) hN.prop_fld_2116 (x.1.2 : ℕ)
  have hr := hN.prop_fld_2116
  have zmodDef_48 : ∀ j k, IsConvexMeasureLePred34 h η β r k₀ x j k =
      (((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2) j k +
        mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2) j k) / (((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) :=
    fun j k => rfl
  have h_step_hyp_36502 : ∀ k, Antitone fun j => IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2) j k := by
    intro k j j' h_step_hyp_38906
    dsimp only
    unfold IsConvexMeasureLtPred50
    split_ifs <;> first | exact hanti k h_step_hyp_38906 | exact le_refl _ | exact zero_le | omega
  have h_step_hyp_58038 : ∀ k, Antitone fun j => mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2) j k := by
    intro k j j' h_step_hyp_38906
    dsimp only
    unfold mvpoly_poly_eq_lem_1628
    split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (hanti k h_step_hyp_38906) zero_le
      | exact Nat.cast_le.mpr (by omega)
      | exact zero_le
      | exact le_refl _
      | omega
  have matrix_linear_le_of_abs_lem_16 : ∀ j k, IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2) j k ≤ 1 := by
    intro j k
    unfold IsConvexMeasureLtPred50
    split_ifs
    · exact hle j k
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  have hc_le : ∀ j k, mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2) j k ≤ 2 * r := by
    intro j k
    unfold mvpoly_poly_eq_lem_1628
    split_ifs
    · calc (r : ℝ≥0) * CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2 j k ≤ r * 1 := mul_le_mul_of_nonneg_left (hle j k) zero_le
        _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
    · have : ((2 * r - j : ℕ) : ℝ≥0) ≤ ((2 * r : ℕ) : ℝ≥0) := Nat.cast_le.mpr (by omega)
      exact this.trans_eq (by push_cast; ring)
    · exact zero_le
    · exact zero_le
  have polynomial_rings_eq_lem_496 : ∀ j k, r ≤ j → IsConvexMeasureLtPred50 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have h_le_hyp_10940 : ¬ j < r := by omega
    unfold IsConvexMeasureLtPred50
    split_ifs <;> simp_all
  have hc0 : ∀ j k, r ≤ j → mvpoly_poly_eq_lem_1628 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have h_le_hyp_10940 : ¬ j < r := by omega
    unfold mvpoly_poly_eq_lem_1628
    split_ifs <;> simp_all
  have hoff : ∀ k, ¬ (k₀ ≤ k ∧ k < logDef_50 η) → ¬ IsExpLePred8 h η β k ∧ ¬ IsSumLePred60 η k₀ k :=
    fun k hk => ⟨fun hI => hk (convex_measure_prop_lem_1058 hN hI), hk⟩
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · intro j j' h_step_hyp_38906
    dsimp only
    rw [zmodDef_48, zmodDef_48]
    gcongr
    · exact h_step_hyp_36502 k h_step_hyp_38906
    · exact h_step_hyp_58038 k h_step_hyp_38906
  · rw [zmodDef_48]
    refine div_le_one_of_le₀ (add_le_add ?_ (hc_le j k)) (zero_le)
    exact mul_le_of_le_one_right (zero_le) (matrix_linear_le_of_abs_lem_16 j k)
  · rw [zmodDef_48, polynomial_rings_eq_lem_496 j k hj, hc0 j k hj]
    simp
  · by_contra hk
    obtain ⟨hI, hW⟩ := hoff k hk
    apply coeff_ne_zero_of_val_lem
    rw [zmodDef_48]
    unfold IsConvexMeasureLtPred50 mvpoly_poly_eq_lem_1628
    simp [hI, hW]

theorem convex_measure_eq_lem_5156 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : CombinatoricsGraphNs h η β r k₀) (x : ArtinGaloisNs1314 Φ β r) :
    ((((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) • IsConvexMeasureLePred34 h η β r k₀ x) =
      (convexMeasureDef_276 β r : ℝ≥0) • convexMeasureDef_690 (β := β) h η k₀ x := by
  have hr := hN.prop_fld_2116
  have h_le_hyp_7764 : (0 : ℝ≥0) < 2 * r := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr
    positivity
  have hc : (((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (zero_le) h_le_hyp_7764).ne'
  have hρ : (convexMeasureDef_276 β r : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold convexMeasureDef_276; omega)
  funext j k
  simp only [Pi.smul_apply, smul_eq_mul, IsConvexMeasureLePred34, convexMeasureDef_690, ConvexMeasureNs398]
  rw [mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hρ]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1006
