module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2748
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbsEq808Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1600CoreArithmeticSumPart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552


theorem core_arithmetic_le_lem_3010 {P : Type} (G : ConvexMeasureNs1390 P) (z c p : P) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hp : G.d z p ≤ t) :
    G.d (G.polynomial_rings_eq_lem_2166 z c t) p ^ 2 ≤
      t ^ 2 * (G.d z c - 1) ^ 2 + 2 * t * G.d z c * (t - (G.d z c - G.d p c)) := by
  obtain ⟨h1, h2⟩ := G.prop_fld_1826 z c t ⟨ht.1.le, ht.2⟩
  have h := G.combinatoricsGraphDef_36 ⟨ht.1.le, ht.2⟩ h1 h2 p
  rw [G.log_card_ne_zero_lem c p] at h
  have h3 := G.tensor_liouville_le_lem_212 z p c
  have h4 := G.tensor_liouville_le_lem_212 p z c
  rw [G.log_card_ne_zero_lem p z] at h4
  have h5 := G.tensor_liouville_eq_zero_lem_14 z p
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hp)) (add_nonneg ht.1.le h5),
    mul_nonneg (mul_nonneg ht.1.le (by linarith : 0 ≤ t - (G.d z c - G.d p c)))
      (by linarith : 0 ≤ t + (G.d z c - G.d p c))]

private theorem core_arithmetic_le_of_abs_lem_28 {P : Type} (G : ConvexMeasureNs1390 P) (z c p : P) {t η ρ : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hp : G.d z p ≤ t) (hη : 0 < η) (hρ : |G.d z c - 1| ≤ ρ)
    (h_le_hyp_5268 : ρ ≤ 2) :
    G.d (G.polynomial_rings_eq_lem_2166 z c t) p ≤ t * (ρ + η / 2) + 3 / η * (t - (G.d z c - G.d p c)) := by
  have hs := core_arithmetic_le_lem_3010 G z c p ht hp
  have matrix_linear_exists_lem_1318 : 0 < t := ht.1
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.tensor_liouville_le_lem_212 z p c]
  have h_lt_hyp_894 : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have hD : G.d z c ≤ 3 := by linarith [(abs_le.1 hρ).2]
  have hsq : (G.d z c - 1) ^ 2 ≤ ρ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
  set δ := t - (G.d z c - G.d p c)
  set u := 3 / η * δ with hu
  have hu0 : 0 ≤ u := by positivity
  have h_step_hyp_5934 : u * η = 3 * δ := by rw [hu]; field_simp
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg t),
    mul_nonneg (mul_nonneg ht.1.le hδ) (sub_nonneg.2 hD),
    mul_nonneg (mul_nonneg ht.1.le h_lt_hyp_894) (by positivity : 0 ≤ t * η / 2 + u),
    sq_nonneg (t * η / 2 - u)]

private theorem sum_le_lem_482 {P : Type} (G : ConvexMeasureNs1390 P) {m h : ℕ} {ι : CoreArithmeticNs2422 m → P} {Φ : EuclideanPlaneR2 → P}
    {κ η : ℝ} (hm : 2 ≤ m) (hh : 0 < h) (hκ : κ ≤ 1) (hη : 0 < η) (hΦ : CoreArithmeticNs1600.CoreArithmeticNs1004 G.toLogPlacedTensorCost Φ)
    (hι : CoreArithmeticNs1600.MatrixLinearExpansionNs G.toLogPlacedTensorCost ι Φ κ) :
    ∑ s : ConvexMeasureIncNs (2 * m * h), ∑ l, G.d (G.polynomial_rings_eq_lem_2166 (Φ (coreArithmeticDef_2716 s)) (ι (target (abelianHeightsDef_4 s) l))
        (1 / (2 * m * h : ℕ))) (Φ (coreArithmeticDef_466 (coreArithmeticDef_1676 s l))) ≤
      (4 * (κ + 2 / m + η / 2) + 3 / η * (8 * m * (1 / m ^ 2 + 2 * κ))) * (2 * m * h : ℕ) := by
  have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos (by omega) hh)
  have hm' : (2 : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)
  have ht : (1 / (2 * m * h : ℕ) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.2 (by linarith), div_le_one_of_le₀ hg (by positivity)⟩
  refine (sum_le_sum fun s _ => sum_le_sum fun l _ => core_arithmetic_le_of_abs_lem_28 G _ _ _ ht
    (hΦ.core_arithmetic_le_lem_6564 s l) hη (hι.abs_le_lem_1694 s l) (by linarith)).trans ?_
  have hS := mul_le_mul_of_nonneg_left (hΦ.sum_le_lem_292 (h := h) hι hm) (by positivity : 0 ≤ 3 / η)
  simp only [CoreArithmeticNs1600.matrixLinearDef_886] at hS
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_pow] at hS ⊢
  generalize ((2 * m * h : ℕ) : ℝ) = g at *
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  have key : 1 / g * (4 * (g ^ 2 * κ) + 4 * (g ^ 2 * (2 / m)) + 4 * (g ^ 2 * (η / 2))) =
      4 * (κ + 2 / m + η / 2) * g := by field_simp
  linarith

theorem sum_prop_of_abs_lem_4 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ κ > 0, ∀ h : ℕ, 0 < h →
    ∀ {P : Type} (G : ConvexMeasureNs1390 P) (ι : CoreArithmeticNs2422 m → P) (Φ : EuclideanPlaneR2 → P),
      (∀ a a' : EuclideanPlaneR2, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) →
        G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) →
      (∀ a : EuclideanPlaneR2, (∀ i, |a i| ≤ 2) → ∀ p, |G.d (Φ a) (ι p) - dist a (coreArithmeticDef_968 p)| ≤ κ) →
      ∑ s : ConvexMeasureIncNs (2 * m * h), ∑ l, G.d (G.polynomial_rings_eq_lem_2166 (Φ (coreArithmeticDef_2716 s)) (ι (target (abelianHeightsDef_4 s) l))
          (1 / (2 * m * h : ℕ))) (Φ (coreArithmeticDef_466 (coreArithmeticDef_1676 s l))) ≤ ε * (2 * m * h : ℕ) ∧
        ∀ e : TensorLiouvilleTellNs (2 * m * h), G.d (Φ (coreArithmeticDef_466 (coreArithmeticDef_58 e))) (ι (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e))) ≤ ε := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (12 + 288 / ε)).eventually
    (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 2] with m hc hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 / (m : ℝ) ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hc' : (12 + 288 / ε) / m = 12 * (1 / m) + 288 / ε * (1 / m) := by ring
  have h0 : 0 ≤ 288 / ε * (1 / (m : ℝ)) := by positivity
  have h2 : (2 : ℝ) / m = 2 * (1 / m) := by ring
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι => ⟨?_, fun e => ?_⟩⟩
  · refine (sum_le_lem_482 G hm hh (hx.trans (by rw [div_le_one] <;> linarith))
      (by positivity : 0 < ε / 4) hΦ hι).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : 3 / (ε / 4) * (8 * m * (1 / m ^ 2 + 2 * (1 / m ^ 2))) = 288 / ε * (1 / m) := by
      field_simp; ring
    rw [this]; linarith
  · exact (CoreArithmeticNs1600.MatrixLinearExpansionNs.core_arithmetic_le_lem_260 (F := G.toLogPlacedTensorCost) hι e).trans (by linarith)

end CoreArithmeticNs552

end PlacedTensorLiouville
