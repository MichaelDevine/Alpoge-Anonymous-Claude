import Proofs.CoreArithmetic.ExplicitBoundsLogStruct44
import Proofs.ConvexMeasure.ExplicitBoundsConvexMeasure228
import Proofs.CoreArithmetic.CoreArithmeticNs3990LogLePrime

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

def IsPrimeExistsPred72 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CoreArithmeticNs2022 d n)
  (j : Fin n) (z : ℝ), W.logDef_78 ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y ⌊W.logDef_78 ^ (W.val_fld_1092 + 5)⌋₊) ∧
    PrimeStruct70 d W.schemesCurvesDef_788 W.val_fld_1092 W.val_fld_732 W.scale
      (ackermannBound W.scale W.logDef_68) W.IsAbsExistsPred204 j z (MatrixLinearNs370.expDef z 0) y schemes_curves_prop_lem_1272 err

def IsPrimeCardExistsPred14 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CoreArithmeticNs2022 d n)
  (j : Fin n) (z : ℝ), W.logDef_78 ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y W.zmodDef_356 ∧
    d.D y ≤ (1 + W.coreArithmeticDef_1112) * ((j : ℕ) + 1) * ackermannBound W.scale W.logDef_68 * z + W.coreArithmeticDef_672 ∧
    (B.card : ℝ) ≤ 2 * W.logDef_78⁻¹ ^ 3 * IsDisjointAbsPrimeEventuallyPred W.scale + 2 * W.scale ^ 4 ∧
    ∀ P ∈ primeDef_146 W.scale, P ∉ B →
      ∃ E, ConvexMeasureNs634 ((P : ℕ) ^ n) (fun _ : Unit => MatrixLinearNs370.expDef z 0) E (W.scale⁻¹ ^ 4) ∧
        dist (A.primeDef_126 P y) (W.IsAbsExistsPred204 P E (Pi.single ((), j) 1)) ≤ W.coreArithmeticDef_864

def IsLogLePred36 : Prop := IsPrimeExistsPred72 → IsPrimeCardExistsPred14

namespace CoreArithmeticNs2022
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CoreArithmeticNs2022 d n)

private theorem log_le_lem_1222 : 11 * (n : ℝ) + 20 ≤ Real.log W.scale := W.abs_le_lem_2164.prop_fld_2310.2.1

private theorem log_le_lem_434 : 20 ≤ Real.log W.scale := by
  linarith [W.log_le_lem_1222, (n.cast_nonneg : (0 : ℝ) ≤ n)]

end CoreArithmeticNs2022

theorem combinatorics_graph_eq_lem_994 : IsPrimeExistsPred72 := by
  intro A d n W j z hz hz'
  have ht := W.log_le_lem_434
  have hC : (W.val_fld_732 : ℝ) * Real.log W.scale ≤ z :=
    (mul_le_mul_of_nonneg_right W.abs_le_lem_2164.prop_fld_2310.1 (by linarith)).trans (by rw [← sq]; exact hz)
  exact W.val_fld_4452.convex_measure_exists_lem_72 W.finrank_lt_lem_104 j hC hz'
    (MatrixLinearNs370.exp_abs_le_lem_14 (by linarith [W.abs_le_lem_2164.prop_fld_718])
      (le_trans (sq_nonneg _) hz) 0)

private theorem combinatorics_graph_le_lem_1272 {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (matrix_eq_zero_lem_168 : t ^ (10 * (b + 30)) ≤ J)
    (k : ℕ) (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have h_norm_lt_hyp_22 : (16 : ℝ) ≤ t ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 4]
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := by gcongr
    _ = t ^ (k + 4) := by ring
    _ ≤ J := (pow_le_pow_right₀ (by linarith) hk).trans matrix_eq_zero_lem_168

private theorem combinatorics_graph_le_of_card_lem_8 {J t : ℝ} {b : ℕ} {Λ : Finset ℝ}
    (hη : 0 < IsConvexMeasureLePred J ∧ IsConvexMeasureLePred J < 1 / 4) (hmem : ∀ l ∈ Λ, 0 < l ∧ MatrixLinearNs370.polynomial_rings_prop_lem_12 (IsConvexMeasureLePred J) l ≤ t ^ b)
    (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ ackermannBound J Λ ∧ ackermannBound J Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨h_lt_hyp_1032, h_le_hyp_6070⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ MatrixLinearNs370.lo (IsConvexMeasureLePred J) l ∧ MatrixLinearNs370.lo (IsConvexMeasureLePred J) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold MatrixLinearNs370.polynomial_rings_prop_lem_12 at h1
    unfold MatrixLinearNs370.lo
    exact ⟨mul_nonneg h0.le (by linarith), le_trans (by gcongr; linarith) h1⟩
  have h_deriv_hyp_20 : 0 ≤ MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred J) ∧ MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred J) ≤ 1 := by
    unfold MatrixLinearNs370.absDef_16
    have hpos : 0 < 1 - IsConvexMeasureLePred J / 4 := by linarith
    have hr : 0 < (1 + IsConvexMeasureLePred J / 2) / (1 - IsConvexMeasureLePred J / 4) := by positivity
    refine ⟨Real.log_nonneg ((one_le_div hpos).2 (by linarith)), ?_⟩
    have h2 : (1 + IsConvexMeasureLePred J / 2) / (1 - IsConvexMeasureLePred J / 4) ≤ 2 := (div_le_iff₀ hpos).2 (by linarith)
    linarith [Real.log_le_sub_one_of_pos hr]
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) h_deriv_hyp_20.1, ?_⟩
  calc ackermannBound J Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) h_deriv_hyp_20.2).trans
          (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := by gcongr
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

private theorem combinatorics_graph_le_lem_3006 {t J κ z c x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (matrix_eq_zero_lem_168 : 20 ≤ J)
    (h_step_hyp_21172 : 0 ≤ z) (hz : z ≤ 2 * J) (h_le_hyp_5262 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x)
    (hx : x + 1 ≤ t) (hc : c ≤ t ^ 2) (hC : t ^ C ≤ J) (hb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by positivity), show (3 : ℝ) = √(3 ^ 2) by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have e1 : (1 + 3 / √t) * (x + 1) * κ * z ≤ 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) := by
    gcongr
    linarith
  have e2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) := by
    gcongr
  have linear_recurrence_eq_lem_486 := combinatorics_graph_le_lem_1272 ht hb (2 * b + 3) (by omega)
  have linear_recurrence_eq_lem_500 := combinatorics_graph_le_lem_1272 ht hb (b + 2) (by omega)
  have linear_recurrence_eq_lem_320 := combinatorics_graph_le_lem_1272 ht hb (2 * b + 14) (by omega)
  have core_arithmetic_le_lem_4728 : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have core_arithmetic_le_lem_2850 : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  nlinarith

private theorem exp_le_of_log_lem_32 {J z : ℝ} {n p : ℕ} (matrix_eq_zero_lem_168 : 20 ≤ J)
    (ht : 11 * (n : ℝ) + 20 ≤ Real.log J) (hz : Real.log J ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * ((p ^ n : ℕ) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have h_lt_hyp_1466 : 0 < J := by linarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp' : ((p ^ n : ℕ) : ℝ) ≤ J ^ (11 * n) := by
    rw [Nat.cast_pow, pow_mul]
    gcongr
    calc (p : ℝ) ≤ 2 * J ^ 10 := hp
      _ ≤ J * J ^ 10 := by gcongr; linarith
      _ = J ^ 11 := by ring
  have matrix_linear_eq_lem_5150 : J ^ (11 * n + 5) ≤ Real.exp z := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h_lt_hyp_1466, Real.exp_le_exp]
    push_cast
    nlinarith
  rw [div_le_iff₀ (Real.exp_pos z), ← div_le_iff₀' (by positivity), div_eq_mul_inv, inv_pow,
    inv_inv]
  calc 2 * ((p ^ n : ℕ) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by gcongr; linarith
    _ = J ^ (11 * n + 5) := by ring
    _ ≤ Real.exp z := matrix_linear_eq_lem_5150

private theorem combinatorics_graph_le_lem_2436 {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b)
    (matrix_eq_zero_lem_168 : t ^ (10 * (b + 30)) ≤ J) (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤
      2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have h_le_hyp_14844 : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    rw [← Nat.sub_add_cancel (show 5 ≤ b by omega), pow_add, Nat.add_sub_cancel]
    field_simp
  have k := combinatorics_graph_le_lem_1272 ht matrix_eq_zero_lem_168 (b + 5) (by omega)
  have hJ1 : 1 ≤ J := by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := t) (n := b + 5) (by linarith)]
  have hs : 8 * t ^ (b + 5) * e ≤ 1 :=
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := by gcongr; nlinarith
      _ = 1 := by field_simp
  have := Real.sqrt_le_one.mpr hs
  rw [h_le_hyp_14844]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem card_le_of_log_prime_lem_4 (S : Finset Nat.Primes) {f : Nat.Primes → ℝ}
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (h : ∑ P ∈ S, f P * Real.log (P : ℕ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * ε ≤ 2 * T := by
  have diff_on_diff_exists_lem_8 : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P => Real.log_natCast_nonneg _
  calc ((S.filter fun P => ε < f P).card : ℝ) * ε
      = 2 * ((S.filter fun P => ε < f P).card • (ε * (1 / 2))) := by rw [nsmul_eq_mul]; ring
    _ ≤ 2 * ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log (P : ℕ) := by
        gcongr
        exact Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (CoreArithmeticNs3990.log_le_of_prime_lem_18 P.2) (by norm_num) (hf P)
    _ ≤ 2 * T := by
        gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hf P) (diff_on_diff_exists_lem_8 P)).trans h

private theorem core_arithmetic_le_of_prime_lem_44 {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ primeDef_146 J) : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem combinatorics_graph_eq_lem_3566 : IsLogLePred36 := by
  intro hL A d n W j z hz hz'
  obtain ⟨y, schemes_curves_prop_lem_1272, err, ⟨fin, convexMeasureDef_462⟩, sl⟩ := hL W j z hz hz'
  have hl := W.abs_le_lem_2164
  have ht := W.log_le_lem_434
  simp only [CoreArithmeticNs2022.coreArithmeticDef_1112, CoreArithmeticNs2022.coreArithmeticDef_672, CoreArithmeticNs2022.coreArithmeticDef_864,
    CoreArithmeticNs2022.logDef_78] at hz ⊢
  have h_lt_hyp_1466 : 0 < W.scale := by linarith [hl.prop_fld_718]
  have h_step_hyp_21172 : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ ackermannBound W.scale W.logDef_68 ∧ _ :=
    combinatorics_graph_le_of_card_lem_8 (log_le_lem_1144 W.val_fld_4452.abs_le_lem_2164) W.val_fld_4452.mem W.val_fld_4452.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ Real.log W.scale := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    linarith [W.log_le_lem_1222]
  have hH := combinatorics_graph_le_lem_3006 ht hl.prop_fld_718 h_step_hyp_21172 hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj
    hl.prop_fld_2310.2.2 hl.prop_fld_2342 hl.prop_fld_2026
  have hsum := card_le_of_log_prime_lem_4 (primeDef_146 W.scale) sl.convex_measure_le_lem_1566
    (T := W.scale ^ 2) (ε := W.scale⁻¹ ^ 2)
    (by linarith [sl.height (primeDef_146 W.scale), d.convex_measure_eq_zero_lem_348 fin])
  have h_eq_hyp_6426 : (((primeDef_146 W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) ≤
      2 * W.scale ^ 4 :=
    calc _ = (((primeDef_146 W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) *
          W.scale⁻¹ ^ 2 * W.scale ^ 2 := by field_simp
      _ ≤ 2 * W.scale ^ 2 * W.scale ^ 2 := by gcongr
      _ = 2 * W.scale ^ 4 := by ring
  have h_step_hyp_23802 : (((primeDef_146 W.scale).filter fun P : Nat.Primes => P.1 ∈ schemes_curves_prop_lem_1272).card : ℝ) ≤
      schemes_curves_prop_lem_1272.card := by
    exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
      (fun P hP => (Finset.mem_filter.1 hP).2) Subtype.val_injective.injOn
  refine ⟨y, (primeDef_146 W.scale).filter fun P => P.1 ∈ schemes_curves_prop_lem_1272 ∨ W.scale⁻¹ ^ 2 < err P, fin, convexMeasureDef_462,
    ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    convert h0 using 3
    ring
  · rw [Finset.filter_or]
    exact (Nat.cast_le.2 (Finset.card_union_le _ _)).trans
      (by push_cast; exact add_le_add (h_step_hyp_23802.trans sl.val_fld_382) h_eq_hyp_6426)
  · intro P hP h_le_hyp_15198
    simp only [Finset.mem_filter, hP, true_and, not_or, not_lt] at h_le_hyp_15198
    obtain ⟨h1, h2⟩ := core_arithmetic_le_of_prime_lem_44 hP
    obtain ⟨E, hE, h_eq_hyp_6414⟩ := exp_zmod_exists_lem z ((P : ℕ) ^ n)
    have hat := (h_eq_hyp_6414 h_step_hyp_21172).trans (exp_le_of_log_lem_32 hl.prop_fld_718 W.log_le_lem_1222 hz h2)
    exact ⟨E, ⟨hE, hat⟩, (sl.red P h1 h2 h_le_hyp_15198.1 E hE hat).trans
      (combinatorics_graph_le_lem_2436 ht hl.prop_fld_910 hl.prop_fld_2026 (sl.convex_measure_le_lem_1566 P) h_le_hyp_15198.2)⟩

end ExplicitBounds
