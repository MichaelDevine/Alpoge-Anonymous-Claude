module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs150SplitZmodNePred2
public import Proofs.CombinatoricsGraph.ConvexMeasureNs72ConvexMeasureNe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CombinatoricsGraphNs150

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {κ m N : ℕ} {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]

omit [∀ i, NeZero (Q i)] in
private theorem combinatorics_graph_le_lem_94 {ρ : ℝ} (hρ : 1 ≤ ρ) (hF : ConvexMeasureNs1216 ρ Q) (j : Fin (m + 1)) :
    (Q (Fin.last m) : ℝ) ≤ Q j := by
  by_cases hj : j = Fin.last m
  · rw [hj]
  · have hlt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hj
    have h := hF j
    have hmem : Fin.last m ∈ Finset.univ.filter (fun l : Fin (m + 1) => j < l) := by simp [hlt]
    have h_prod_hyp_2 := Finset.single_le_sum (f := fun l : Fin (m + 1) =>
      ((l : ℕ).choose j : ℝ) * 3 ^ ((l : ℕ) - j) * Q l * ρ)
      (fun l _ => by positivity) hmem
    have h1 : (1 : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) := by
      exact_mod_cast Nat.choose_pos (by exact_mod_cast hlt.le)
    have h2 : (1 : ℝ) ≤ 3 ^ ((Fin.last m : ℕ) - j) := one_le_pow₀ (by norm_num)
    have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q (Fin.last m) := by positivity
    have : (Q (Fin.last m) : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) *
        Q (Fin.last m) * ρ := by
      have h12 : (1 : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) := by nlinarith
      have h3 := le_mul_of_one_le_left h_ne_zero_hyp_604 h12
      have h4 : ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) * Q (Fin.last m) ≤
          ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) * Q (Fin.last m) * ρ :=
        le_mul_of_one_le_right (by positivity) hρ
      linarith
    linarith

private theorem sum_lt_lem_106 (a : ℤ) (Z : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    sumDef_528 a Z i = Z i + ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℤ) * a ^ ((l : ℕ) - i) * Z l := by
  classical
  simp only [sumDef_528, matrixDef_820, Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
  congr 1
  refine (Finset.sum_subset (fun l hl => ?_) (fun l hl hl' => ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_erase.2 ⟨ne_of_gt hl, Finset.mem_univ _⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl'
    have coeff_ne_zero_of_val_lem := (Finset.mem_erase.1 hl).1
    have hlt : (l : ℕ) < i := lt_of_le_of_ne (by exact_mod_cast hl') (fun h => coeff_ne_zero_of_val_lem (Fin.ext h))
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

omit [∀ i, NeZero (Q i)] in
private theorem abs_le_lem_1616 {ρ IsMatrixLinearNePred4 : ℝ} (hρ : 1 ≤ ρ) (hF : ConvexMeasureNs1216 ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (Z : Fin (m + 1) → ℤ) (IsConvexMeasureExistsPred82 : ∀ l, |(Z l : ℝ)| ≤ IsMatrixLinearNePred4) (hb : |(b : ℝ)| * IsMatrixLinearNePred4 * ρ ≤ Q (Fin.last m))
    (i : Fin (m + 1)) : |((b * sumDef_528 a Z i : ℤ) : ℝ)| ≤ 2 * Q i / ρ := by
  have h_lt_hyp_894 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have h_step_hyp_14068 : 0 ≤ IsMatrixLinearNePred4 := le_trans (abs_nonneg _) (IsConvexMeasureExistsPred82 0)
  have h_step_hyp_29220 : ∀ l, |(b : ℝ)| * IsMatrixLinearNePred4 ≤ Q l / ρ := fun l => by
    rw [le_div_iff₀ h_lt_hyp_894]; exact hb.trans (combinatorics_graph_le_lem_94 hρ hF l)
  have h_abs_le_hyp_72 : 0 ≤ |(b : ℝ)| * IsMatrixLinearNePred4 := mul_nonneg (abs_nonneg _) h_step_hyp_14068
  set s := Finset.univ.filter (fun l : Fin (m + 1) => i < l) with hs
  have hsum := hF i
  rw [sum_lt_lem_106]
  push_cast
  rw [abs_mul]
  have ha' : |(a : ℝ)| ≤ 2 := by exact_mod_cast ha
  have h_abs_hyp_36 : ∀ l ∈ s, |(b : ℝ)| * |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| ≤
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := by
    intro l _
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |(a : ℝ)| ^ ((l : ℕ) - i) ≤ 3 ^ ((l : ℕ) - i) :=
      pow_le_pow_left₀ (abs_nonneg _) (ha'.trans (by norm_num)) _
    have h2 : |(b : ℝ)| * |(Z l : ℝ)| ≤ Q l / ρ :=
      (mul_le_mul_of_nonneg_left (IsConvexMeasureExistsPred82 l) (abs_nonneg _)).trans (h_step_hyp_29220 l)
    have hc0 : (0 : ℝ) ≤ ((l : ℕ).choose i : ℝ) := by positivity
    calc |(b : ℝ)| * (((l : ℕ).choose i : ℝ) * |(a : ℝ)| ^ ((l : ℕ) - i) * |(Z l : ℝ)|)
        = ((l : ℕ).choose i : ℝ) * |(a : ℝ)| ^ ((l : ℕ) - i) * (|(b : ℝ)| * |(Z l : ℝ)|) := by ring
      _ ≤ ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (Q l / ρ) := by
        gcongr
      _ = ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := by ring
  have hS : |(b : ℝ)| * |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| ≤
      Q i / ρ := by
    calc |(b : ℝ)| * |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|
        ≤ |(b : ℝ)| * ∑ l ∈ s, |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ l ∈ s, |(b : ℝ)| * |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| := by
          rw [Finset.mul_sum]
      _ ≤ ∑ l ∈ s, ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := Finset.sum_le_sum h_abs_hyp_36
      _ = (∑ l ∈ s, ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * ρ) / ρ ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          field_simp
      _ ≤ Q i / ρ ^ 2 := by gcongr
      _ ≤ Q i / ρ := by
          gcongr
          · exact le_self_pow₀ hρ (by norm_num)
  have hI : |(b : ℝ)| * |(Z i : ℝ)| ≤ Q i / ρ := (mul_le_mul_of_nonneg_left (IsConvexMeasureExistsPred82 i) (abs_nonneg _)).trans (h_step_hyp_29220 i)
  calc |(b : ℝ)| * |(Z i : ℝ) + ∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|
      ≤ |(b : ℝ)| * (|(Z i : ℝ)| + |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ Q i / ρ + Q i / ρ := by rw [mul_add]; exact add_le_add hI hS
    _ = 2 * Q i / ρ := by ring

theorem combinatorics_graph_prop_of_abs_lem_14 [NeZero N] {ρ IsMatrixLinearNePred4 : ℝ} (hρ : 1 ≤ ρ) (hF : ConvexMeasureNs1216 ρ Q) (b : ℤ)
    (hT : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (hb : |(b : ℝ)| * IsMatrixLinearNePred4 * ρ ≤ Q (Fin.last m))
    (A : towerBound → MatrixLinearNs796 (κ := κ) Q) (X : towerBound → MatrixLinearNs2330 𝓔 N) (h_log_hyp_334 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X)) (α : MatrixLinearNs1586 κ m) :
    card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => bijZmodDef (A o) α +
             ((b * convexMeasureDef_790 𝓔 N (X o) (α.1, Fin.rev α.2) : ℤ) : ZMod (Q (Fin.rev α.2)))) o ≠
      b * convexMeasureDef_790 𝓔 N (X o) (α.1, Fin.rev α.2) + core_arithmetic_iff_lem_206 (fun o => bijZmodDef (A o) α) o) ≤ 1 / ρ := by
  obtain ⟨hA, -, h_step_hyp_21134⟩ := convex_measure_iff_lem_102.1 h_log_hyp_334
  have h_lt_hyp_894 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hY : MatrixLinearNs1134 (fun o => A o (α.1, Fin.rev α.2)) :=
    ((convex_measure_iff_lem_316 (E := fun β o => A o β)).1 hA).1 (α.1, Fin.rev α.2)
  have hI : Indep (fun o => A o (α.1, Fin.rev α.2)) (fun o => b * convexMeasureDef_790 𝓔 N (X o) (α.1, Fin.rev α.2)) :=
    h_step_hyp_21134.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hV : ∀ o, |((b * convexMeasureDef_790 𝓔 N (X o) (α.1, Fin.rev α.2) : ℤ) : ℝ)| ≤ |(b : ℝ)| * IsMatrixLinearNePred4 := by
    intro o; push_cast; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hT _ _) (abs_nonneg _)
  have hw := convex_measure_ne_lem_50 hY hI hV
  have h_lt_hyp_742 : (0 : ℝ) < Q (Fin.rev α.2) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQ := combinatorics_graph_le_lem_94 hρ hF (Fin.rev α.2)
  refine le_trans (le_of_eq ?_) (hw.trans ?_)
  · congr 1
    funext o
    simp only [core_arithmetic_iff_lem_206, mvpolyPolyDef_12, bijZmodDef, add_comm]
  · rw [div_le_div_iff₀ h_lt_hyp_742 h_lt_hyp_894, one_mul]
    linarith

theorem combinatorics_graph_prop_of_abs_lem_22 [NeZero N] {ρ IsMatrixLinearNePred4 : ℝ} (hρ : 1 ≤ ρ) (hF : ConvexMeasureNs1216 ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (hT : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (hb : |(b : ℝ)| * IsMatrixLinearNePred4 * ρ ≤ Q (Fin.last m))
    (A : towerBound → MatrixLinearNs796 (κ := κ) Q) (X : towerBound → MatrixLinearNs2330 𝓔 N) (h_log_hyp_334 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X)) (α : MatrixLinearNs1586 κ m) :
    card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => combinatorics_graph_eq_lem_26 a (A o) α +
             ((b * sumDef_528 a (fun l => convexMeasureDef_790 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o ≠
      b * sumDef_528 a (fun l => convexMeasureDef_790 𝓔 N (X o) (α.1, l)) α.2 + core_arithmetic_iff_lem_206 (fun o => combinatorics_graph_eq_lem_26 a (A o) α) o) ≤ 2 / ρ := by
  obtain ⟨hA, -, h_step_hyp_21134⟩ := convex_measure_iff_lem_102.1 h_log_hyp_334
  have h_lt_hyp_894 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hC : MatrixLinearNs1134 (fun o => combinatorics_graph_eq_lem_26 a (A o)) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.ofBijective _ (bij_prop_lem_62 (κ := κ) (Q := Q) a))) A hA
  have hY : MatrixLinearNs1134 (fun o => combinatorics_graph_eq_lem_26 a (A o) α) :=
    ((convex_measure_iff_lem_316 (E := fun β o => combinatorics_graph_eq_lem_26 a (A o) β)).1 hC).1 α
  have hI : Indep (fun o => combinatorics_graph_eq_lem_26 a (A o) α) (fun o => b * sumDef_528 a (fun l => convexMeasureDef_790 𝓔 N (X o) (α.1, l)) α.2) :=
    h_step_hyp_21134.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hV : ∀ o, |((b * sumDef_528 a (fun l => convexMeasureDef_790 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ℝ)| ≤ 2 * Q α.2 / ρ :=
    fun o => abs_le_lem_1616 hρ hF a b ha _ (fun l => hT _ _) hb α.2
  have hw := convex_measure_ne_lem_50 hY hI hV
  have h_lt_hyp_742 : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  refine le_trans (le_of_eq ?_) (hw.trans ?_)
  · congr 1
    funext o
    simp only [core_arithmetic_iff_lem_206, mvpolyPolyDef_12, add_comm]
  · rw [div_div, mul_comm ρ, ← div_div, mul_div_assoc, div_self h_lt_hyp_742.ne', mul_one]

theorem combinatorics_graph_prop_of_abs_lem_16 [NeZero N] {ρ IsMatrixLinearNePred4 : ℝ} (hρ : 1 ≤ ρ) (hF : ConvexMeasureNs1216 ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (hT : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (hb : |(b : ℝ)| * IsMatrixLinearNePred4 * ρ ≤ Q (Fin.last m))
    (A : towerBound → MatrixLinearNs796 (κ := κ) Q) (X : towerBound → MatrixLinearNs2330 𝓔 N) (h_log_hyp_334 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X)) (α : MatrixLinearNs1586 κ m) :
    card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => combinatorics_graph_eq_lem_26 a (convexMeasureDef_326 b (A o) (X o)) α) o ≠
      core_arithmetic_iff_lem_206 (fun o => combinatorics_graph_eq_lem_26 a (A o) α +
        ((b * sumDef_528 a (fun l => convexMeasureDef_790 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o) ≤ m / ρ := by
  classical
  obtain ⟨hA, -, h_step_hyp_21134⟩ := convex_measure_iff_lem_102.1 h_log_hyp_334
  have h_lt_hyp_894 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  set s := Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l) with hs
  let W : Fin (m + 1) → towerBound → Prop := fun l o =>
    (((A o (α.1, l) + ((b * convexMeasureDef_790 𝓔 N (X o) (α.1, l) : ℤ) : ZMod (Q l))).val : ℕ) : ℤ) ≠
      (((A o (α.1, l)).val : ℕ) : ℤ) + b * convexMeasureDef_790 𝓔 N (X o) (α.1, l)
  have h_step_hyp_3924 : ∀ o, (∀ l ∈ s, ¬ W l o) → combinatorics_graph_eq_lem_26 a (convexMeasureDef_326 b (A o) (X o)) α =
      combinatorics_graph_eq_lem_26 a (A o) α + ((b * sumDef_528 a (fun l => convexMeasureDef_790 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2)) := by
    intro o h
    have hsum : (∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) *
        (((A o (α.1, l) + ((b * convexMeasureDef_790 𝓔 N (X o) (α.1, l) : ℤ) : ZMod (Q l))).val : ℕ) : ℤ)) =
        (∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * (((A o (α.1, l)).val : ℕ) : ℤ)) +
        b * ∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * convexMeasureDef_790 𝓔 N (X o) (α.1, l) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := not_not.1 (h l hl)
      rw [hl']
      ring
    simp only [combinatorics_graph_eq_lem_26, convexMeasureDef_326]
    rw [hsum, sum_lt_lem_106]
    push_cast
    ring
  have hW : ∀ l ∈ s, card_abs_prod_le_lem (W l) ≤ 1 / ρ := by
    intro l _
    have hY : MatrixLinearNs1134 (fun o => A o (α.1, l)) := ((convex_measure_iff_lem_316 (E := fun β o => A o β)).1 hA).1 (α.1, l)
    have hI : Indep (fun o => A o (α.1, l)) (fun o => b * convexMeasureDef_790 𝓔 N (X o) (α.1, l)) :=
      h_step_hyp_21134.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
    have hV : ∀ o, |((b * convexMeasureDef_790 𝓔 N (X o) (α.1, l) : ℤ) : ℝ)| ≤ |(b : ℝ)| * IsMatrixLinearNePred4 := by
      intro o; push_cast; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hT _ _) (abs_nonneg _)
    have hw := ConvexMeasureNs72.convex_measure_ne_lem_50 hY hI hV
    have h_lt_hyp_742 : (0 : ℝ) < Q l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQ := combinatorics_graph_le_lem_94 hρ hF l
    refine hw.trans ?_
    rw [div_le_div_iff₀ h_lt_hyp_742 h_lt_hyp_894, one_mul]
    linarith
  have hcard : (s.card : ℝ) ≤ m := by
    have h1 : s ⊆ Finset.univ.erase α.2 := fun l hl => by
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact Finset.mem_erase.2 ⟨ne_of_gt hl, Finset.mem_univ _⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    exact_mod_cast (by omega : s.card ≤ m)
  calc card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => combinatorics_graph_eq_lem_26 a (convexMeasureDef_326 b (A o) (X o)) α) o ≠
        core_arithmetic_iff_lem_206 (fun o => combinatorics_graph_eq_lem_26 a (A o) α +
          ((b * sumDef_528 a (fun l => convexMeasureDef_790 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o)
      ≤ CoreArithmeticInjNs2.real (⋃ l ∈ s, {o | W l o}) := by
        unfold card_abs_prod_le_lem
        refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
        simp only [Set.mem_ofPred_eq] at ho
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        by_contra hno
        push Not at hno
        exact ho (by simp only [core_arithmetic_iff_lem_206]; rw [h_step_hyp_3924 o hno])
    _ ≤ ∑ l ∈ s, CoreArithmeticInjNs2.real {o | W l o} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ s, (1 / ρ) := Finset.sum_le_sum fun l hl => hW l hl
    _ = s.card / ρ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ m / ρ := by gcongr


omit [∀ i, NeZero (Q i)] in
private theorem combinatorics_graph_eq_lem_2314 (a : ℤ) {B B' : MatrixLinearNs796 (κ := κ) Q} (α : MatrixLinearNs1586 κ m)
    (hhi : ∀ l : Fin (m + 1), α.2 < l → B (α.1, l) = B' (α.1, l)) (h : combinatorics_graph_eq_lem_26 a B α = combinatorics_graph_eq_lem_26 a B' α) :
    B α = B' α := by
  unfold combinatorics_graph_eq_lem_26 at h
  have hs := Finset.sum_congr (s₁ := Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l)) rfl
    (f := fun l => ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B (α.1, l)).val : ℤ))
    (g := fun l => ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B' (α.1, l)).val : ℤ))
    (fun l hl => by simp only [hhi l (Finset.mem_filter.1 hl).2])
  rw [hs] at h
  exact add_right_cancel h

theorem combinatorics_graph_prop_of_inj_lem_6 (a b : ℤ) (S : Finset (MatrixLinearNs1586 κ m)) (x : MatrixLinearNs2330 𝓔 N) :
    Function.Injective fun A : MatrixLinearNs796 (κ := κ) Q => IsZmodZmodPropPred8 (combinatorics_graph_eq_lem_26 a) (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b) S A x := by
  intro A A' h
  have hc : ∀ α, IsZmodZmodPropPred8 (combinatorics_graph_eq_lem_26 a) (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b) S A x α =
      IsZmodZmodPropPred8 (combinatorics_graph_eq_lem_26 a) (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b) S A' x α := fun α => congrFun h α
  have key : ∀ d : ℕ, ∀ (φ : Fin κ) (l : Fin (m + 1)), m + 1 - d ≤ (l : ℕ) → A (φ, l) = A' (φ, l) := by
    intro d
    induction d with
    | zero => intro φ l hl; exfalso; have := l.2; omega
    | succ d ih =>
      intro φ l hl
      by_cases hl' : m + 1 - d ≤ (l : ℕ)
      · exact ih φ l hl'
      · have hhi : ∀ l' : Fin (m + 1), l < l' → A (φ, l') = A' (φ, l') := fun l' hll' =>
          ih φ l' (by have : (l : ℕ) < l' := hll'; omega)
        have hα := hc (φ, l)
        unfold IsZmodZmodPropPred8 at hα
        split_ifs at hα with hS
        · have h1 := combinatorics_graph_eq_lem_2314 (B := convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b A x)
            (B' := convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b A' x) a (φ, l)
            (fun l' hll' => by simp only [convexMeasureDef_326, hhi l' hll']) hα
          simp only [convexMeasureDef_326] at h1
          exact add_right_cancel h1
        · exact combinatorics_graph_eq_lem_2314 a (φ, l) hhi hα
  funext α
  exact key (m + 1) α.1 α.2 (by omega)

theorem combinatorics_graph_prop_of_inj_lem_20 (b : ℤ) (S : Finset (MatrixLinearNs1586 κ m)) (x : MatrixLinearNs2330 𝓔 N) :
    Function.Injective fun A : MatrixLinearNs796 (κ := κ) Q => IsZmodZmodPropPred8 bijZmodDef (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b) S A x := by
  intro A A' h
  funext β
  obtain ⟨φ, i⟩ := β
  obtain ⟨j, rfl⟩ : ∃ j, i = Fin.rev j := ⟨Fin.rev i, (Fin.rev_rev i).symm⟩
  have hα := congrFun h (φ, j)
  simp only [IsZmodZmodPropPred8, bijZmodDef, convexMeasureDef_326] at hα
  split_ifs at hα
  · exact add_right_cancel hα
  · exact hα

end ArtinDedekindLSeries.CombinatoricsGraphNs150
