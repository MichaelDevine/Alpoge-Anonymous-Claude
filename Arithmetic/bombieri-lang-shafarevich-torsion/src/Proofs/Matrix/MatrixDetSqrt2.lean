import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTrace7
import Proofs.Matrix.MatrixDetEuclideanLe

set_option autoImplicit false

namespace aux_sym_9078

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private def matrixDef_235 (p : κ → Prop) [DecidablePred p] (Q : Matrix κ κ ℝ) (χ : κ → ℝ) :
    Matrix κ κ ℝ :=
  Matrix.of fun i j => if p i ∧ p j then Q i j else if i = j then χ i else 0

private lemma of_matrix_lem_82 (p : κ → Prop) [DecidablePred p] (Q : Matrix κ κ ℝ)
    (χ m : κ → ℝ) (i : κ) :
    (matrixDef_235 p Q χ *ᵥ m) i =
      if p i then (Q *ᵥ fun j => if p j then m j else 0) i else χ i * m i := by
  simp only [matrixDef_235, mulVec, dotProduct, Matrix.of_apply]
  by_cases hi : p i
  · rw [ite_eq_left hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : p j
    · simp [hi, hj]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hij]
  · rw [ite_eq_right hi]
    simp [hi, ite_mul]

private lemma sum_of_matrix_lem_13 (p : κ → Prop) [DecidablePred p] (Q : Matrix κ κ ℝ) (χ m : κ → ℝ) :
    m ⬝ᵥ matrixDef_235 p Q χ *ᵥ m =
      (fun j => if p j then m j else 0) ⬝ᵥ Q *ᵥ (fun j => if p j then m j else 0) +
        ∑ i, if p i then 0 else χ i * m i ^ 2 := by
  rw [dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [of_matrix_lem_82]
  by_cases hi : p i
  · simp only [hi, ite_true]
    ring
  · simp only [hi, ite_false]
    ring

private lemma of_matrix_lem_349 {c : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (hW : aux_sym_7418 c Q χ)
    (p : κ → Prop) [DecidablePred p] : aux_sym_7418 (min c 1) (matrixDef_235 p Q χ) χ := by
  obtain ⟨hs, hχ, h_step_1308, hq⟩ := hW
  have h1 : min c 1 ≤ c := min_le_left _ _
  have h2 : min c 1 ≤ 1 := min_le_right _ _
  refine ⟨?_, hχ, fun i j => ?_, fun m => ?_⟩
  · refine Matrix.IsSymm.ext fun i j => ?_
    simp only [matrixDef_235, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rfl
    · have hji : j ≠ i := Ne.symm hij
      by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj, hij, hji, hs.apply]
  · simp only [matrixDef_235, Matrix.of_apply]
    split_ifs with h h'
    · exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (h_step_1308 i j)
    · rw [abs_of_pos (hχ i)]
      exact mul_le_of_le_one_left (hχ i).le h2
    · rw [abs_zero, mul_zero]
      exact (hχ i).le
  · rw [sum_of_matrix_lem_13]
    have hL := hq (fun j => if p j then m j else 0)
    beta_reduce at hL
    have hsplit : min c 1 * ∑ i, χ i * m i ^ 2 ≤
        c * ∑ i, χ i * (if p i then m i else 0) ^ 2 + ∑ i, if p i then 0 else χ i * m i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hx : 0 ≤ χ i * m i ^ 2 := mul_nonneg (hχ i).le (sq_nonneg _)
      by_cases hi : p i
      · simp only [hi, ite_true, add_zero]
        exact mul_le_mul_of_nonneg_right h1 hx
      · simp only [hi, ite_false]
        rw [zero_pow two_ne_zero, mul_zero, mul_zero, zero_add]
        exact mul_le_of_le_one_left hx h2
    linarith

theorem aux_lem_4918 : matrixCardDef_8 := by
  intro κ _ c hc R₀ hR hκ hcR
  classical
  obtain ⟨c', aux_sym_8407, hc', hS⟩ := aux_lem_13454 κ (min c 1) (lt_min hc one_pos) R₀ hR hκ (aux_sym_3620.aux_le_lem_6840 hcR hR.aux_le_lem_125)
  refine ⟨(((Fintype.card κ : ℝ) ^ 2 / (c * c')) ^ 2 + 1) / c, aux_sym_3620.aux_decl_526 (k := 1) hR (by have := aux_sym_3620.aux_sym_8093 1 hκ; have := aux_sym_3620.aux_le_lem_179 1 hcR; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373), ?_⟩
  clear aux_sym_8407 hcR hκ hR
  intro Q χ v T ν hW hT aux_sym_6589 aux_sym_6647 i
  obtain ⟨-, hχ, h_step_1308, hq⟩ := id hW
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have hsum : 0 ≤ ∑ j, χ j * v j ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hχ j).le (sq_nonneg _)
  have aux_sym_9403 : c * ∑ j, χ j * v j ^ 2 ≤ ν := (hq v).trans aux_sym_6589
  have hν : 0 ≤ ν := (mul_nonneg hc.le hsum).trans aux_sym_9403
  have hB : 0 ≤ ν * T / c := div_nonneg (mul_nonneg hν hT.le) hc.le
  have h_step_34892 : ∀ k, ¬ T * χ k < 1 → v k ^ 2 ≤ ν * T / c := by
    intro k hk
    push Not at hk
    have h1 : c * (χ k * v k ^ 2) ≤ ν :=
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (fun j _ => mul_nonneg (hχ j).le (sq_nonneg (v j))) (Finset.mem_univ k)) hc.le).trans aux_sym_9403
    rw [le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (sq_nonneg (v k)) hc.le),
      mul_le_mul_of_nonneg_left h1 hT.le]
  obtain ⟨u, hu⟩ : ∃ u : κ → ℝ, ∀ j, u j = if T * χ j < 1 then v j else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix κ κ ℝ, P = matrixDef_235 (fun j => T * χ j < 1) Q χ := ⟨_, rfl⟩
  have h_step_42658 : aux_sym_7418 (min c 1) P χ := hP ▸ of_matrix_lem_349 hW _
  obtain ⟨h_step_49761, hAs, -, h_step_41267, -⟩ := hS P χ h_step_42658
  have h_step_32599 : ∀ j, (P *ᵥ u) j = if T * χ j < 1 then -(Q *ᵥ (v - u)) j else 0 := by
    intro j
    have h_step_22072 : (fun k => if T * χ k < 1 then u k else 0) = u := by
      funext k
      rw [hu k]
      split_ifs <;> rfl
    rw [hP, of_matrix_lem_82]
    rw [h_step_22072]
    by_cases hj : T * χ j < 1
    · rw [ite_eq_left hj, ite_eq_left hj, mulVec_sub, Pi.sub_apply, aux_sym_6647 j hj]
      ring
    · rw [ite_eq_right hj, ite_eq_right hj, hu j, ite_eq_right hj, mul_zero]
  have aux_sym_6395 : IsUnit P.det := isUnit_iff_ne_zero.mpr h_step_49761.det_pos.ne'
  have hrec : u = P⁻¹ *ᵥ (P *ᵥ u) := by
    rw [mulVec_mulVec, nonsing_inv_mul P aux_sym_6395, one_mulVec]
  set S : ℝ := Real.sqrt (ν * T / c) with h_step_38171
  have hhk : ∀ k, |(v - u) k| ≤ S := by
    intro k
    rw [Pi.sub_apply, hu k]
    by_cases hk : T * χ k < 1
    · rw [ite_eq_left hk, sub_self, abs_zero]
      exact Real.sqrt_nonneg _
    · rw [ite_eq_right hk, sub_zero]
      exact Real.abs_le_sqrt (h_step_34892 k hk)
  have h_step_16059 : ∀ j k, |P⁻¹ i j| * |Q j k| ≤ 1 / (c * c') := by
    intro j k
    have hA : c' * |P⁻¹ i j| ≤ (χ j)⁻¹ := by
      rw [← hAs.apply i j]
      exact h_step_41267 j i
    have hQ : c * |Q j k| ≤ χ j := h_step_1308 j k
    have aux_sym_8200 : (c' * |P⁻¹ i j|) * (c * |Q j k|) ≤ (χ j)⁻¹ * χ j :=
      mul_le_mul hA hQ (mul_nonneg hc.le (abs_nonneg _)) (inv_nonneg.mpr (hχ j).le)
    rw [inv_mul_cancel₀ (hχ j).ne'] at aux_sym_8200
    rw [le_div_iff₀ (mul_pos hc hc')]
    linarith [aux_sym_8200]
  have h_step_12338 : ∀ j k, |P⁻¹ i j| * (|Q j k| * |(v - u) k|) ≤ 1 / (c * c') * S := by
    intro j k
    rw [← mul_assoc]
    exact mul_le_mul (h_step_16059 j k) (hhk k) (abs_nonneg _)
      (div_nonneg zero_le_one (mul_pos hc hc').le)
  have aux_sym_10077 : ∀ j, |(P *ᵥ u) j| ≤ ∑ k, |Q j k| * |(v - u) k| := by
    intro j
    rw [h_step_32599 j]
    split_ifs
    · rw [abs_neg, mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun k _ => abs_mul _ _
    · rw [abs_zero]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hui : |u i| ≤ n ^ 2 / (c * c') * S := by
    have h1 : |u i| ≤ ∑ j, |P⁻¹ i j| * |(P *ᵥ u) j| := by
      conv_lhs => rw [hrec, mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun j _ => abs_mul _ _
    have h2 : ∑ j, |P⁻¹ i j| * |(P *ᵥ u) j| ≤ ∑ j : κ, ∑ k : κ, 1 / (c * c') * S := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_left (aux_sym_10077 j) (abs_nonneg _)).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => h_step_12338 j k
    have h3 : ∑ j : κ, ∑ k : κ, 1 / (c * c') * S = n ^ 2 / (c * c') * S := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
      ring
    linarith
  have hK : 0 ≤ (n ^ 2 / (c * c')) ^ 2 * (ν * T / c) :=
    mul_nonneg (sq_nonneg _) hB
  have hgoal : (((n ^ 2 / (c * c')) ^ 2 + 1) / c) * ν * T =
      (n ^ 2 / (c * c')) ^ 2 * (ν * T / c) + ν * T / c := by
    ring
  rw [hgoal]
  by_cases hi : T * χ i < 1
  · have hvu : v i = u i := by rw [hu i, ite_eq_left hi]
    have hsq : u i ^ 2 ≤ (n ^ 2 / (c * c') * S) ^ 2 := by
      rw [← sq_abs (u i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hui 2
    rw [mul_pow, h_step_38171, Real.sq_sqrt hB] at hsq
    rw [hvu]
    linarith
  · linarith [h_step_34892 i hi]

end aux_sym_9078

