import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTrace7
import Proofs.Matrix.MatrixDetSqrt2
import Proofs.Matrix.MatrixFinsetSumEq2

set_option autoImplicit false
namespace aux_sym_9078

open Matrix

private lemma eq_of_matrix_lem_347 {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q X : Matrix κ κ ℝ) (hQ : Q.IsSymm) (i j : κ) :
    (kroneckerMap (· * ·) Q Q⁻¹ *ᵥ fun p : κ × κ => X p.1 p.2) (i, j) = (Q⁻¹ * Xᵀ * Q) j i := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, mul_apply, transpose_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : Q k i = Q i k := by simpa using congrFun (congrFun hQ i) k
  rw [h]
  ring

private lemma trace_of_matrix_lem_2 {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q X : Matrix κ κ ℝ) (hQ : Q.IsSymm) :
    (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ (fun p : κ × κ => X p.1 p.2) =
      (Xᵀ * Q * X * Q⁻¹).trace := by
  have hinv : (Q⁻¹)ᵀ = Q⁻¹ := by rw [transpose_nonsing_inv, hQ.eq]
  have hlhs : (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ
      (fun p : κ × κ => X p.1 p.2) = (X * (Q⁻¹ * Xᵀ * Q)).trace := by
    simp only [dotProduct, Fintype.sum_prod_type, eq_of_matrix_lem_347 Q X hQ, trace, diag,
      mul_apply (M := X)]
  rw [hlhs, ← trace_transpose (Xᵀ * Q * X * Q⁻¹), trace_mul_comm]
  simp only [transpose_mul, transpose_transpose, hinv, hQ.eq, Matrix.mul_assoc]

theorem aux_lem_13601 : matrixTraceSubmoduleDef_2 := by
  intro κ _ _ c hc R₀ hR hκ hcR
  obtain ⟨c', aux_sym_8407, hc', hS1⟩ := aux_lem_13454 κ c hc R₀ hR hκ hcR
  set c₀ := min c c'
  have hc₀ : 0 < c₀ := lt_min hc hc'
  have aux_sym_3389 : c₀⁻¹ ≤ aux_sym_3620.E 1 R₀ := aux_sym_3620.aux_le_lem_6840 (aux_sym_3620.aux_le_lem_179 1 hcR) aux_sym_8407
  obtain ⟨C₂, aux_sym_6691, hS2⟩ := aux_lem_4918 (κ × κ) (c₀ ^ 2) (by positivity) _ (hR.E 2) (aux_sym_3620.up (aux_sym_3620.aux_sym_10582 hR hκ))
    (aux_sym_3620.aux_decl_526 (k := 1) hR (by repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_6691
  refine ⟨Real.sqrt C₂ / c₀, aux_sym_3620.aux_decl_526 (k := 4) hR (by have := aux_sym_3620.aux_le_lem_10282 (k := 4) aux_sym_3389; have := aux_sym_3620.aux_le_lem_10282 (k := 4) aux_sym_6691; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373), ?_⟩
  clear aux_sym_3389 aux_sym_8407 aux_sym_6691 hcR hκ hR
  intro Q χ ν 𝒜 hW hν aux_sym_6778 A hA h_step_26873 i j
  have hQ : Q.IsSymm := hW.1
  have hχ : ∀ k, 0 < χ k := hW.2.1
  have h_step_44149 : aux_sym_7418 c₀ Q χ := (aux_lem_22147 κ κ c Q χ hc hW).1 c₀ hc₀ (min_le_left _ _)
  have h_step_25269 : aux_sym_7418 c₀ Q⁻¹ fun k => (χ k)⁻¹ :=
    (aux_lem_22147 κ κ c' Q⁻¹ _ hc' (hS1 Q χ hW).2).1 c₀ hc₀ (min_le_right _ _)
  have hK : aux_sym_7418 (c₀ ^ 2) (kroneckerMap (· * ·) Q Q⁻¹) fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ :=
    ((aux_lem_22147 κ κ c₀ Q χ hc₀ h_step_44149).2 Q⁻¹ _ h_step_25269).1
  set T := ν / c₀ ^ 2 with h_step_53689
  have hT : 0 < T := by positivity
  have h_step_47190 : ∀ B ∈ 𝒜, ∀ k l : κ, ν * χ l < c₀ ^ 2 * χ k → B k l = 0 := by
    intro B hB k l aux_sym_8910
    by_contra aux_sym_8036
    have hs : (1 : ℝ) ≤ (B k l : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ B k l ^ 2 := by
        have := sq_pos_of_ne_zero aux_sym_8036
        omega
      exact_mod_cast h1
    have aux_sym_8976 := hK.2.2.2 fun p : κ × κ => matrixDef_73 B p.1 p.2
    rw [trace_of_matrix_lem_2 Q (matrixDef_73 B) hQ] at aux_sym_8976
    have h_step_13455 := Finset.single_le_sum
      (f := fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ * matrixDef_73 B p.1 p.2 ^ 2)
      (fun p _ => mul_nonneg (mul_pos (hχ p.1) (inv_pos.2 (hχ p.2))).le (sq_nonneg _))
      (Finset.mem_univ (k, l))
    have h_step_2030 : c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) ≤ ν := by
      have := mul_le_mul_of_nonneg_left h_step_13455 (sq_nonneg c₀)
      have ht := aux_sym_6778 B hB
      simp only [matrixDef_73, map_apply] at this aux_sym_8976 ht
      linarith
    have hl := hχ l
    have h_step_15589 : c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 ≤ ν * χ l := by
      have h := mul_le_mul_of_nonneg_right h_step_2030 hl.le
      rwa [show c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) * χ l =
        c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 by field_simp] at h
    have : c₀ ^ 2 * χ k ≤ c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by positivity [hχ k]) hs
    linarith
  have aux_sym_6647 : ∀ p : κ × κ, T * (χ p.1 * (χ p.2)⁻¹) < 1 →
      (kroneckerMap (· * ·) Q Q⁻¹ *ᵥ fun p : κ × κ => matrixDef_73 A p.1 p.2) p = 0 := by
    rintro ⟨k, l⟩ hp
    rw [eq_of_matrix_lem_347 Q (matrixDef_73 A) hQ]
    have aux_sym_8910 : ν * χ k < c₀ ^ 2 * χ l := by
      have hl := hχ l
      have h := mul_lt_mul_of_pos_right hp (by positivity : (0 : ℝ) < c₀ ^ 2 * χ l)
      rwa [show T * (χ k * (χ l)⁻¹) * (c₀ ^ 2 * χ l) = ν * χ k by
        rw [h_step_53689]; field_simp, one_mul] at h
    refine Submodule.span_induction (p := fun X _ => X l k = 0) ?_ ?_ ?_ ?_ h_step_26873
    · rintro _ ⟨B, hB, rfl⟩
      simp [matrixDef_73, h_step_47190 B hB l k aux_sym_8910]
    · simp
    · intro X Y _ _ hX hY
      simp [hX, hY]
    · intro a X _ hX
      simp [hX]
  have hbound := hS2 _ _ (fun p : κ × κ => matrixDef_73 A p.1 p.2) T ν hK hT
    (by rw [trace_of_matrix_lem_2 Q (matrixDef_73 A) hQ]; exact aux_sym_6778 A hA) aux_sym_6647 (i, j)
  simp only [matrixDef_73, map_apply] at hbound
  calc |(A i j : ℝ)| ≤ Real.sqrt (C₂ * ν * T) := Real.abs_le_sqrt hbound
    _ = Real.sqrt C₂ / c₀ * ν := by
      rw [show C₂ * ν * T = C₂ * (ν / c₀) ^ 2 by rw [h_step_53689]; field_simp,
        Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (div_nonneg hν.le hc₀.le)]
      ring

end aux_sym_9078

