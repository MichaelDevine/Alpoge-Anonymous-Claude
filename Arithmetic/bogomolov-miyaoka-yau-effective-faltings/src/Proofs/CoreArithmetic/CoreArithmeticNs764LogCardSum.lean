import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8.CoreArithmeticNs764

open Matrix

variable {k J : Type} {r : ℕ}

theorem log_card_sum_le_lem_2 [Field k] {ι : Type} {v : AbsoluteValue k ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (s : Finset ι)
    (f : ι → k) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun x => v x ≤ M) (fun a b ha hb => (core_arithmetic_eq_lem_15176 a b).trans (max_le ha hb))
    (by simpa using hM) h

theorem det_prop_of_matrix_lem_22 [Field k] (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k) :
    detProdDef v A 1 = ⨆ σ : Fin r → J, v (A.submatrix id σ).det := by
  simp [detProdDef]

theorem det_le_of_matrix_lem_40 [Field k] [Finite J] (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k)
    (σ : Fin r → J) :
    v (A.submatrix id σ).det ≤ detProdDef v A 1 := by
  rw [det_prop_of_matrix_lem_22]
  exact le_ciSup (f := fun σ : Fin r → J => v (A.submatrix id σ).det)
    (Set.finite_range _).bddAbove σ

theorem core_arithmetic_eq_of_matrix_lem_420 [Field k] (A : Matrix (Fin r) J k) (σ : Fin r → J) (i : Fin r) (j : J) :
    (A.submatrix id σ).updateCol i (fun l => A l j) = A.submatrix id (Function.update σ i j) := by
  ext l m
  by_cases h : m = i
  · subst h
    simp
  · simp [Matrix.updateCol_ne h, Function.update_of_ne h]

theorem sum_eq_of_matrix_lem [Field k] [Fintype J] (A : Matrix (Fin r) J k) (c : J → k) :
    A *ᵥ c = ∑ j, c j • fun l => A l j := by
  ext l
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem det_sum_eq_of_matrix_lem_32 [Field k] [Fintype J] (A : Matrix (Fin r) J k) (σ : Fin r → J)
    (i : Fin r) (c : J → k) :
    ((A.submatrix id σ).updateCol i (A *ᵥ c)).det =
      ∑ j, c j * (A.submatrix id (Function.update σ i j)).det := by
  rw [← Matrix.cramer_apply, sum_eq_of_matrix_lem, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply,
    core_arithmetic_eq_of_matrix_lem_420]

theorem sum_eq_of_matrix_lem_70 [Field k] [Fintype J] [DecidableEq J] (A : Matrix (Fin r) J k)
    (σ : Fin r → J) (x : Fin r → k) :
    A *ᵥ (fun j => ∑ m, if σ m = j then x m else 0) = A.submatrix id σ *ᵥ x := by
  ext l
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

end Arithmetic2.Parshin.LinearRecurrenceNs8.CoreArithmeticNs764

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open Matrix CoreArithmeticNs764

theorem artin_galois_eq_lem_9884 : IsPolynomialRingsEqPred952 := by
  intro _ k J _ _ r v A ω core_arithmetic_eq_lem_15176 _ hpos y
  classical
  constructor
  · rintro ⟨c, hc, rfl⟩ σ i
    rw [det_sum_eq_of_matrix_lem_32]
    refine log_card_sum_le_lem_2 core_arithmetic_eq_lem_15176 _ _ hpos.le fun j _ => ?_
    rw [map_mul]
    calc v (c j) * v (A.submatrix id (Function.update σ i j)).det
        ≤ 1 * detProdDef v A 1 := mul_le_mul (hc j) (det_le_of_matrix_lem_40 v A _) (v.nonneg _) zero_le_one
      _ = detProdDef v A 1 := one_mul _
  · intro H
    have coeff_ne_zero_of_val_lem : Nonempty (Fin r → J) := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [det_prop_of_matrix_lem_22, Real.iSup_of_isEmpty] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨σ, hσ⟩ := exists_eq_ciSup_of_finite (f := fun σ : Fin r → J => v (A.submatrix id σ).det)
    rw [← det_prop_of_matrix_lem_22] at hσ
    set B := A.submatrix id σ with hB
    have diff_det_eq_of_matrix_lem_6 : B.det ≠ 0 := v.pos_iff.mp (hσ ▸ hpos)
    set x : Fin r → k := (B.det)⁻¹ • B.cramer y with hx
    have h_le_hyp_15230 : ∀ m, v (x m) ≤ 1 := fun m => by
      rw [hx, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, Matrix.cramer_apply, hσ,
        inv_mul_le_iff₀ hpos, mul_one]
      exact H σ m
    refine ⟨fun j => ∑ m, if σ m = j then x m else 0, fun j => ?_, ?_⟩
    · refine log_card_sum_le_lem_2 core_arithmetic_eq_lem_15176 _ _ zero_le_one fun m _ => ?_
      split_ifs
      · exact h_le_hyp_15230 m
      · simp
    · rw [sum_eq_of_matrix_lem_70, ← hB, hx, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
        inv_mul_cancel₀ diff_det_eq_of_matrix_lem_6, one_smul]

end Arithmetic2.Parshin.LinearRecurrenceNs8
