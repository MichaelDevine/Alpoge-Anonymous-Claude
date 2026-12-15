import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticDvdPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522SumEq460

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {M : ℕ}

private theorem core_arithmetic_le_lem_6742 (hM : coreArithmeticDef_1530 g ≤ M) : 5 ≤ M := by
  have h₁ : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
  have h₂ := Nat.factorial_pos (g + 2)
  unfold coreArithmeticDef_1530 at hM
  nlinarith

private theorem exp_le_lem_558 (hM : coreArithmeticDef_1530 g ≤ M) : Real.exp (-((g + 2) * M)) * (6 * M ^ 2) < 1 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast core_arithmetic_le_lem_6742 hM
  have h₁ := Real.pow_div_factorial_le_exp (2 * M : ℝ) (by positivity) 3
  have h₂ : Real.exp (2 * M) ≤ Real.exp ((g + 2) * M) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
  norm_num [Nat.factorial] at h₁
  nlinarith [mul_pos (show (0 : ℝ) < M ^ 2 by positivity) (show (0 : ℝ) < 2 * M - 9 by linarith)]

private theorem exp_le_lem_50 (hM : coreArithmeticDef_1530 g ≤ M) : Real.exp (-((g + 2) * M)) < 1 / 2 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast core_arithmetic_le_lem_6742 hM
  have := exp_le_lem_558 hM
  nlinarith [Real.exp_pos (-((g + 2 : ℝ) * M)), mul_self_nonneg (M - 5 : ℝ),
    mul_pos (Real.exp_pos (-((g + 2 : ℝ) * M))) (show (0 : ℝ) < 6 * M ^ 2 - 2 by nlinarith)]

private theorem exp_norm_abs_le_lem (h : Ω.IsSymm) (a : V (Fin g)) : (matrixMatrixDef_18 Ω a fun _ => 1) = CoreArithmeticNs1748 Ω a :=
  (exp_card_norm_le_lem_4 a none).symm.trans (matrix_linear_eq_lem_10374 h a)

private theorem CombinatoricsGraphNs10.exp_norm_le_of_abs_lem_4 (h : CombinatoricsGraphNs10 Ω) (hM : coreArithmeticDef_1530 g ≤ M) {p : (Fin g → ℝ) → ℂ} (hp : ConvexMeasureNs1542 p)
    {c : ℂ} (k : ∀ b : MatrixLinearNs1568 (Fin g) M, matrixMatrixDef_18 Ω (IsConvexMeasureExistsPred2 b) p = c * matrixMatrixDef_18 Ω (IsConvexMeasureExistsPred2 b) fun _ => 1) {m : Fin g → ℤ}
    (hm : ∀ i, |m i| ≤ 2) : ‖p (fun i => m i / M) - c‖ ≤ Real.exp (-((g + 2) * M)) * (1 + ‖c‖) := by
  have val_fld_5106 := core_arithmetic_le_lem_6742 hM
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by omega]
  obtain ⟨u, -, hu⟩ := matrix_norm_sum_le_lem_4 (N := M) (by omega) (0 : V (Fin g)) m
  have one : ConvexMeasureNs1542 fun _ : Fin g → ℝ => 1 := abs_sum_le_lem_190 none
  have e₁ := hu Ω _ p h.InjSurjStruct hp
  have e₂ := hu Ω _ _ h.InjSurjStruct one
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at e₁ e₂
  have core_arithmetic_eq_lem_15176 (i) : |(m i : ℝ) / M| ≤ 2 / M := by
    rw [abs_div, abs_of_pos m0]
    gcongr
    exact_mod_cast hm i
  have b₁ := h.exp_norm_le_of_abs_lem_8 hM core_arithmetic_eq_lem_15176 hp 0
  have b₂ := h.exp_norm_le_of_abs_lem_8 hM core_arithmetic_eq_lem_15176 one 0
  have e : matrixSumMatrixDef_6 M Ω 0 (fun i => m i / M) p = c * matrixSumMatrixDef_6 M Ω 0 (fun i => m i / M) fun _ => 1 := by
    rw [← e₁, ← e₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [k, mul_left_comm]
  have MatrixLinearNs1222 : 0 < ‖matrixMatrixDef_96 Ω 0 fun i => m i / M‖ := norm_pos_iff.2 (matrix_linear_ne_zero_lem_362 _)
  rw [e] at b₁
  generalize matrixSumMatrixDef_6 M Ω 0 (fun i => m i / M) (fun _ => 1) = S at b₁ b₂
  generalize (matrixMatrixDef_96 Ω 0 fun i => m i / M) = G at b₁ b₂ MatrixLinearNs1222
  refine le_of_mul_le_mul_right ?_ MatrixLinearNs1222
  calc _ = ‖c * (S - 1 * G) - (c * S - p (fun i => m i / M) * G)‖ := by
        rw [← norm_mul]
        congr 1
        ring
    _ ≤ ‖c‖ * (Real.exp (-((g + 2) * M)) * ‖G‖) + Real.exp (-((g + 2) * M)) * ‖G‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ b₁)
        rw [norm_mul]
        gcongr
    _ = _ := by ring

private theorem CombinatoricsGraphNs10.norm_lt_lem_2 (h : CombinatoricsGraphNs10 Ω) (hM : coreArithmeticDef_1530 g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) (d : ∀ i j, ‖D i j‖ ≤ 1) {c : ℂ} (k : ∀ b : MatrixLinearNs1568 (Fin g) M,
      matrixMatrixDef_18 Ω (IsConvexMeasureExistsPred2 b) (fun x => artinGaloisDef_132 x ⬝ᵥ D *ᵥ artinGaloisDef_132 x) = c * matrixMatrixDef_18 Ω (IsConvexMeasureExistsPred2 b) fun _ => 1) (i j : Fin g) : ‖D i j‖ < 1 := by
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by have := core_arithmetic_le_lem_6742 hM; omega]
  have hδ := exp_le_lem_50 hM
  have prop_fld_1140 := exp_le_lem_558 hM
  have δ0 := Real.exp_pos (-((g + 2 : ℝ) * M))
  have key := fun m => h.exp_norm_le_of_abs_lem_4 hM (abs_sum_le_of_matrix_norm_lem d) k (m := m)
  generalize Real.exp (-((g + 2 : ℝ) * M)) = δ at hδ prop_fld_1140 δ0 key
  have c0 : ‖c‖ ≤ δ * (1 + ‖c‖) := by simpa [artinGaloisDef_132, dotProduct] using key 0 (by simp)
  have c1 : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c]
  have bound (m : Fin g → ℤ) (hm : ∀ i, |m i| ≤ 2) :
      ‖(fun i => (m i : ℂ)) ⬝ᵥ D *ᵥ fun i => (m i : ℂ)‖ ≤ 4 * δ * M ^ 2 := by
    have e : artinGaloisDef_132 (fun i => (m i : ℝ) / M) = (M : ℂ)⁻¹ • fun i => (m i : ℂ) := by
      funext i
      simp [artinGaloisDef_132, div_eq_inv_mul]
    have := (norm_le_norm_sub_add _ c).trans (add_le_add (key m hm) c0)
    rw [e, mulVec_smul, dotProduct_smul, smul_dotProduct, norm_smul, norm_smul, norm_inv, norm_natCast,
      inv_mul_le_iff₀ m0, inv_mul_le_iff₀ m0] at this
    refine this.trans ?_
    nlinarith [mul_nonneg (mul_pos δ0 (pow_pos m0 2)).le (sub_nonneg.2 c1)]
  have cast (l : Fin g) : (fun i => ((Pi.single l 1 : Fin g → ℤ) i : ℂ)) = Pi.single l 1 := by
    funext i
    simp [Pi.single_apply]
  have small (l i : Fin g) : |(Pi.single l 1 : Fin g → ℤ) i| ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have diag (l : Fin g) : ‖D l l‖ ≤ 4 * δ * M ^ 2 := by
    simpa [cast] using bound (Pi.single l 1) fun i => (small l i).trans one_le_two
  have off : ‖D i i + D j j + 2 * D i j‖ ≤ 4 * δ * M ^ 2 := by
    have := bound (Pi.single i 1 + Pi.single j 1) fun l =>
      (abs_add_le _ _).trans ((add_le_add (small i l) (small j l)).trans_eq one_add_one_eq_two)
    have e : (fun l => ((Pi.single i 1 + Pi.single j 1 : Fin g → ℤ) l : ℂ)) = Pi.single i 1 + Pi.single j 1 := by
      rw [← cast, ← cast]
      funext l
      simp
    rw [e] at this
    convert this using 2
    simp [mulVec_add, hD.apply i j]
    ring
  have two : ‖2 * D i j‖ ≤ ‖D i i + D j j + 2 * D i j‖ + ‖D i i‖ + ‖D j j‖ := by
    refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _))
    congr 1
    ring
  rw [norm_mul, Complex.norm_ofNat] at two
  linarith [diag i, diag j]

theorem CombinatoricsGraphNs10.norm_exists_lem_194 (h : CombinatoricsGraphNs10 Ω) (hM : coreArithmeticDef_1530 g ≤ M) :
    ∃ b : MatrixLinearNs1568 (Fin g) M, 1 / 2 ≤ ‖CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b)‖ := by
  by_contra! n
  have val_fld_5106 := core_arithmetic_le_lem_6742 hM
  obtain ⟨u, u1, hu⟩ := matrix_norm_sum_le_lem_4 (N := M) (by omega) (0 : V (Fin g)) 0
  have one : ConvexMeasureNs1542 fun _ : Fin g → ℝ => 1 := abs_sum_le_lem_190 none
  have e := hu Ω _ _ h.InjSurjStruct one
  have b := h.exp_norm_le_of_abs_lem_8 hM (v := fun _ => 0) (fun _ => by rw [abs_zero]; positivity) one 0
  have G : matrixMatrixDef_96 Ω 0 (fun _ => 0) = 1 := by simp [matrixMatrixDef_96, artinGaloisDef_132, dotProduct, matrix_linear_ne_zero_lem_322]
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, zero_div, exp_norm_abs_le_lem h.symm] at e
  rw [← e, G, mul_one, norm_one, mul_one] at b
  have s : ‖∑ b, u b * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b)‖ ≤ (∑ b, ‖u b‖) * (1 / 2) := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_mul]
    gcongr
    exact (n b).le
  have t := norm_sub_norm_le 1 (∑ b, u b * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b))
  rw [norm_one, norm_sub_rev] at t
  linarith [exp_le_lem_50 hM]

theorem CombinatoricsGraphNs10.core_arithmetic_eq_zero_of_matrix_lem_14 (h : CombinatoricsGraphNs10 Ω) (hM : coreArithmeticDef_1530 g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ} (k : ∀ b : MatrixLinearNs1568 (Fin g) M,
      matrixMatrixDef_18 Ω (IsConvexMeasureExistsPred2 b) (fun x => artinGaloisDef_132 x ⬝ᵥ D *ᵥ artinGaloisDef_132 x) = c * matrixMatrixDef_18 Ω (IsConvexMeasureExistsPred2 b) fun _ => 1) : D = 0 := by
  by_contra n
  obtain ⟨i₀, j₀, n⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! z
    exact n (Matrix.ext z)
  have : Nonempty (Fin g × Fin g) := ⟨(i₀, j₀)⟩
  obtain ⟨⟨i, j⟩, IsMatrixLinearLePred76⟩ := Finite.exists_max fun p : Fin g × Fin g => ‖D p.1 p.2‖
  have abelianHeightsDef_526 : 0 < ‖D i j‖ := (norm_pos_iff.2 n).trans_le (IsMatrixLinearLePred76 (i₀, j₀))
  have nm (s t) : ‖((D i j)⁻¹ • D) s t‖ = ‖D i j‖⁻¹ * ‖D s t‖ := by simp
  have := h.norm_lt_lem_2 hM (hD.smul (D i j)⁻¹) (c := (D i j)⁻¹ * c)
    (fun s t => by rw [nm, inv_mul_le_one₀ abelianHeightsDef_526]; exact IsMatrixLinearLePred76 (s, t)) (fun b => by
      rw [mul_assoc, ← k]
      simp only [combinatorics_graph_eq_of_sum_lem_50, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc, tsum_mul_left]) i j
  rw [nm, inv_mul_cancel₀ abelianHeightsDef_526.ne'] at this
  exact this.false

theorem CombinatoricsGraphNs10.combinatorics_graph_eq_zero_of_has_deriv_lem_2 (h : CombinatoricsGraphNs10 Ω) (hM : coreArithmeticDef_1530 g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ}
    (k : ∀ b : MatrixLinearNs1568 (Fin g) M, HasDerivAt (fun t : ℂ => CoreArithmeticNs1748 (Ω + t • D) (IsConvexMeasureExistsPred2 b)) (c * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b)) 0) : D = 0 := by
  have h_eq_hyp_8246 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  refine h.core_arithmetic_eq_zero_of_matrix_lem_14 hM hD (c := (Real.pi * I)⁻¹ * c) fun b => ?_
  have d := has_deriv_sum_eq_of_matrix_lem_8 h.absDef_314.2 D (IsConvexMeasureExistsPred2 b)
  simp only [fun t : ℂ => matrix_linear_eq_lem_10374 (h.symm.add (hD.smul t)) (IsConvexMeasureExistsPred2 b)] at d
  have e (l : Fin g → ℤ) : (artinGaloisDef_132 fun i => (l i : ℝ) + (IsConvexMeasureExistsPred2 b).1 i) = IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l := by
    funext i
    simp [artinGaloisDef_132, IsIdealCardAbsExistsPred]
  rw [exp_norm_abs_le_lem h.symm, mul_assoc, ← d.unique (k b), inv_mul_cancel_left₀ h_eq_hyp_8246, combinatorics_graph_eq_of_sum_lem_50]
  simp only [e]

end CoreArithmeticNs2522
