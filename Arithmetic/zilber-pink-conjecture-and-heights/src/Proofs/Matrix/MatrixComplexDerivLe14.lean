import Proofs.Matrix.MatrixComplexNormEq5
import Proofs.Matrix.MatrixComplexNorm27

namespace AuxNs4304

open AuxNs2092.K Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {M : ℕ}

private theorem aux_sym_10850 (hM : aux_sym_5756 g ≤ M) : 5 ≤ M := by
  have h₁ : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
  have h₂ := Nat.factorial_pos (g + 2)
  unfold aux_sym_5756 at hM
  nlinarith

private theorem exp_lt_lem_22 (hM : aux_sym_5756 g ≤ M) : Real.exp (-((g + 2) * M)) * (6 * M ^ 2) < 1 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast aux_sym_10850 hM
  have h₁ := Real.pow_div_factorial_le_exp (2 * M : ℝ) (by positivity) 3
  have h₂ : Real.exp (2 * M) ≤ Real.exp ((g + 2) * M) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
  norm_num [Nat.factorial] at h₁
  nlinarith [mul_pos (show (0 : ℝ) < M ^ 2 by positivity) (show (0 : ℝ) < 2 * M - 9 by linarith)]

private theorem exp_lt_lem_3 (hM : aux_sym_5756 g ≤ M) : Real.exp (-((g + 2) * M)) < 1 / 2 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast aux_sym_10850 hM
  have := exp_lt_lem_22 hM
  nlinarith [Real.exp_pos (-((g + 2 : ℝ) * M)), mul_self_nonneg (M - 5 : ℝ),
    mul_pos (Real.exp_pos (-((g + 2 : ℝ) * M))) (show (0 : ℝ) < 6 * M ^ 2 - 2 by nlinarith)]

private theorem aux_eq_lem_1037 (h : Ω.IsSymm) (a : V (Fin g)) : (auxDef_249 Ω a fun _ => 1) = aux_sym_4578 Ω a :=
  (complex_eq_of_option_lem_4 a none).symm.trans (aux_eq_lem_12187 h a)

private theorem AuxNs143.norm_exp_le_of_complex_lem_16 (h : AuxNs143 Ω) (hM : aux_sym_5756 g ≤ M) {p : (Fin g → ℝ) → ℂ} (hp : AuxNs4801 p)
    {c : ℂ} (k : ∀ b : aux_sym_6119 (Fin g) M, auxDef_249 Ω (aux_sym_283 b) p = c * auxDef_249 Ω (aux_sym_283 b) fun _ => 1) {m : Fin g → ℤ}
    (hm : ∀ i, |m i| ≤ 2) : ‖p (fun i => m i / M) - c‖ ≤ Real.exp (-((g + 2) * M)) * (1 + ‖c‖) := by
  have aux_sym_8362 := aux_sym_10850 hM
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by omega]
  obtain ⟨u, -, hu⟩ := matrix_complex_le_lem_12 (N := M) (by omega) (0 : V (Fin g)) m
  have one : AuxNs4801 fun _ : Fin g → ℝ => 1 := complex_of_option_lem_3 none
  have e₁ := hu Ω _ p h.aux_sym_325 hp
  have e₂ := hu Ω _ _ h.aux_sym_325 one
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at e₁ e₂
  have aux_sym_6589 (i) : |(m i : ℝ) / M| ≤ 2 / M := by
    rw [abs_div, abs_of_pos m0]
    gcongr
    exact_mod_cast hm i
  have b₁ := h.norm_exp_le_of_complex_lem_49 hM aux_sym_6589 hp 0
  have b₂ := h.norm_exp_le_of_complex_lem_49 hM aux_sym_6589 one 0
  have e : matrixComplexSumDef_6 M Ω 0 (fun i => m i / M) p = c * matrixComplexSumDef_6 M Ω 0 (fun i => m i / M) fun _ => 1 := by
    rw [← e₁, ← e₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [k, mul_left_comm]
  have aux_sym_4746 : 0 < ‖matrixComplexDef_50 Ω 0 fun i => m i / M‖ := norm_pos_iff.2 (ne_zero_of_complex_lem_37 _)
  rw [e] at b₁
  generalize matrixComplexSumDef_6 M Ω 0 (fun i => m i / M) (fun _ => 1) = S at b₁ b₂
  generalize (matrixComplexDef_50 Ω 0 fun i => m i / M) = G at b₁ b₂ aux_sym_4746
  refine le_of_mul_le_mul_right ?_ aux_sym_4746
  calc _ = ‖c * (S - 1 * G) - (c * S - p (fun i => m i / M) * G)‖ := by
        rw [← norm_mul]
        congr 1
        ring
    _ ≤ ‖c‖ * (Real.exp (-((g + 2) * M)) * ‖G‖) + Real.exp (-((g + 2) * M)) * ‖G‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ b₁)
        rw [norm_mul]
        gcongr
    _ = _ := by ring

private theorem AuxNs143.norm_lt_lem (h : AuxNs143 Ω) (hM : aux_sym_5756 g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) (d : ∀ i j, ‖D i j‖ ≤ 1) {c : ℂ} (k : ∀ b : aux_sym_6119 (Fin g) M,
      auxDef_249 Ω (aux_sym_283 b) (fun x => aux_sym_822 x ⬝ᵥ D *ᵥ aux_sym_822 x) = c * auxDef_249 Ω (aux_sym_283 b) fun _ => 1) (i j : Fin g) : ‖D i j‖ < 1 := by
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by have := aux_sym_10850 hM; omega]
  have hδ := exp_lt_lem_3 hM
  have aux_sym_5513 := exp_lt_lem_22 hM
  have δ0 := Real.exp_pos (-((g + 2 : ℝ) * M))
  have key := fun m => h.norm_exp_le_of_complex_lem_16 hM (of_matrix_complex_lem_135 d) k (m := m)
  generalize Real.exp (-((g + 2 : ℝ) * M)) = δ at hδ aux_sym_5513 δ0 key
  have c0 : ‖c‖ ≤ δ * (1 + ‖c‖) := by simpa [aux_sym_822, dotProduct] using key 0 (by simp)
  have c1 : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c]
  have bound (m : Fin g → ℤ) (hm : ∀ i, |m i| ≤ 2) :
      ‖(fun i => (m i : ℂ)) ⬝ᵥ D *ᵥ fun i => (m i : ℂ)‖ ≤ 4 * δ * M ^ 2 := by
    have e : aux_sym_822 (fun i => (m i : ℝ) / M) = (M : ℂ)⁻¹ • fun i => (m i : ℂ) := by
      funext i
      simp [aux_sym_822, div_eq_inv_mul]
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

theorem AuxNs143.norm_le_lem_257 (h : AuxNs143 Ω) (hM : aux_sym_5756 g ≤ M) :
    ∃ b : aux_sym_6119 (Fin g) M, 1 / 2 ≤ ‖aux_sym_4578 Ω (aux_sym_283 b)‖ := by
  by_contra! n
  have aux_sym_8362 := aux_sym_10850 hM
  obtain ⟨u, u1, hu⟩ := matrix_complex_le_lem_12 (N := M) (by omega) (0 : V (Fin g)) 0
  have one : AuxNs4801 fun _ : Fin g → ℝ => 1 := complex_of_option_lem_3 none
  have e := hu Ω _ _ h.aux_sym_325 one
  have b := h.norm_exp_le_of_complex_lem_49 hM (v := fun _ => 0) (fun _ => by rw [abs_zero]; positivity) one 0
  have G : matrixComplexDef_50 Ω 0 (fun _ => 0) = 1 := by simp [matrixComplexDef_50, aux_sym_822, dotProduct, aux_eq_lem_5886]
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, zero_div, aux_eq_lem_1037 h.symm] at e
  rw [← e, G, mul_one, norm_one, mul_one] at b
  have s : ‖∑ b, u b * aux_sym_4578 Ω (aux_sym_283 b)‖ ≤ (∑ b, ‖u b‖) * (1 / 2) := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_mul]
    gcongr
    exact (n b).le
  have t := norm_sub_norm_le 1 (∑ b, u b * aux_sym_4578 Ω (aux_sym_283 b))
  rw [norm_one, norm_sub_rev] at t
  linarith [exp_lt_lem_3 hM]

theorem AuxNs143.eq_zero_of_matrix_complex_lem_29 (h : AuxNs143 Ω) (hM : aux_sym_5756 g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ} (k : ∀ b : aux_sym_6119 (Fin g) M,
      auxDef_249 Ω (aux_sym_283 b) (fun x => aux_sym_822 x ⬝ᵥ D *ᵥ aux_sym_822 x) = c * auxDef_249 Ω (aux_sym_283 b) fun _ => 1) : D = 0 := by
  by_contra n
  obtain ⟨i₀, j₀, n⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! z
    exact n (Matrix.ext z)
  have : Nonempty (Fin g × Fin g) := ⟨(i₀, j₀)⟩
  obtain ⟨⟨i, j⟩, aux_sym_4537⟩ := Finite.exists_max fun p : Fin g × Fin g => ‖D p.1 p.2‖
  have aux_sym_6612 : 0 < ‖D i j‖ := (norm_pos_iff.2 n).trans_le (aux_sym_4537 (i₀, j₀))
  have nm (s t) : ‖((D i j)⁻¹ • D) s t‖ = ‖D i j‖⁻¹ * ‖D s t‖ := by simp
  have := h.norm_lt_lem hM (hD.smul (D i j)⁻¹) (c := (D i j)⁻¹ * c)
    (fun s t => by rw [nm, inv_mul_le_one₀ aux_sym_6612]; exact aux_sym_4537 (s, t)) (fun b => by
      rw [mul_assoc, ← k]
      simp only [sum_eq_of_complex_lem_68, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc, tsum_mul_left]) i j
  rw [nm, inv_mul_cancel₀ aux_sym_6612.ne'] at this
  exact this.false

theorem AuxNs143.eq_zero_of_complex_deriv_lem_16 (h : AuxNs143 Ω) (hM : aux_sym_5756 g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ}
    (k : ∀ b : aux_sym_6119 (Fin g) M, HasDerivAt (fun t : ℂ => aux_sym_4578 (Ω + t • D) (aux_sym_283 b)) (c * aux_sym_4578 Ω (aux_sym_283 b)) 0) : D = 0 := by
  have h_step_47251 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  refine h.eq_zero_of_matrix_complex_lem_29 hM hD (c := (Real.pi * I)⁻¹ * c) fun b => ?_
  have d := complex_deriv_of_matrix_lem_32 h.aux_sym_5808.2 D (aux_sym_283 b)
  simp only [fun t : ℂ => aux_eq_lem_12187 (h.symm.add (hD.smul t)) (aux_sym_283 b)] at d
  have e (l : Fin g → ℤ) : (aux_sym_822 fun i => (l i : ℝ) + (aux_sym_283 b).1 i) = aux_sym_4232 (aux_sym_283 b) l := by
    funext i
    simp [aux_sym_822, aux_sym_4232]
  rw [aux_eq_lem_1037 h.symm, mul_assoc, ← d.unique (k b), inv_mul_cancel_left₀ h_step_47251, sum_eq_of_complex_lem_68]
  simp only [e]

end AuxNs4304
