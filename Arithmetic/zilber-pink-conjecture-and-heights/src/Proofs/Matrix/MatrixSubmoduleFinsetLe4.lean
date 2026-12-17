import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetComplex85
import Proofs.Matrix.MatrixDetTrace48
import Proofs.General.AuxLeLemmas209
import Proofs.Matrix.MatrixSubmoduleFinset6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388
open Matrix aux_sym_6671 aux_sym_6671.L
open aux_sym_9078 (matrixDef_73 aux_sym_7418)

theorem aux_le_lem_8848 {D : AuxStruct54} {R : ℕ} (hR : aux_sym_6058 R) (hn : D.n ≤ R) {U : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ} {N : ℕ} {v : aux_sym_5046 D.n ℤ}
    {P : aux_sym_5527 D.n} (hP : aux_sym_4990 R P) (hr : D.aux_sym_22 P (1 / R) y) (o : D.aux_sym_5787 U y) (d : D.AuxNs244 U N v) (i j : Fin D.n) :
    |(v i j : ℝ)| ≤ (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) := by
  obtain ⟨hy, χ, w⟩ := hr
  obtain ⟨b, rfl⟩ : ∃ b : Fin D.n → aux_sym_3583 D.n ℤ, v = (of b)ᵀ :=
    ⟨fun i => v *ᵥ Pi.single i 1, by ext k i; simp [mulVec_single_one]⟩
  have hb : ∀ i, (of b)ᵀ *ᵥ Pi.single i 1 = b i := fun i => by ext k; simp [mulVec_single_one]
  have aux_sym_8407 : ∀ i, aux_sym_7755 (b i) ∈ U := fun i => hb i ▸ (d.2 (Pi.single i 1)).1
  have aux_sym_6691 : ∀ i, ∀ x ∈ U, ((N : ℚ) • aux_sym_7755 (Pi.single i 1) - aux_sym_7755 (b i)) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0 := fun i =>
    hb i ▸ (d.2 (Pi.single i 1)).2
  set v : aux_sym_5046 D.n ℤ := (of b)ᵀ with aux_sym_6589
  have r1 : ∀ x, matrixDef_73 v *ᵥ x ∈ aux_sym_4713 U := fun x => by
    rw [show matrixDef_73 v *ᵥ x = ∑ i, x i • aux_sym_8218 (aux_sym_7755 (b i)) by ext; simp [v, aux_sym_8218, aux_sym_7755, matrixDef_73, mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (aux_sym_122.aux_lem_33201 (aux_sym_8407 i))
  have r2 : ∀ x ∈ aux_sym_4713 U, (((N : ℝ) • 1 - matrixDef_73 v)ᵀ * aux_sym_9261 D.L ℝ) *ᵥ x = 0 := fun x hx =>
    aux_sym_122.aux_lem_7492 (mulVecLin _) ⊥ (fun a ha => funext fun i => by
      have := aux_sym_122.aux_eq_lem_5730 ((N : ℚ) • aux_sym_7755 (Pi.single i 1) - aux_sym_7755 (b i)) a
      rw [aux_sym_6691 i a ha, Rat.cast_zero] at this
      rw [mulVecLin_apply, ← mulVec_mulVec]
      refine Eq.trans (congrArg (· ⬝ᵥ _) (funext fun k => ?_)) this
      by_cases h : k = i <;> simp [v, aux_sym_8218, aux_sym_7755, matrixDef_73, h]) hx
  have aux_sym_1252 : ((N : ℝ) • 1 - matrixDef_73 v)ᵀ * D.aux_sym_6532 y * matrixDef_73 v = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have := r2 _ (aux_sym_122.aux_mem_lem_1262 o (r1 (Pi.single i 1)))
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc _ (aux_sym_9261 D.L ℝ)] at this
    rw [zero_mulVec, show D.aux_sym_6532 y = -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y) from rfl, mul_neg, neg_mul, neg_mulVec, this, neg_zero]
  have aux_sym_3759 : (0 : ℝ) < N := Nat.cast_pos.2 d.1
  have aux_sym_4960 : (D.aux_sym_6532 y)ᵀ = D.aux_sym_6532 y := (aux_sym_122.aux_lem_24295 hy).1
  have u := (aux_sym_122.aux_lem_24295 hy).det_pos.ne'
  rw [transpose_sub, transpose_smul, transpose_one, sub_mul, sub_mul, sub_eq_zero, smul_mul_assoc, one_mul,
    smul_mul_assoc] at aux_sym_1252
  have s : (matrixDef_73 v)ᵀ * D.aux_sym_6532 y = D.aux_sym_6532 y * matrixDef_73 v := smul_right_injective _ aux_sym_3759.ne' (by
    have := congrArg transpose aux_sym_1252
    simp only [transpose_smul, transpose_mul, aux_sym_4960, transpose_transpose, ← mul_assoc] at this
    exact this.trans aux_sym_1252.symm)
  have q : matrixDef_73 v * matrixDef_73 v = (N : ℝ) • matrixDef_73 v := by
    rw [← nonsing_inv_mul_cancel_left _ (matrixDef_73 v * matrixDef_73 v) u.isUnit, ← mul_assoc (D.aux_sym_6532 y), ← s, ← aux_sym_1252, mul_smul_comm,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_sym_6671.R.trace_card_le_of_matrix_lem (e := (N : ℝ)⁻¹ • matrixDef_73 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ aux_sym_3759.ne'])
  have B := aux_lem_10842 (Fin D.n) R hR (by simpa using hn) (D.aux_sym_6532 y) (matrixDef_73 v) (matrixDef_73 P.1) (matrixDef_73 P⁻¹.1) (P⁻¹.1 * v * P.1) χ
    ((D.n + 1) * N ^ 2) (by rw [← aux_sym_6671.R.eq_of_matrix_lem_87, P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    (by simp only [aux_sym_6671.R.eq_of_matrix_lem_87]) w u s (by positivity) (by
      rw [trace_smul, inv_smul_eq_iff₀ aux_sym_3759.ne'] at aux_sym_5555
      have : (k : ℝ) ≤ D.n := by exact_mod_cast aux_sym_5336.trans_eq (Fintype.card_fin _)
      rw [q, trace_smul, aux_sym_5555, smul_eq_mul, smul_eq_mul]; nlinarith [mul_pos aux_sym_3759 aux_sym_3759])
  have e : v = P.1 * (P⁻¹.1 * v * P.1) * P⁻¹.1 := by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
  generalize P⁻¹.1 * v * P.1 = v' at B e
  have c : ∀ l k, |(P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| ≤ (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R := fun l k => by
    have p1 : |(P.1 i k : ℝ)| ≤ R := by exact_mod_cast (hP i k).1
    have p2 : |(P⁻¹.1 l j : ℝ)| ≤ R := by exact_mod_cast (hP l j).2
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul p1 (B k l) (abs_nonneg _) (Nat.cast_nonneg _)) p2 (abs_nonneg _) (by positivity)
  calc |(v i j : ℝ)| = |∑ l, ∑ k, (P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| := by
        rw [e]; simp only [mul_apply, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    _ ≤ ∑ l : Fin D.n, ∑ k : Fin D.n, (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => c l k))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem aux_le_lem_7338 {R n : ℕ} (hn : n ≤ R) : n ^ 2 * (R * (A 1 R * (n + 1)) * R) ≤ A 2 R := by
  have x0 : R < A 1 R := lt_ack_right 6 R
  generalize hx : A 1 R = x at x0
  have h2 : A 2 R = ack 6 x := by rw [← hx]; rfl
  rw [h2]
  have a1 : n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 6 := by
    have : n + 1 ≤ x := by omega
    calc n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 2 * (x * (x * x) * x) := by gcongr <;> omega
      _ = x ^ 6 := by ring
  have a2 : x ^ 6 ≤ 2 ^ (6 * x) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := x)).le 6
  have a3 : 6 * x ≤ 2 ^ (x + 5) := by
    have := Nat.lt_two_pow_self (n := x)
    have aux_sym_6595 : 2 ^ (x + 5) = 2 ^ x * 32 := by rw [pow_add]; norm_num
    omega
  exact a1.trans (a2.trans ((Nat.pow_le_pow_right two_pos a3).trans (aux_sym_4729.N.aux_sym_7269 x)))

theorem aux_lem_17119 {G : ℕ → ℕ} (g : AuxStruct114 G) : aux_sym_2153 G := fun D R b hs l U y N v ⟨P, hP, hr⟩ o d i j => by
  have c := aux_le_lem_8848 hs.1 hs.2.1.1 hP hr o d i j
  have k : D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) ≤ b :=
    (aux_le_lem_7338 hs.2.1.1).trans ((K.aux_sym_4136 g (n := 1) (by omega) R).trans l)
  have k' : (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) ≤ b * N ^ 2 := by
    have : ((D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) : ℕ) : ℝ) ≤ b := by exact_mod_cast k
    push_cast at this
    nlinarith [sq_nonneg (N : ℝ)]
  exact_mod_cast c.trans k'

theorem aux_lem_20581 {F : ℕ → ℕ} (g : AuxStruct114 F) : aux_sym_2153 (aux_sym_8270 F) := aux_lem_17119 (aux_sym_4729.N.aux_lem_10807 g)

end aux_sym_4729.aux_sym_3388
