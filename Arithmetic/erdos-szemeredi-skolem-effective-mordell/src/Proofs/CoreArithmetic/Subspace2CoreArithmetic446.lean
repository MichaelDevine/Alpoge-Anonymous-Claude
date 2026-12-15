module
public import Proofs.WittSubspace.Subspace2AbsStruct102

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

open Matrix

variable {L D : ℕ}

private def coreArithmeticDef_446 {α : Type*} [CommRing α] {k : ℕ} (polynomial_rings_eq_lem_4394 : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x : Fin L → α) : α :=
  ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * x (polynomial_rings_eq_lem_4394 i) * (N i : α)

private def matrixMatrixDef_280 (C' : Fin L → Fin D → ℤ) {k : ℕ} (polynomial_rings_eq_lem_4394 : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j => vecCons (w (polynomial_rings_eq_lem_4394 i)) (fun j' => C' (polynomial_rings_eq_lem_4394 i) (S j')) j

private def coreArithmeticDef_528 (C' : Fin L → Fin D → ℤ) {k : ℕ} (polynomial_rings_eq_lem_4394 : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (i : Fin (k + 1)) : ℤ :=
  (Matrix.of fun a b => C' (polynomial_rings_eq_lem_4394 (i.succAbove a)) (S b)).det

private def IsMatrixDetExistsPred62 (C' : Fin L → Fin D → ℤ) (k : ℕ) : Prop :=
  ∃ (R : Fin k → Fin L) (S : Fin k → Fin D), (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0

private theorem det_eq_of_matrix_lem_114 (C' : Fin L → Fin D → ℤ) {k : ℕ} (polynomial_rings_eq_lem_4394 : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    (matrixMatrixDef_280 C' polynomial_rings_eq_lem_4394 S w).det = coreArithmeticDef_446 polynomial_rings_eq_lem_4394 (coreArithmeticDef_528 C' polynomial_rings_eq_lem_4394 S) w := by
  rw [det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (matrixMatrixDef_280 C' polynomial_rings_eq_lem_4394 S w).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b => C' (polynomial_rings_eq_lem_4394 (i.succAbove a)) (S b) := by
    ext a b
    simp [matrixMatrixDef_280]
  rw [h]
  simp [matrixMatrixDef_280, coreArithmeticDef_528]

private theorem det_sum_eq_lem (C' : Fin L → Fin D → ℤ) {k : ℕ} (polynomial_rings_eq_lem_4394 : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    ∑ r, (matrixMatrixDef_280 C' polynomial_rings_eq_lem_4394 S (Pi.single r 1)).det * w r =
      coreArithmeticDef_446 polynomial_rings_eq_lem_4394 (coreArithmeticDef_528 C' polynomial_rings_eq_lem_4394 S) w := by
  simp only [det_eq_of_matrix_lem_114, coreArithmeticDef_446, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.single_apply, mul_ite, ite_mul]
  ring

private theorem det_abs_le_lem_4 (C' : Fin L → Fin D → ℤ) {H : ℕ}
    (hC : ∀ r d, |C' r d| ≤ H) {k : ℕ} (polynomial_rings_eq_lem_4394 : Fin (k + 1) → Fin L) (S : Fin k → Fin D)
    (r : Fin L) : |(matrixMatrixDef_280 C' polynomial_rings_eq_lem_4394 S (Pi.single r 1)).det| ≤ coreArithmeticDef_2310 L H := by
  by_cases hinj : Function.Injective polynomial_rings_eq_lem_4394
  · have hk : k + 1 ≤ L := by simpa using Fintype.card_le_of_injective polynomial_rings_eq_lem_4394 hinj
    have h_step_hyp_1538 : ∀ i j, AbsoluteValue.abs (matrixMatrixDef_280 C' polynomial_rings_eq_lem_4394 S (Pi.single r 1) i j) ≤
        ((H : ℤ) + 1) := by
      intro i j
      cases j using Fin.cases with
      | zero =>
        simp only [matrixMatrixDef_280, of_apply, cons_val_zero, AbsoluteValue.abs_apply,
          Pi.single_apply]
        split_ifs
        · simp
        · simp
          positivity
      | succ j =>
        simp only [matrixMatrixDef_280, of_apply, cons_val_succ, AbsoluteValue.abs_apply]
        linarith [hC (polynomial_rings_eq_lem_4394 i) (S j)]
    have diff_det_eq_of_matrix_lem_6 := det_le h_step_hyp_1538
    simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at diff_det_eq_of_matrix_lem_6
    refine diff_det_eq_of_matrix_lem_6.trans ?_
    simp only [coreArithmeticDef_2310, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have h1 : ((k + 1).factorial : ℤ) ≤ (L.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le hk
    have h2 : ((H : ℤ) + 1) ^ (k + 1) ≤ ((H : ℤ) + 1) ^ L :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg H : (0 : ℤ) ≤ H)]) hk
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · obtain ⟨i, j, hij, coeff_ne_zero_of_val_lem⟩ : ∃ i j, polynomial_rings_eq_lem_4394 i = polynomial_rings_eq_lem_4394 j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, coeff_ne_zero_of_val_lem⟩ := hinj
      exact ⟨i, j, hij, coeff_ne_zero_of_val_lem⟩
    rw [det_zero_of_row_eq coeff_ne_zero_of_val_lem (by funext b; simp [matrixMatrixDef_280, hij])]
    simp

private theorem inj_prop_of_matrix_det_lem_2 {C' : Fin L → Fin D → ℤ} {k : ℕ} {R : Fin k → Fin L}
    {S : Fin k → Fin D} (h : (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0) :
    Function.Injective R := by
  intro a a' h_le_hyp_15296
  by_contra coeff_ne_zero_of_val_lem
  exact h (det_zero_of_row_eq coeff_ne_zero_of_val_lem (by funext b; simp [h_le_hyp_15296]))

private theorem core_arithmetic_exists_lem_722 (C' : Fin L → Fin D → ℤ) :
    ∃ k, IsMatrixDetExistsPred62 C' k ∧ ¬ IsMatrixDetExistsPred62 C' (k + 1) := by
  by_contra hcon
  push Not at hcon
  have core_arithmetic_eq_lem_7230 : ∀ k, IsMatrixDetExistsPred62 C' k := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, Fin.elim0, by simp⟩
    | succ k ih => exact hcon k ih
  obtain ⟨R, S, h⟩ := core_arithmetic_eq_lem_7230 (L + 1)
  have := Fintype.card_le_of_injective R (inj_prop_of_matrix_det_lem_2 h)
  simp at this

private theorem core_arithmetic_eq_lem_4260 {k : ℕ} (polynomial_rings_eq_lem_4394 : Fin (k + 1) → Fin L) (N : Fin (k + 1) → ℤ)
    (x : Fin L → ℤ) :
    ((coreArithmeticDef_446 polynomial_rings_eq_lem_4394 N x : ℤ) : ℚ) = coreArithmeticDef_446 polynomial_rings_eq_lem_4394 N fun r => (x r : ℚ) := by
  simp [coreArithmeticDef_446]

private theorem core_arithmetic_eq_lem_15186 {α : Type*} [CommRing α] {k : ℕ} (polynomial_rings_eq_lem_4394 : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x y : Fin L → α) :
    coreArithmeticDef_446 polynomial_rings_eq_lem_4394 N (fun r => x r - y r) = coreArithmeticDef_446 polynomial_rings_eq_lem_4394 N x - coreArithmeticDef_446 polynomial_rings_eq_lem_4394 N y := by
  simp only [coreArithmeticDef_446, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem sum_eq_lem_1524 {α : Type*} [CommRing α] {k : ℕ} (polynomial_rings_eq_lem_4394 : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (A : Fin L → Fin D → α) (t : Fin D → α) :
    coreArithmeticDef_446 polynomial_rings_eq_lem_4394 N (fun r => ∑ d, A r d * t d) =
      ∑ d, t d * coreArithmeticDef_446 polynomial_rings_eq_lem_4394 N (fun r => A r d) := by
  simp only [coreArithmeticDef_446, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem core_arithmetic_eq_lem_24110 {α : Type*} [CommRing α] {k : ℕ} (l : Fin L)
    (R : Fin k → Fin L) (N : Fin (k + 1) → ℤ) (x : Fin L → α) (hx : ∀ a, x (R a) = 0) :
    coreArithmeticDef_446 (vecCons l R) N x = x l * N 0 := by
  simp [coreArithmeticDef_446, Fin.sum_univ_succ, hx]

theorem core_arithmetic_eq_lem_15260 : IsAbsSumIffPred := by
  intro L D H C' hC
  obtain ⟨k, ⟨R, S, hM⟩, hmax⟩ := core_arithmetic_exists_lem_722 C'
  refine ⟨fun l r => (matrixMatrixDef_280 C' (vecCons l R) S (Pi.single r 1)).det,
    fun l r => det_abs_le_lem_4 C' hC _ S r, fun v => ?_⟩
  simp only [det_sum_eq_lem]
  have hcol : ∀ l d,
      coreArithmeticDef_446 (vecCons l R) (coreArithmeticDef_528 C' (vecCons l R) S) (fun r => C' r d) = 0 := by
    intro l d
    rw [← det_eq_of_matrix_lem_114]
    by_contra coeff_ne_zero_of_val_lem
    refine hmax ⟨vecCons l R, vecCons d S, ?_⟩
    convert coeff_ne_zero_of_val_lem using 2
    ext i j
    cases j using Fin.cases <;> simp [matrixMatrixDef_280]
  have h_mem_hyp_2074 : ∀ l (t : Fin D → ℚ), coreArithmeticDef_446 (vecCons l R) (coreArithmeticDef_528 C' (vecCons l R) S)
      (fun r => ∑ d, (C' r d : ℚ) * t d) = 0 := by
    intro l t
    rw [sum_eq_lem_1524]
    refine Finset.sum_eq_zero fun d _ => ?_
    have h := congrArg (fun x : ℤ => (x : ℚ)) (hcol l d)
    simp only [core_arithmetic_eq_lem_4260, Int.cast_zero] at h
    rw [h, mul_zero]
  constructor
  · intro core_arithmetic_eq_lem_15176
    set B : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun a b => (C' (R a) (S b) : ℚ) with hB
    have h_det_le_hyp_12 : B.det ≠ 0 := by
      have h := RingHom.map_det (Int.castRingHom ℚ) (Matrix.of fun a b => C' (R a) (S b))
      have mvpoly_poly_coeff_eq_lem_106 : (Int.castRingHom ℚ).mapMatrix (Matrix.of fun a b => C' (R a) (S b)) = B := by
        ext a b
        simp [hB]
      rw [mvpoly_poly_coeff_eq_lem_106] at h
      rw [← h]
      simpa using hM
    set t₀ := B⁻¹ *ᵥ (fun a => (v (R a) : ℚ)) with ht₀
    have hBt : B *ᵥ t₀ = fun a => (v (R a) : ℚ) := by
      rw [ht₀, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h_det_le_hyp_12), one_mulVec]
    have hsum : ∀ r, ∑ d, (C' r d : ℚ) * (∑ b, if S b = d then t₀ b else 0) =
        ∑ b, (C' r (S b) : ℚ) * t₀ b := by
      intro r
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [mul_ite]
    refine ⟨fun d => ∑ b, if S b = d then t₀ b else 0, fun r => ?_⟩
    rw [hsum]
    have h_mem_hyp_98 : ∀ a, (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) (R a) = 0 := by
      intro a
      have h := congrFun hBt a
      simp only [mulVec, dotProduct, hB, of_apply] at h
      simp [← h]
    have hul := core_arithmetic_eq_lem_24110 r R (coreArithmeticDef_528 C' (vecCons r R) S)
      (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) h_mem_hyp_98
    rw [show (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) =
        fun r' => (v r' : ℚ) - ∑ d, (C' r' d : ℚ) * (∑ b, if S b = d then t₀ b else 0) by
      funext r'; rw [hsum], core_arithmetic_eq_lem_15186, h_mem_hyp_2074, ← core_arithmetic_eq_lem_4260, core_arithmetic_eq_lem_15176 r] at hul
    have hN : (coreArithmeticDef_528 C' (vecCons r R) S 0 : ℚ) ≠ 0 := by
      have : coreArithmeticDef_528 C' (vecCons r R) S 0 = (Matrix.of fun a b => C' (R a) (S b)).det := by
        simp [coreArithmeticDef_528]
      rw [this]
      exact_mod_cast hM
    have h0 := hul.symm
    simp only [Int.cast_zero, sub_zero] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hN)
  · rintro ⟨t, ht⟩ l
    have h := h_mem_hyp_2074 l t
    have core_arithmetic_eq_lem_15176 : (fun r => (v r : ℚ)) = fun r => ∑ d, (C' r d : ℚ) * t d := funext ht
    rw [← core_arithmetic_eq_lem_15176, ← core_arithmetic_eq_lem_4260] at h
    exact_mod_cast h

end Arithmetic2.Roth.Subspace2
