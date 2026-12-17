module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

open Matrix

variable {L D : ℕ}

private def sumDef_40 {α : Type*} [CommRing α] {k : ℕ} (aux_sym_6674 : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x : Fin L → α) : α :=
  ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * x (aux_sym_6674 i) * (N i : α)

private def matrixDef_324 (C' : Fin L → Fin D → ℤ) {k : ℕ} (aux_sym_6674 : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j => vecCons (w (aux_sym_6674 i)) (fun j' => C' (aux_sym_6674 i) (S j')) j

private def matrixDetDef_9 (C' : Fin L → Fin D → ℤ) {k : ℕ} (aux_sym_6674 : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (i : Fin (k + 1)) : ℤ :=
  (Matrix.of fun a b => C' (aux_sym_6674 (i.succAbove a)) (S b)).det

private def matrixDetDef_31 (C' : Fin L → Fin D → ℤ) (k : ℕ) : Prop :=
  ∃ (R : Fin k → Fin L) (S : Fin k → Fin D), (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0

private theorem det_eq_lem_24 (C' : Fin L → Fin D → ℤ) {k : ℕ} (aux_sym_6674 : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    (matrixDef_324 C' aux_sym_6674 S w).det = sumDef_40 aux_sym_6674 (matrixDetDef_9 C' aux_sym_6674 S) w := by
  rw [det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (matrixDef_324 C' aux_sym_6674 S w).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b => C' (aux_sym_6674 (i.succAbove a)) (S b) := by
    ext a b
    simp [matrixDef_324]
  rw [h]
  simp [matrixDef_324, matrixDetDef_9]

private theorem det_sum_lem (C' : Fin L → Fin D → ℤ) {k : ℕ} (aux_sym_6674 : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    ∑ r, (matrixDef_324 C' aux_sym_6674 S (Pi.single r 1)).det * w r =
      sumDef_40 aux_sym_6674 (matrixDetDef_9 C' aux_sym_6674 S) w := by
  simp only [det_eq_lem_24, sumDef_40, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.single_apply, mul_ite, ite_mul]
  ring

private theorem det_le_lem_7 (C' : Fin L → Fin D → ℤ) {H : ℕ}
    (hC : ∀ r d, |C' r d| ≤ H) {k : ℕ} (aux_sym_6674 : Fin (k + 1) → Fin L) (S : Fin k → Fin D)
    (r : Fin L) : |(matrixDef_324 C' aux_sym_6674 S (Pi.single r 1)).det| ≤ aux_decl_894 L H := by
  by_cases hinj : Function.Injective aux_sym_6674
  · have hk : k + 1 ≤ L := by simpa using Fintype.card_le_of_injective aux_sym_6674 hinj
    have h_step_1308 : ∀ i j, AbsoluteValue.abs (matrixDef_324 C' aux_sym_6674 S (Pi.single r 1) i j) ≤
        ((H : ℤ) + 1) := by
      intro i j
      cases j using Fin.cases with
      | zero =>
        simp only [matrixDef_324, of_apply, cons_val_zero, AbsoluteValue.abs_apply,
          Pi.single_apply]
        split_ifs
        · simp
        · simp
          positivity
      | succ j =>
        simp only [matrixDef_324, of_apply, cons_val_succ, AbsoluteValue.abs_apply]
        linarith [hC (aux_sym_6674 i) (S j)]
    have aux_sym_6395 := det_le h_step_1308
    simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at aux_sym_6395
    refine aux_sym_6395.trans ?_
    simp only [aux_decl_894, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have h1 : ((k + 1).factorial : ℤ) ≤ (L.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le hk
    have h2 : ((H : ℤ) + 1) ^ (k + 1) ≤ ((H : ℤ) + 1) ^ L :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg H : (0 : ℤ) ≤ H)]) hk
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · obtain ⟨i, j, hij, aux_sym_8036⟩ : ∃ i j, aux_sym_6674 i = aux_sym_6674 j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, aux_sym_8036⟩ := hinj
      exact ⟨i, j, hij, aux_sym_8036⟩
    rw [det_zero_of_row_eq aux_sym_8036 (by funext b; simp [matrixDef_324, hij])]
    simp

private theorem injective_of_det_lem {C' : Fin L → Fin D → ℤ} {k : ℕ} {R : Fin k → Fin L}
    {S : Fin k → Fin D} (h : (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0) :
    Function.Injective R := by
  intro a a' h_step_55599
  by_contra aux_sym_8036
  exact h (det_zero_of_row_eq aux_sym_8036 (by funext b; simp [h_step_55599]))

private theorem aux_exists_lem_300 (C' : Fin L → Fin D → ℤ) :
    ∃ k, matrixDetDef_31 C' k ∧ ¬ matrixDetDef_31 C' (k + 1) := by
  by_contra hcon
  push Not at hcon
  have aux_sym_3246 : ∀ k, matrixDetDef_31 C' k := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, Fin.elim0, by simp⟩
    | succ k ih => exact hcon k ih
  obtain ⟨R, S, h⟩ := aux_sym_3246 (L + 1)
  have := Fintype.card_le_of_injective R (injective_of_det_lem h)
  simp at this

private theorem aux_eq_lem_2907 {k : ℕ} (aux_sym_6674 : Fin (k + 1) → Fin L) (N : Fin (k + 1) → ℤ)
    (x : Fin L → ℤ) :
    ((sumDef_40 aux_sym_6674 N x : ℤ) : ℚ) = sumDef_40 aux_sym_6674 N fun r => (x r : ℚ) := by
  simp [sumDef_40]

private theorem aux_eq_lem_9764 {α : Type*} [CommRing α] {k : ℕ} (aux_sym_6674 : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x y : Fin L → α) :
    sumDef_40 aux_sym_6674 N (fun r => x r - y r) = sumDef_40 aux_sym_6674 N x - sumDef_40 aux_sym_6674 N y := by
  simp only [sumDef_40, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem sum_lem_147 {α : Type*} [CommRing α] {k : ℕ} (aux_sym_6674 : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (A : Fin L → Fin D → α) (t : Fin D → α) :
    sumDef_40 aux_sym_6674 N (fun r => ∑ d, A r d * t d) =
      ∑ d, t d * sumDef_40 aux_sym_6674 N (fun r => A r d) := by
  simp only [sumDef_40, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem aux_eq_lem_15529 {α : Type*} [CommRing α] {k : ℕ} (l : Fin L)
    (R : Fin k → Fin L) (N : Fin (k + 1) → ℤ) (x : Fin L → α) (hx : ∀ a, x (R a) = 0) :
    sumDef_40 (vecCons l R) N x = x l * N 0 := by
  simp [sumDef_40, Fin.sum_univ_succ, hx]

theorem aux_lem_19693 : sumDef_18 := by
  intro L D H C' hC
  obtain ⟨k, ⟨R, S, hM⟩, hmax⟩ := aux_exists_lem_300 C'
  refine ⟨fun l r => (matrixDef_324 C' (vecCons l R) S (Pi.single r 1)).det,
    fun l r => det_le_lem_7 C' hC _ S r, fun v => ?_⟩
  simp only [det_sum_lem]
  have hcol : ∀ l d,
      sumDef_40 (vecCons l R) (matrixDetDef_9 C' (vecCons l R) S) (fun r => C' r d) = 0 := by
    intro l d
    rw [← det_eq_lem_24]
    by_contra aux_sym_8036
    refine hmax ⟨vecCons l R, vecCons d S, ?_⟩
    convert aux_sym_8036 using 2
    ext i j
    cases j using Fin.cases <;> simp [matrixDef_324]
  have h_step_26873 : ∀ l (t : Fin D → ℚ), sumDef_40 (vecCons l R) (matrixDetDef_9 C' (vecCons l R) S)
      (fun r => ∑ d, (C' r d : ℚ) * t d) = 0 := by
    intro l t
    rw [sum_lem_147]
    refine Finset.sum_eq_zero fun d _ => ?_
    have h := congrArg (fun x : ℤ => (x : ℚ)) (hcol l d)
    simp only [aux_eq_lem_2907, Int.cast_zero] at h
    rw [h, mul_zero]
  constructor
  · intro aux_sym_6589
    set B : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun a b => (C' (R a) (S b) : ℚ) with hB
    have h_step_51131 : B.det ≠ 0 := by
      have h := RingHom.map_det (Int.castRingHom ℚ) (Matrix.of fun a b => C' (R a) (S b))
      have aux_sym_5060 : (Int.castRingHom ℚ).mapMatrix (Matrix.of fun a b => C' (R a) (S b)) = B := by
        ext a b
        simp [hB]
      rw [aux_sym_5060] at h
      rw [← h]
      simpa using hM
    set t₀ := B⁻¹ *ᵥ (fun a => (v (R a) : ℚ)) with ht₀
    have hBt : B *ᵥ t₀ = fun a => (v (R a) : ℚ) := by
      rw [ht₀, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h_step_51131), one_mulVec]
    have hsum : ∀ r, ∑ d, (C' r d : ℚ) * (∑ b, if S b = d then t₀ b else 0) =
        ∑ b, (C' r (S b) : ℚ) * t₀ b := by
      intro r
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [mul_ite]
    refine ⟨fun d => ∑ b, if S b = d then t₀ b else 0, fun r => ?_⟩
    rw [hsum]
    have h_step_1129 : ∀ a, (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) (R a) = 0 := by
      intro a
      have h := congrFun hBt a
      simp only [mulVec, dotProduct, hB, of_apply] at h
      simp [← h]
    have hul := aux_eq_lem_15529 r R (matrixDetDef_9 C' (vecCons r R) S)
      (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) h_step_1129
    rw [show (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) =
        fun r' => (v r' : ℚ) - ∑ d, (C' r' d : ℚ) * (∑ b, if S b = d then t₀ b else 0) by
      funext r'; rw [hsum], aux_eq_lem_9764, h_step_26873, ← aux_eq_lem_2907, aux_sym_6589 r] at hul
    have hN : (matrixDetDef_9 C' (vecCons r R) S 0 : ℚ) ≠ 0 := by
      have : matrixDetDef_9 C' (vecCons r R) S 0 = (Matrix.of fun a b => C' (R a) (S b)).det := by
        simp [matrixDetDef_9]
      rw [this]
      exact_mod_cast hM
    have h0 := hul.symm
    simp only [Int.cast_zero, sub_zero] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hN)
  · rintro ⟨t, ht⟩ l
    have h := h_step_26873 l t
    have aux_sym_6589 : (fun r => (v r : ℚ)) = fun r => ∑ d, (C' r d : ℚ) * t d := funext ht
    rw [← aux_sym_6589, ← aux_eq_lem_2907] at h
    exact_mod_cast h

end aux_sym_5167.AuxNs191.AuxNs380
