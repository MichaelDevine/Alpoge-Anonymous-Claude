import Proofs.Matrix.MatrixTraceSubmoduleEq17

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.AuxNs5557
open Matrix aux_sym_2832 aux_sym_2832.aux_sym_2594 aux_sym_9078

theorem aux_lt_lem_751 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ m : ι → ℤ, ∀ l, (N : ℚ) * t l = m l := by
  refine ⟨∏ l, (t l).den, Finset.prod_pos fun l _ => (t l).den_pos,
    fun l => (∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)) * (t l).num, fun l => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun l => (t l).den) (Finset.mem_univ l)]
  have hb := Rat.mul_den_eq_num (t l)
  push_cast
  linear_combination (∏ l' ∈ Finset.univ.erase l, ((t l').den : ℚ)) * hb

def finsetProdDef_18 {m : ℕ} (D : Fin m → ℕ) (l : Fin m) : ℕ := ∏ l' ∈ Finset.univ.erase l, D l'

theorem prod_eq_lem_33 {m : ℕ} (D : Fin m → ℕ) (l : Fin m) : D l * finsetProdDef_18 D l = ∏ l', D l' :=
  Finset.mul_prod_erase Finset.univ D (Finset.mem_univ l)

theorem aux_le_lem_1837 {m X : ℕ} (D : Fin m → ℕ) (h : ∀ l, D l ≤ X) (l : Fin m) : finsetProdDef_18 D l ≤ (X + 2) ^ m := by
  calc finsetProdDef_18 D l ≤ X ^ (Finset.univ.erase l).card := Finset.prod_le_pow_card _ _ _ fun l' _ => h l'
    _ ≤ (X + 2) ^ (Finset.univ.erase l).card := Nat.pow_le_pow_left (by omega) _
    _ ≤ (X + 2) ^ m := Nat.pow_le_pow_right (by omega) (Finset.card_erase_le.trans (by simp))

def matrixSumDef_10 {g r m : ℕ} (ψ : Fin m → AuxNs196 g ℤ) (D : Fin m → ℕ) (b : Fin (m * r) → ℤ) (i : aux_sym_6975 g) :
    Matrix (aux_sym_6975 g) (Fin r) ℤ :=
  Matrix.of fun k j => ∑ p : Fin (m * r), if p.modNat = j then b p * (finsetProdDef_18 D p.divNat : ℤ) * ψ p.divNat i k else 0

def matrixSumDef {R : Type} [CommRing R] {g r m : ℕ} (ψ : Fin m → AuxNs196 g ℤ) (D : Fin m → ℕ) (b : Fin (m * r) → ℤ)
    (w : Matrix (aux_sym_6975 g) (Fin r) R) (i : aux_sym_6975 g) : R :=
  ∑ p : Fin (m * r), ((b p * (finsetProdDef_18 D p.divNat : ℤ) : ℤ) : R) * ∑ k, (ψ p.divNat i k : R) * w k p.modNat

theorem sum_eq_of_matrix_lem_63 {R : Type} [CommRing R] {g r m : ℕ} (ψ : Fin m → AuxNs196 g ℤ) (D : Fin m → ℕ)
    (b : Fin (m * r) → ℤ) (w : Matrix (aux_sym_6975 g) (Fin r) R) (i : aux_sym_6975 g) :
    ∑ k, ∑ j, ((matrixSumDef_10 ψ D b i k j : ℤ) : R) * w k j = matrixSumDef ψ D b w i := by
  simp only [matrixSumDef_10, matrixSumDef, Matrix.of_apply, Int.cast_sum, Finset.sum_mul, Finset.mul_sum]
  calc ∑ k, ∑ j, ∑ p : Fin (m * r),
        ((if p.modNat = j then b p * (finsetProdDef_18 D p.divNat : ℤ) * ψ p.divNat i k else 0 : ℤ) : R) * w k j
      = ∑ k, ∑ p : Fin (m * r), ∑ j,
        ((if p.modNat = j then b p * (finsetProdDef_18 D p.divNat : ℤ) * ψ p.divNat i k else 0 : ℤ) : R) * w k j :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ p : Fin (m * r), ((b p * (finsetProdDef_18 D p.divNat : ℤ) : ℤ) : R) * ((ψ p.divNat i k : R) * w k p.modNat) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by
          rw [Finset.sum_eq_single p.modNat (fun j _ hj => by rw [if_neg (Ne.symm hj)]; simp) (by simp), if_pos rfl]
          push_cast; ring
    _ = _ := Finset.sum_comm

theorem eq_of_matrix_lem_395 {R : Type} [CommRing R] {g r m : ℕ} (ψ : Fin m → AuxNs196 g ℤ) (D : Fin m → ℕ)
    (b b' : Fin (m * r) → ℤ) (w : Matrix (aux_sym_6975 g) (Fin r) R) (i : aux_sym_6975 g) :
    matrixSumDef ψ D (b + b') w i = matrixSumDef ψ D b w i + matrixSumDef ψ D b' w i := by
  simp only [matrixSumDef, Pi.add_apply, add_mul, Int.cast_add, Finset.sum_add_distrib]

theorem eq_of_matrix_lem_536 {R : Type} [CommRing R] {g r m : ℕ} (ψ : Fin m → AuxNs196 g ℤ) (D : Fin m → ℕ) (c : ℤ)
    (b : Fin (m * r) → ℤ) (w : Matrix (aux_sym_6975 g) (Fin r) R) (i : aux_sym_6975 g) :
    matrixSumDef ψ D (c • b) w i = (c : R) * matrixSumDef ψ D b w i := by
  simp only [matrixSumDef, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem sum_eq_of_matrix_lem_9 {g r m : ℕ} (ψ : Fin m → AuxNs196 g ℤ) (D : Fin m → ℕ) (b : Fin (m * r) → ℤ) (a : AuxNs196 g ℚ)
    (hc : ∀ l, a * aux_sym_345 (ψ l) = aux_sym_345 (ψ l) * a) (w : Matrix (aux_sym_6975 g) (Fin r) ℚ) (i : aux_sym_6975 g) :
    matrixSumDef ψ D b (a * w) i = ∑ i', a i i' * matrixSumDef ψ D b w i' := by
  have step : ∀ l (j : Fin r), ∑ k, (ψ l i k : ℚ) * (a * w) k j = ∑ i', a i i' * ∑ k, (ψ l i' k : ℚ) * w k j := by
    intro l j
    have := congrFun (congrFun (show aux_sym_345 (ψ l) * (a * w) = a * (aux_sym_345 (ψ l) * w) by
      rw [← Matrix.mul_assoc, ← hc l, Matrix.mul_assoc]) i) j
    simpa [Matrix.mul_apply, aux_sym_345] using this
  simp only [matrixSumDef, step]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring

theorem prod_eq_lem_46 {g r m : ℕ} (ψ : Fin m → AuxNs196 g ℤ) (D : Fin m → ℕ) (hD : ∀ l, 0 < D l)
    (b : Fin (m * r) → ℤ) (v : aux_sym_2832.aux_sym_8656 g r ℝ) (i : aux_sym_6975 g) :
    matrixSumDef ψ D b v i = ((∏ l, D l : ℕ) : ℝ) *
      ((of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (aux_sym_345 (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ *ᵥ
        fun j => (b j : ℝ)) i := by
  simp only [matrixSumDef, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    toR, aux_sym_345, Matrix.map_apply, Rat.cast_intCast]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h_step_13365 : (D p.divNat : ℝ) ≠ 0 := by exact_mod_cast (hD _).ne'
  rw [← prod_eq_lem_33 D p.divNat]
  push_cast
  field_simp

theorem sum_eq_lem_267 {M : Type} [AddCommMonoid M] {m r : ℕ} (F : Fin m → Fin r → M) :
    ∑ p : Fin (m * r), F p.divNat p.modNat = ∑ l, ∑ j, F l j := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv.symm]
  rfl

theorem sum_prod_eq_of_matrix_lem_4 {R : Type} [Field R] [CharZero R] {g r m : ℕ} (ψ : Fin m → AuxNs196 g ℤ) (D : Fin m → ℕ)
    (φ : Fin r → AuxNs196 g ℚ) (t : Fin r → Fin m → ℚ) (h_step_3547 : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ))
    (N : ℕ) (n : Fin (m * r) → ℤ) (hn : ∀ p : Fin (m * r), (N : ℚ) * (t p.modNat p.divNat * D p.divNat) = n p)
    (w : Matrix (aux_sym_6975 g) (Fin r) R) (i : aux_sym_6975 g) :
    matrixSumDef ψ D n w i = (N : R) * ((∏ l, D l : ℕ) : R) * ∑ j, ∑ k, ((φ j i k : ℚ) : R) * w k j := by
  have hn' : ∀ p : Fin (m * r), ((n p : ℤ) : R) = (N : R) * ((t p.modNat p.divNat : ℚ) : R) * (D p.divNat : R) :=
    fun p => by
      have := congrArg (Rat.cast : ℚ → R) (hn p)
      push_cast at this
      rw [← this]; ring
  simp only [matrixSumDef, Int.cast_mul, hn', h_step_3547, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  refine (sum_eq_lem_267 (fun l j => (N : R) * ((t j l : ℚ) : R) * (D l : R) * (((finsetProdDef_18 D l : ℕ) : ℤ) : R) *
    ∑ k, (ψ l i k : R) * w k j)).trans ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← prod_eq_lem_33 D l]
  push_cast
  ring

theorem aux_le_lem_6086 {g r m X : ℕ} (ψ : Fin m → AuxNs196 g ℤ) (D : Fin m → ℕ) (b : Fin (m * r) → ℤ) (i : aux_sym_6975 g)
    (hb : ∀ p, |b p| ≤ X) (hψ : ∀ l i k, |ψ l i k| ≤ X) (hD : ∀ l, D l ≤ X) (k : aux_sym_6975 g) (j : Fin r) :
    |matrixSumDef_10 ψ D b i k j| ≤ ((m * r : ℕ) : ℤ) * ((X : ℤ) * ((X : ℤ) + 2) ^ m * X) := by
  simp only [matrixSumDef_10, Matrix.of_apply]
  have hPe : ∀ l, ((finsetProdDef_18 D l : ℕ) : ℤ) ≤ ((X : ℤ) + 2) ^ m := fun l => by exact_mod_cast aux_le_lem_1837 D hD l
  calc |∑ p : Fin (m * r), (if p.modNat = j then b p * (finsetProdDef_18 D p.divNat : ℤ) * ψ p.divNat i k else 0)|
      ≤ ∑ p : Fin (m * r), |(if p.modNat = j then b p * (finsetProdDef_18 D p.divNat : ℤ) * ψ p.divNat i k else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin (m * r), (X : ℤ) * ((X : ℤ) + 2) ^ m * X := Finset.sum_le_sum fun p _ => by
        split_ifs
        · rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (finsetProdDef_18 D p.divNat : ℤ) by positivity)]
          exact mul_le_mul (mul_le_mul (hb p) (hPe _) (by positivity) (by positivity)) (hψ _ _ _) (abs_nonneg _)
            (by positivity)
        · simp only [abs_zero]; positivity
    _ = _ := by simp

theorem aux_lem_33133 (R X M : ℕ) (hM : 1 ≤ M) : R * (X * (M * X)) + X + 1 + 2 ≤ (X + 2) ^ (R + 3 + 2) * M := by
  have h1 := aux_lem_194 (R + 3) X
  have h2 : X * X ≤ (X + 2) ^ 2 := by nlinarith
  have h3 : X + 3 ≤ 3 * (X + 2) ^ 2 := by nlinarith
  have h_step_21241 : M * (X * X) ≤ M * (X + 2) ^ 2 := Nat.mul_le_mul_left M h2
  have h7 : X * (M * X) ≤ (X + 2) ^ 2 * M := by nlinarith
  have h5 : R * (X * (M * X)) ≤ R * ((X + 2) ^ 2 * M) := Nat.mul_le_mul_left R h7
  have aux_sym_10106 : 3 * (X + 2) ^ 2 ≤ 3 * (X + 2) ^ 2 * M := Nat.le_mul_of_pos_right _ hM
  have h4 : R * (X * (M * X)) + X + 1 + 2 ≤ (R + 3) * (X + 2) ^ 2 * M := by nlinarith
  calc _ ≤ _ := h4
    _ ≤ (X + 2) ^ (R + 3) * (X + 2) ^ 2 * M := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) le_rfl
    _ = _ := by rw [← pow_add]
