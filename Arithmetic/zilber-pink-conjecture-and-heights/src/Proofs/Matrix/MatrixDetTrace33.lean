import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetComplex85
import Proofs.General.AuxLeLemmas198
import Proofs.General.AuxLemmas1507
import Proofs.Matrix.MatrixFinsetSumEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.L aux_sym_6671.R Matrix
open aux_sym_9078 (matrixDef_73 aux_sym_7418)
open scoped Kronecker

theorem of_matrix_lem_329 {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : aux_sym_7418 c Q χ) (l : c' ≤ c) : aux_sym_7418 c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))

theorem le_of_matrix_det_lem_20 (aux_sym_6198 : aux_sym_8085) {κ : Type} [Fintype κ] [DecidableEq κ] {R : ℕ} (B : aux_sym_6058 R) (c : Fintype.card κ ≤ R) (Q : Matrix κ κ ℝ)
    (Y P P' : Matrix κ κ ℤ) (χ : κ → ℝ) (ν : ℝ) (e : P * P' = 1) (w : aux_sym_7418 (1 / R) ((matrixDef_73 P)ᵀ * Q * matrixDef_73 P) χ)
    (d : Q.det ≠ 0) (s : (matrixDef_73 Y)ᵀ * Q = Q * matrixDef_73 Y) (h0 : 0 < ν) (t : (matrixDef_73 Y * matrixDef_73 Y).trace ≤ ν) (i j : κ) :
    |((P' * Y * P) i j : ℝ)| ≤ A 1 R * ν :=
  aux_sym_6198 κ R B c Q (matrixDef_73 Y) (matrixDef_73 P) (matrixDef_73 P') (P' * Y * P) χ ν
    (by rw [← eq_of_matrix_lem_87, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one) (by rw [eq_of_matrix_lem_87, eq_of_matrix_lem_87]) w d s h0 t i j

theorem aux_le_lem_8738 {k a a' : ℕ} (h : a ≤ a') : A k a ≤ A k a' := (ack_mono_right 6).iterate k h

theorem aux_mem_lem_991 (h_step_44726 : auxDef_8013) {D : AuxStruct54} {R b : ℕ} (s : aux_sym_2788 D R) (l : A 1 R ≤ b) : ∀ y ∈ D.X, ∃ P, D.aux_sym_22 P (1 / b) y := fun y hy => by
  obtain ⟨P, χ, w⟩ := h_step_44726 D.n R s.1 s.2.1.1 (D.aux_sym_6532 y) (aux_sym_122.aux_lem_24295 hy)
  have a0 : (0 : ℝ) < A 1 R := by exact_mod_cast (lt_of_lt_of_le (by decide) (AuxNs4961.aux_sym_151 (j := 1) s.1))
  exact ⟨P, hy, χ, of_matrix_lem_329 w (one_div_le_one_div_of_le a0 (by exact_mod_cast l))⟩

theorem aux_lem_14299 {D : AuxStruct54} {b₁ b : ℕ} (z : normDef_7 D b₁) (aux_sym_8407 : 1 ≤ b₁) (l : D.n * (b₁ * (1 + b₁) ^ 2) ≤ b) (aux_sym_3389 : 0 < b) :
    D.aux_sym_22 1 (1 / b) D.y₀ := by
  have hy : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := (z.1 _ hy)
  have yb := z.2.1
  have e : ((1 : aux_sym_5527 D.n).1.map (Int.cast : ℤ → ℝ)) = 1 := by simp
  have h_step_33566 : (0 : ℝ) < b := by exact_mod_cast aux_sym_3389
  have lR : (D.n : ℝ) * (b₁ * (1 + b₁) ^ 2) ≤ b := by exact_mod_cast l
  have h_step_41030 : (1 : ℝ) ≤ b₁ := by exact_mod_cast aux_sym_8407
  have K : (b₁ : ℝ) * (1 + ‖D.y₀‖) ^ 2 ≤ b₁ * (1 + b₁) ^ 2 := by gcongr
  have K0 : (0 : ℝ) < b₁ * (1 + ‖D.y₀‖) ^ 2 := by positivity
  refine ⟨hy, fun _ => 1, ?_⟩
  rw [e, transpose_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨(aux_sym_122.aux_lem_24295 hy).1, fun _ => one_pos, fun i j => ?_, fun m => ?_⟩
  · have n1 : (1 : ℝ) ≤ D.n := by exact_mod_cast Fin.pos i
    rw [one_div, inv_mul_le_iff₀ h_step_33566, mul_one]
    have := aux_sym_619 i j
    nlinarith
  · have q0 := aux_sym_7014 m
    have hs : ∑ i, (1 : ℝ) * m i ^ 2 ≤ D.n * ‖m‖ ^ 2 := by
      have : ∀ i, (1 : ℝ) * m i ^ 2 ≤ ‖m‖ ^ 2 := fun i => by
        have := norm_le_pi_norm m i
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (m i), sq_abs (m i)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => this i).trans ?_
      simp [Finset.card_univ, nsmul_eq_mul]
    have aux_sym_1323 : 0 ≤ m ⬝ᵥ D.aux_sym_6532 D.y₀ *ᵥ m := by nlinarith [sq_nonneg ‖m‖]
    rw [one_div, inv_mul_le_iff₀ h_step_33566]
    have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left K n0, mul_le_mul_of_nonneg_left q0 n0, mul_le_mul_of_nonneg_right lR aux_sym_1323,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K n0) aux_sym_1323]


theorem det_ne_zero_lem_36 {n : ℕ} (P : aux_sym_5527 n) : ((P.1.map (Int.cast : ℤ → ℝ))).det ≠ 0 := det_ne_zero_of_right_inverse (aux_eq_lem_10532 (R := ℝ) P).1

theorem aux_lem_1287 (aux_sym_6198 : aux_sym_8085) {D : AuxStruct54} {R b : ℕ} (s : aux_sym_2788 D R) (l : A 1 (2 * R) * (2 * D.n + 1) ≤ b) :
    ∀ P P' y, D.aux_sym_22 P (1 / R) y → D.aux_sym_22 P' (1 / R) y → aux_sym_4990 b (P⁻¹ * P') := fun P P' y ⟨hy, χ, w⟩ ⟨_, χ', w'⟩ => by
  have aux_sym_7296 : aux_sym_6058 (2 * R) := by have := s.1; unfold aux_sym_6058 at this ⊢; omega
  have c2 : Fintype.card (Fin D.n ⊕ Fin D.n) ≤ 2 * R := by
    rw [Fintype.card_sum, Fintype.card_fin]; have := s.2.1.1; omega
  have aux_sym_7579 : (0 : ℝ) < R := by have := s.1; unfold aux_sym_6058 at this; exact_mod_cast (show 0 < R by omega)
  have hc : (0 : ℝ) < 1 / R := by positivity
  have aux_sym_9191 := ((aux_sym_9078.aux_lem_22147 (Fin D.n) (Fin D.n) _ _ _ hc w).2 _ _ w').2
  have h_step_40301 := of_matrix_lem_329 aux_sym_9191 (show (1 : ℝ) / ((2 * R : ℕ) : ℝ) ≤ 1 / R from one_div_le_one_div_of_le aux_sym_7579 (by push_cast; linarith))
  set a := P.1.map (Int.cast : ℤ → ℝ)
  set a' := P'.1.map (Int.cast : ℤ → ℝ)
  set aux_sym_5436 := P⁻¹.1.map (Int.cast : ℤ → ℝ)
  set h_step_42882 := P'⁻¹.1.map (Int.cast : ℤ → ℝ)
  set M := D.aux_sym_6532 y
  have aux_sym_7635 : a * aux_sym_5436 = 1 := (aux_eq_lem_10532 (R := ℝ) P).1
  have aux_sym_4725 : a' * h_step_42882 = 1 := (aux_eq_lem_10532 (R := ℝ) P').1
  have e1 : ∀ X, h_step_42882ᵀ * (a'ᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, aux_sym_4725, transpose_one, Matrix.one_mul]
  have e2 : ∀ X, a * (aux_sym_5436 * X) = X := fun X => by rw [← Matrix.mul_assoc, aux_sym_7635, Matrix.one_mul]
  have aux_sym_7858 : ∀ X, aux_sym_5436ᵀ * (aᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, aux_sym_7635, transpose_one, Matrix.one_mul]
  have aux_sym_755 : ∀ X, a' * (h_step_42882 * X) = X := fun X => by rw [← Matrix.mul_assoc, aux_sym_4725, Matrix.one_mul]
  have hG : (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) = aux_sym_5436 * a' := aux_eq_lem_4990 _ _
  have hH : (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) = h_step_42882 * a := by
    rw [show (P⁻¹ * P')⁻¹ = P'⁻¹ * P by group]; exact aux_eq_lem_4990 _ _
  set G := (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) with h_step_43943
  set H := (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) with h_step_46829
  have aux_sym_10133 : G * H = 1 := (aux_eq_lem_10532 (R := ℝ) (P⁻¹ * P')).1
  have aux_sym_4730 : H * G = 1 := (aux_eq_lem_10532 (R := ℝ) (P⁻¹ * P')).2
  let Y : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ := fromBlocks 0 (P⁻¹ * P').1 (P⁻¹ * P')⁻¹.1 0
  have aux_sym_4655 : matrixDef_73 Y = fromBlocks 0 G H 0 := by
    ext (i | i) (j | j) <;> simp [matrixDef_73, Y, G, H]
  have t1 : matrixDef_73 (1 : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have aux_sym_4684 : (fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a')).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁, det_mul, det_mul, det_transpose, det_mul, det_mul, det_transpose]
    have m0 := (aux_sym_122.aux_lem_24295 hy).det_pos.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (det_ne_zero_lem_36 P) m0) (det_ne_zero_lem_36 P)) (mul_ne_zero (mul_ne_zero (det_ne_zero_lem_36 P') m0) (det_ne_zero_lem_36 P'))
  have sa' : (matrixDef_73 Y)ᵀ * fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') = fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') * matrixDef_73 Y := by
    rw [aux_sym_4655, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [hG, hH]
    simp only [transpose_mul, Matrix.mul_assoc, e1, e2, aux_sym_7858, aux_sym_755]
  have tr : (matrixDef_73 Y * matrixDef_73 Y).trace ≤ ((2 * D.n + 1 : ℕ) : ℝ) := by
    rw [aux_sym_4655, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, aux_sym_10133, aux_sym_4730, fromBlocks_one, trace_one, Fintype.card_sum,
      Fintype.card_fin]
    push_cast; linarith
  have key := le_of_matrix_det_lem_20 aux_sym_6198 aux_sym_7296 c2 _ Y 1 1 (Sum.elim χ χ') _ (mul_one 1)
    (by rw [t1, transpose_one, Matrix.one_mul, Matrix.mul_one]; exact h_step_40301) aux_sym_4684 sa' (by positivity) tr
  have lR : ((A 1 (2 * R) : ℕ) : ℝ) * ((2 * D.n + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast l
  refine fun i j => ⟨?_, ?_⟩
  · have := (key (.inl i) (.inr j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₁₂] at this
    exact_mod_cast this
  · have := (key (.inr i) (.inl j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₂₁] at this
    exact_mod_cast this

section
variable {l m o ι : Type} [Fintype m] [Fintype ι]
theorem le_of_matrix_card_lem_4 {X : Matrix l m ℤ} {Y : Matrix m o ℤ} {a b c : ℕ} (hc : Fintype.card m ≤ c) (u : ∀ i j, |X i j| ≤ a)
    (v : ∀ i j, |Y i j| ≤ b) (i : l) (k : o) : |(X * Y) i k| ≤ (c * (a * b) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((a * b : ℕ) : ℤ) fun j _ => ?_).trans ?_)
  · rw [abs_mul]; push_cast; exact mul_le_mul (u i j) (v j k) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]; push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
theorem trace_le_of_matrix_card_lem {X : Matrix ι ι ℤ} {a c : ℕ} (h : ∀ i j, |X i j| ≤ a) (hc : Fintype.card ι ≤ c) : |X.trace| ≤ (c * a : ℕ) := by
  unfold Matrix.trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a : ℤ) fun j _ => h j j).trans ?_)
  rw [Finset.card_univ, nsmul_eq_mul]; push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
variable [DecidableEq ι]
theorem det_card_le_of_matrix_lem {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) :
    |X.det| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  have := Matrix.det_le (A := X) (abv := AbsoluteValue.abs) (x := (x : ℤ)) fun i j => h i j
  simpa [nsmul_eq_mul] using this
theorem matrix_card_le_lem_9 {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) (h1 : 1 ≤ x) (i j : ι) :
    |X.adjugate i j| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  rw [adjugate_apply]
  refine det_card_le_of_matrix_lem fun k l => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simp; exact_mod_cast h1
    · simp
  · exact h k l
end

theorem aux_le_lem_3210 (aux_sym_6198 : aux_sym_8085) {D : AuxStruct54} {R : ℕ} (s : aux_sym_2788 D R) : ∃ N : ℕ, N ≤ A 17 R ∧
    ∀ (P : aux_sym_5527 D.n) y, D.aux_sym_22 P (1 / R) y → ∀ i j, |(P⁻¹.1 * aux_sym_1872 D.L ℤ * (P.1 ⊗ₖ P.1)) i j| ≤ N := by
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have aux_sym_2847 := s.2.1.2
  have aux_sym_6736 : (1 : ℝ) ≤ R := by have := s.1; unfold aux_sym_6058 at this; exact_mod_cast (show 1 ≤ R by omega)
  have aux_sym_6806 : matrixDef_73 (aux_sym_9261 D.L ℤ) = aux_sym_9261 D.L ℝ := by ext; simp [matrixDef_73, aux_sym_9261]
  have aux_sym_2730 : ∀ X : aux_sym_5046 D.n ℤ, matrixDef_73 (X ⊗ₖ X) = matrixDef_73 X ⊗ₖ matrixDef_73 X := fun X => by ext; simp [matrixDef_73]
  have hc' : ∀ i j k, |D.L.c i j k| ≤ (R : ℤ) := aux_sym_2847
  have hk : ∀ i j, |aux_sym_9261 D.L ℤ i j| ≤ (D.n * (D.n * (R * R)) : ℕ) := fun i j => by
    show |(((D.L.c i * D.L.c j).trace : ℤ) : ℤ)| ≤ _
    exact trace_le_of_matrix_card_lem (fun a b => le_of_matrix_card_lem_4 (c := D.n) (by rw [Fintype.card_fin]) (hc' i) (hc' j) a b) (by rw [Fintype.card_fin])
  set aux_sym_6527 := D.n * (D.n * (R * R)) with h_step_44514
  have h_step_48209 : ∀ i j, |(aux_sym_9261 D.L ℤ ⊗ₖ aux_sym_9261 D.L ℤ) i j| ≤ (aux_sym_6527 * aux_sym_6527 + 1 : ℕ) := fun i j => by
    rw [kroneckerMap_apply, abs_mul]; push_cast
    nlinarith [hk i.1 j.1, hk i.2 j.2, abs_nonneg (aux_sym_9261 D.L ℤ i.1 j.1), abs_nonneg (aux_sym_9261 D.L ℤ i.2 j.2)]
  set eK := (D.n * D.n).factorial * (aux_sym_6527 * aux_sym_6527 + 1) ^ (D.n * D.n) with h_step_10424
  have h_step_38367 : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have hd : |(aux_sym_9261 D.L ℤ ⊗ₖ aux_sym_9261 D.L ℤ).det| ≤ eK := by have := det_card_le_of_matrix_lem h_step_48209; rwa [h_step_38367] at this
  have hK' : ∀ i j, |(aux_sym_9261 D.L ℤ ⊗ₖ aux_sym_9261 D.L ℤ).adjugate i j| ≤ eK := fun i j => by
    have := matrix_card_le_lem_9 h_step_48209 (by omega) i j; rwa [h_step_38367] at this
  have hB : ∀ i j, |aux_sym_1872 D.L ℤ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  have hBt : ∀ i j, |(aux_sym_1872 D.L ℤ)ᵀ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  obtain ⟨d, K', d0, hK, h_step_2288, hKK'⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (aux_sym_9261 D.L ℝ ⊗ₖ aux_sym_9261 D.L ℝ) * matrixDef_73 K' = (d : ℝ) • 1 ∧
      |d| ≤ eK ∧ ∀ i j, |K' i j| ≤ eK :=
    ⟨(aux_sym_9261 D.L ℤ ⊗ₖ aux_sym_9261 D.L ℤ).det, adjugate (aux_sym_9261 D.L ℤ ⊗ₖ aux_sym_9261 D.L ℤ), by
      have : (aux_sym_9261 D.L ℤ).det ≠ 0 := fun e => det_ne_zero_lem_7 (R := ℝ) D.mem (by rw [← aux_sym_6806, matrixDef_73, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← aux_sym_6806, ← aux_sym_2730, ← eq_of_matrix_lem_87, mul_adjugate]
      generalize (aux_sym_9261 D.L ℤ ⊗ₖ aux_sym_9261 D.L ℤ).det = e
      ext a b; simp only [matrixDef_73, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp, hd, hK'⟩
  set e1 := D.n * D.n * (eK * R) with he1
  have h1 : ∀ i j, |(K' * (aux_sym_1872 D.L ℤ)ᵀ) i j| ≤ e1 := le_of_matrix_card_lem_4 (by rw [h_step_38367]) hKK' hBt
  set e2 := D.n * (e1 * aux_sym_6527) with aux_sym_5187
  have h2 : ∀ i j, |(K' * (aux_sym_1872 D.L ℤ)ᵀ * aux_sym_9261 D.L ℤ) i j| ≤ e2 := le_of_matrix_card_lem_4 (by rw [Fintype.card_fin]) h1 hk
  set e := e2 + eK * R with he
  obtain ⟨Ab, hA⟩ : ∃ Ab, Ab = fromBlocks 0 (-(K' * (aux_sym_1872 D.L ℤ)ᵀ * aux_sym_9261 D.L ℤ)) (d • aux_sym_1872 D.L ℤ) 0 := ⟨_, rfl⟩
  have h_step_10671 : ∀ i j, |Ab i j| ≤ e := by
    rw [hA]; rintro (i | i) (j | j)
    · simp
    · rw [fromBlocks_apply₁₂, neg_apply, abs_neg]; exact (h2 i j).trans (Nat.cast_le.2 (Nat.le_add_right _ _))
    · rw [fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, abs_mul]
      refine le_trans ?_ (Nat.cast_le.2 (Nat.le_add_left (eK * R) e2))
      push_cast; exact mul_le_mul h_step_2288 (hB i j) (abs_nonneg _) (Nat.cast_nonneg _)
    · simp
  have h_step_21435 : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) = D.n * D.n + D.n := by
    rw [Fintype.card_sum, h_step_38367, Fintype.card_fin]
  set T := (D.n * D.n + D.n) * ((D.n * D.n + D.n) * (e * e)) with hT
  have h_step_19766 : |(matrixDef_73 Ab * matrixDef_73 Ab).trace| ≤ (T : ℝ) := by
    have t1 := trace_le_of_matrix_card_lem (le_of_matrix_card_lem_4 (c := D.n * D.n + D.n) (le_of_eq h_step_21435) h_step_10671 h_step_10671) (le_of_eq h_step_21435)
    have t2 : (matrixDef_73 Ab * matrixDef_73 Ab).trace = (((Ab * Ab).trace : ℤ) : ℝ) := by
      rw [← eq_of_matrix_lem_87]; simp [matrixDef_73, Matrix.trace]
    rw [t2, ← Int.cast_abs]; exact_mod_cast t1

  have h_step_46287 : A 1 (2 * R ^ 2) * (T + 1) ≤ A 17 R := by
    have n0 : D.n ≤ A 0 R := nR
    have aux_sym_6612 : R ≤ A 0 R := le_rfl
    have aux_sym_1323 : R * R ≤ A 1 R := AuxNs4961.aux_sym_255 B aux_sym_6612 aux_sym_6612
    have aux_sym_1492 : D.n * (R * R) ≤ A 2 R := AuxNs4961.aux_sym_255 B (AuxNs4961.up n0) aux_sym_1323
    have aux_sym_4257 : aux_sym_6527 ≤ A 3 R := AuxNs4961.aux_sym_255 B (AuxNs4961.up n0) aux_sym_1492
    have aux_sym_9620 : aux_sym_6527 * aux_sym_6527 ≤ A 4 R := AuxNs4961.aux_sym_255 B aux_sym_4257 aux_sym_4257
    have aux_sym_4065 : aux_sym_6527 * aux_sym_6527 + 1 ≤ A 5 R := AuxNs4961.ad B aux_sym_9620 (AuxNs4961.aux_sym_2745 B (by decide))
    have aux_sym_521 : D.n * D.n ≤ A 1 R := AuxNs4961.aux_sym_255 B n0 n0
    have aux_sym_3922 : (aux_sym_6527 * aux_sym_6527 + 1) ^ (D.n * D.n) ≤ A 6 R := AuxNs4961.aux_sym_9569 B aux_sym_4065 (AuxNs4961.up aux_sym_521)
    have h_step_35026 : (D.n * D.n).factorial ≤ A 6 R := AuxNs4961.aux_sym_3081 B (AuxNs4961.up aux_sym_521)
    have aux_sym_1366 : eK ≤ A 7 R := AuxNs4961.aux_sym_255 B h_step_35026 aux_sym_3922
    have h_step_5413 : eK * R ≤ A 8 R := AuxNs4961.aux_sym_255 B aux_sym_1366 (AuxNs4961.up aux_sym_6612)
    have h_step_43820 : e1 ≤ A 9 R := AuxNs4961.aux_sym_255 B (AuxNs4961.up aux_sym_521) h_step_5413
    have h_step_5931 : e1 * aux_sym_6527 ≤ A 10 R := AuxNs4961.aux_sym_255 B h_step_43820 (AuxNs4961.up aux_sym_4257)
    have h_step_13209 : e2 ≤ A 11 R := AuxNs4961.aux_sym_255 B (AuxNs4961.up n0) h_step_5931
    have h_step_44721 : e ≤ A 12 R := AuxNs4961.ad B h_step_13209 (AuxNs4961.up h_step_5413)
    have h_step_39118 : e * e ≤ A 13 R := AuxNs4961.aux_sym_255 B h_step_44721 h_step_44721
    have qc : D.n * D.n + D.n ≤ A 2 R := AuxNs4961.ad B aux_sym_521 (AuxNs4961.up n0)
    have h_step_44486 : (D.n * D.n + D.n) * (e * e) ≤ A 14 R := AuxNs4961.aux_sym_255 B (AuxNs4961.up qc) h_step_39118
    have h_step_40028 : T ≤ A 15 R := AuxNs4961.aux_sym_255 B (AuxNs4961.up qc) h_step_44486
    have h_step_33600 : T + 1 ≤ A 16 R := AuxNs4961.ad B h_step_40028 (AuxNs4961.aux_sym_2745 B (by decide))
    have aux_sym_8297 : 2 * R ^ 2 ≤ A 2 R := AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_2745 B (by decide)) (AuxNs4961.aux_sym_9569 B aux_sym_6612 (AuxNs4961.aux_sym_2745 B (by decide)))
    have aux_sym_4055 : A 1 (2 * R ^ 2) ≤ A 3 R := (aux_le_lem_8738 aux_sym_8297).trans_eq AuxNs4961.aux_eq_lem_6854
    exact AuxNs4961.aux_sym_255 B (AuxNs4961.up aux_sym_4055) h_step_33600

  have aux_sym_7990 : aux_sym_6058 (2 * R ^ 2) := by unfold aux_sym_6058 at B ⊢; nlinarith
  have cc : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) ≤ 2 * R ^ 2 := by rw [h_step_21435]; nlinarith [Nat.mul_le_mul nR nR, Nat.le_mul_self R]
  refine ⟨A 1 (2 * R ^ 2) * (T + 1), h_step_46287, ?_⟩
  rintro P y ⟨hy, χ, w⟩ i j
  have aux_sym_6612 : (0 : ℝ) < R := by linarith
  have hc : (0 : ℝ) < 1 / R := by positivity
  have m0 : 0 < min (1 / (R : ℝ)) ((1 / R) ^ 2) := by positivity
  have low : (1 : ℝ) / ((2 * R ^ 2 : ℕ) : ℝ) ≤ min (1 / (R : ℝ)) ((1 / R) ^ 2) := by
    refine le_min (one_div_le_one_div_of_le aux_sym_6612 (by push_cast; nlinarith)) ?_
    rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (pow_pos aux_sym_6612 2) (by push_cast; nlinarith)
  have p := aux_sym_122.aux_sym_4841 hy
  have aux_sym_2416 := ((aux_sym_9078.aux_lem_22147 _ _ _ _ χ hc w).2 _ χ w).1
  have aux_sym_9490 := ((aux_sym_9078.aux_lem_22147 _ _ _ _ _ m0 ((aux_sym_9078.aux_lem_22147 _ Unit _ _ _ (pow_pos hc 2) aux_sym_2416).1 _ m0 (min_le_right _ _))).2 _ χ
    ((aux_sym_9078.aux_lem_22147 _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.aux_sym_6532 y = -((aux_sym_2332 D.L y)ᵀ * aux_sym_9261 D.L ℝ) := by rw [aux_sym_4982 p]; rfl
  have aux_sym_4960 : (D.aux_sym_6532 y)ᵀ = D.aux_sym_6532 y := (aux_sym_122.aux_lem_24295 hy).1
  have a1 : ((d : ℝ) • aux_sym_1872 D.L ℝ)ᵀ * D.aux_sym_6532 y = (D.aux_sym_6532 y ⊗ₖ D.aux_sym_6532 y) * -(matrixDef_73 K' * (aux_sym_1872 D.L ℝ)ᵀ * aux_sym_9261 D.L ℝ) := by
    rw [q, show ∀ X : aux_sym_5046 D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (matrixDef_73 K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (aux_sym_1872 D.L ℝ), ← aux_iff_lem_423.1 (aux_lem_19859 p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (le_of_matrix_det_lem_20 aux_sym_6198 aux_sym_7990 cc (fromBlocks (D.aux_sym_6532 y ⊗ₖ D.aux_sym_6532 y) 0 0 (D.aux_sym_6532 y)) Ab (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ ((T + 1 : ℕ) : ℝ) (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show matrixDef_73 (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (matrixDef_73 P.1 ⊗ₖ matrixDef_73 P.1) 0 0 (matrixDef_73 P.1) by
        ext (a | a) (b | b) <;> simp [matrixDef_73]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, matrixDef_73] using of_matrix_lem_329 aux_sym_9490 low) (by
      have := (aux_sym_122.aux_lem_24295 hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, aux_sym_4960, transpose_transpose] at a2
      rw [show matrixDef_73 Ab = fromBlocks 0 (-(matrixDef_73 K' * (aux_sym_1872 D.L ℝ)ᵀ * aux_sym_9261 D.L ℝ)) ((d : ℝ) • aux_sym_1872 D.L ℝ) 0 by
        rw [hA, ← aux_sym_6806]; ext (a | a) (b | b) <;> simp [matrixDef_73, aux_sym_1872, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (h_step_19766.trans (Nat.cast_le.2 (Nat.le_succ T)))) (.inr i) (.inl j)).trans
    (Nat.cast_mul (A 1 (2 * R ^ 2)) (T + 1)).ge
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this

theorem finset_card_eq_lem_13 {n N : ℕ} : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n × Fin n =>
    Finset.Icc (-(N : ℤ)) N).card = ((2 * N + 1) ^ (n * n)) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Int.card_Icc]
  congr 2; omega
theorem zmod_finset_eq_lem_2 {n M : ℕ} [NeZero M] : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n =>
    (Finset.univ : Finset (ZMod M))).card = (M ^ n) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, ZMod.card, Fintype.card_fin]

theorem aux_le_lem_5310 {n R N M b b₁ : ℕ} (B : aux_sym_6058 R) (nR : n ≤ R) (hN : N ≤ A 17 R) (aux_sym_6506 : M ≤ R) (l : A 22 R * b₁ ≤ b) :
    ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) ≤ b := by
  have n0 : n ≤ A 0 R := nR
  have q0 : 2 * N ≤ A 18 R := AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_2745 B (by decide)) hN
  have aux_sym_1323 : 2 * N + 1 ≤ A 19 R := AuxNs4961.ad B q0 (AuxNs4961.aux_sym_2745 B (by decide))
  have aux_sym_521 : n * n ≤ A 1 R := AuxNs4961.aux_sym_255 B n0 n0
  have aux_sym_1492 : (2 * N + 1) ^ (n * n) ≤ A 20 R := AuxNs4961.aux_sym_9569 B aux_sym_1323 (AuxNs4961.up aux_sym_521)
  have aux_sym_4257 : ((2 * N + 1) ^ (n * n)) ^ n ≤ A 21 R := AuxNs4961.aux_sym_9569 B aux_sym_1492 (AuxNs4961.up n0)
  have aux_sym_7848 : M ^ n ≤ A 1 R := AuxNs4961.aux_sym_9569 B (aux_sym_6506 : M ≤ A 0 R) n0
  have h_step_40084 : (M ^ n) ^ n ≤ A 2 R := AuxNs4961.aux_sym_9569 B aux_sym_7848 (AuxNs4961.up n0)
  have aux_sym_9620 := AuxNs4961.aux_sym_255 B aux_sym_4257 (AuxNs4961.up h_step_40084 : _ ≤ A 21 R)
  calc ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) = ((2 * N + 1) ^ (n * n)) ^ n * (M ^ n) ^ n * b₁ := by ring
    _ ≤ A 22 R * b₁ := Nat.mul_le_mul_right _ aux_sym_9620
    _ ≤ b := l

theorem aux_le_lem_5086 (aux_sym_6198 : aux_sym_8085) {D : AuxStruct54} {R b b₁ : ℕ} (s : aux_sym_2788 D R) (aux_sym_5578 : auxDef_7777 D b₁) (l : A 22 R * b₁ ≤ b) (aux_sym_3389 : 0 < b) :
    ∀ M, 0 < M → M ≤ R → ∃ f : aux_sym_5527 D.n → Fin b,
      ∀ P P' y y', D.aux_sym_22 P (1 / R) y → D.aux_sym_22 P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.aux_sym_5807 M := by
  intro M m0 aux_sym_6506
  haveI : NeZero M := ⟨m0.ne'⟩
  obtain ⟨N, hN, str⟩ := aux_le_lem_3210 aux_sym_6198 s
  obtain ⟨β, hβ⟩ : ∃ β : aux_sym_5527 D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ, β = fun P => P⁻¹.1 * aux_sym_1872 D.L ℤ * (P.1 ⊗ₖ P.1) :=
    ⟨_, rfl⟩
  have hm : ∀ a c, β a = β c → aux_sym_10576 D.L (a * c⁻¹).1 := fun a c e => aux_iff_lem_423.2 (by
    have := congrArg (fun X => a.1 * X * (c⁻¹.1 ⊗ₖ c⁻¹.1)) e
    simp only [hβ, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  obtain ⟨Q, h_step_8187, h_step_21208⟩ : ∃ Q : aux_sym_5527 D.n → aux_sym_5527 D.n, (∀ P, β (Q P) = β P) ∧ ∀ P P', β P = β P' → Q P = Q P' :=
    ⟨fun P => Function.invFun β (β P), fun P => Function.invFun_eq ⟨P, rfl⟩, fun P P' e => by simp only [e]⟩
  have h1 : ∀ P, aux_sym_10576 D.L (matrixDef_73 (Q P * P⁻¹).1) := fun P => aux_lem_29620 (hm _ _ (h_step_8187 P))
  choose Y z aux_sym_7014 aux_sym_619 aux_sym_2634 using fun P => aux_lem_27509 _ _ _ D.mem _ ((h1 P).aux_sym_8060 (aux_eq_lem_10532 _).1 D.mem)
  have aux_sym_6603 := fun P => (aux_sym_2634 P).symm ▸ exp_mem_lem_9 (Y P) (mem_connectedComponentIn (aux_sym_7014 P))
  have h_step_28450 : ∀ P y, D.aux_sym_22 P (1 / R) y → ∀ i j, |β P i j| ≤ N := by rw [hβ]; exact str
  let cl : aux_sym_5527 D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ × (Fin D.n → ℝ) × (Fin D.n → Fin D.n → ZMod M) :=
    fun P => (β P, z P, fun i j => ((P.1 i j : ℤ) : ZMod M))
  have aux_sym_5944 : {z ∈ aux_sym_8060 D.L | aux_sym_2332 D.L z = aux_sym_2332 D.L D.y₀}.Finite := aux_sym_818 D.mem
  let T1 : Finset (Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let aux_sym_6445 : Finset (Fin D.n → Fin D.n → ZMod M) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.univ
  let T := T1 ×ˢ (aux_sym_5944.toFinset ×ˢ aux_sym_6445)
  have mem : ∀ P y, D.aux_sym_22 P (1 / R) y → cl P ∈ T := fun P y h => by
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2
      (abs_le.1 (h_step_28450 P y h i j)), Finset.mem_product.2 ⟨aux_sym_5944.mem_toFinset.2 ⟨aux_sym_7014 P, aux_sym_619 P⟩,
        Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_univ _⟩⟩
  have aux_sym_10075 : T.card ≤ b := by
    have c1 : T1.card = ((2 * N + 1) ^ (D.n * D.n)) ^ D.n := finset_card_eq_lem_13
    have c2 : aux_sym_5944.toFinset.card ≤ b₁ := by rw [← Set.ncard_eq_toFinset_card _ aux_sym_5944]; exact aux_sym_5578
    have aux_sym_10146 : aux_sym_6445.card = (M ^ D.n) ^ D.n := zmod_finset_eq_lem_2
    simp only [T, Finset.card_product, c1, aux_sym_10146]
    exact (Nat.mul_le_mul le_rfl (Nat.mul_le_mul_right _ c2)).trans (aux_le_lem_5310 s.1 s.2.1.1 hN aux_sym_6506 l)
  let f : aux_sym_5527 D.n → Fin b := fun P => if h : cl P ∈ T then Fin.castLE aux_sym_10075 (T.equivFin ⟨cl P, h⟩) else ⟨0, aux_sym_3389⟩
  refine ⟨f, fun P P' y y' hP hP' e => ?_⟩
  have e' : cl P = cl P' := by
    simp only [f, dif_pos (mem P y hP), dif_pos (mem P' y' hP'), Fin.castLE_inj] at e
    exact congrArg Subtype.val (T.equivFin.injective e)
  obtain ⟨e1, e2, aux_sym_7858⟩ : β P = β P' ∧ z P = z P' ∧ (fun i j => ((P.1 i j : ℤ) : ZMod M)) = fun i j => ((P'.1 i j : ℤ) : ZMod M) := by
    simpa only [cl, Prod.mk.injEq] using e'
  have a := hm P' P e1.symm
  have i := (aux_eq_lem_10532 (R := ℝ) (P' * P⁻¹)).1
  have m : aux_sym_7426 ℝ (P' * P⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := aux_mem_lem_1555 (h1 P') (aux_eq_lem_10532 _).1 D.mem (aux_sym_6603 P') (e2 ▸ aux_sym_6603 P)
    rw [h_step_21208 P' P e1.symm] at this
    rwa [mulVec_mulVec, matrixDef_73, ← aux_eq_lem_4990, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have aux_sym_1524 : auxDef_4889 D.L D.y₀ (P' * P⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => aux_mem_lem_1171 (aux_lem_29620 a) i D.mem m h) fun v h =>
      ⟨_, aux_mem_lem_1555 (aux_lem_29620 a) i D.mem m h, by rw [aux_sym_47, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine Subgroup.subset_closure ⟨aux_sym_1524, fun p q => ?_⟩
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun (congrFun aux_sym_7858 p) k)) _

theorem aux_decl_889 {F : ℕ → ℕ} (g : AuxStruct114 F) (h_step_44726 : auxDef_8013) (aux_sym_6198 : aux_sym_8085) (aux_sym_8275 : aux_sym_3416 F) (aux_sym_10243 : auxDef_3535 F) : auxDef_13782 (aux_sym_8270 F) := by
  intro D R b s l
  have sz : normDef_7 D (F R) := aux_sym_10243 D R (F R) s le_rfl
  have aux_sym_5578 : auxDef_7777 D (F R) := aux_sym_8275 D R (F R) s le_rfl
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have aux_sym_9391 : R ≤ F R := J.aux_le_lem_12 g R
  have aux_sym_10729 : aux_sym_6058 (F R) := le_trans B aux_sym_9391
  have h_step_27341 : ∀ k, k ≤ 882 → A k (F R) ≤ b := fun k h => (AuxNs4961.aux_le_lem_6760 g h).trans l
  have aux_sym_3389 : 0 < b := lt_of_lt_of_le (by decide) ((AuxNs4961.aux_sym_2745 aux_sym_10729 (j := 0) (by decide) : 1 ≤ A 0 (F R)).trans (h_step_27341 0 (by decide)))
  refine ⟨aux_mem_lem_991 h_step_44726 s ?_, aux_lem_14299 sz (le_trans (by decide) aux_sym_10729) ?_ aux_sym_3389, aux_lem_1287 aux_sym_6198 s ?_, aux_le_lem_5086 aux_sym_6198 s aux_sym_5578 ?_ aux_sym_3389⟩
  · exact (aux_le_lem_8738 aux_sym_9391).trans (h_step_27341 1 (by decide))
  · have n0 : D.n ≤ A 0 (F R) := nR.trans aux_sym_9391
    have aux_sym_1305 : F R ≤ A 0 (F R) := le_rfl
    have aux_sym_1323 : 1 + F R ≤ A 1 (F R) := AuxNs4961.ad aux_sym_10729 (AuxNs4961.aux_sym_2745 aux_sym_10729 (by decide)) aux_sym_1305
    have aux_sym_1492 : (1 + F R) ^ 2 ≤ A 2 (F R) := AuxNs4961.aux_sym_9569 aux_sym_10729 aux_sym_1323 (AuxNs4961.aux_sym_2745 aux_sym_10729 (by decide))
    have aux_sym_4257 : F R * (1 + F R) ^ 2 ≤ A 3 (F R) := AuxNs4961.aux_sym_255 aux_sym_10729 (AuxNs4961.up aux_sym_1305) aux_sym_1492
    exact (AuxNs4961.aux_sym_255 aux_sym_10729 (AuxNs4961.up n0) aux_sym_4257).trans (h_step_27341 4 (by decide))
  · have q0 : 2 * R ≤ A 1 (F R) := AuxNs4961.aux_sym_255 aux_sym_10729 (AuxNs4961.aux_sym_2745 aux_sym_10729 (by decide)) aux_sym_9391
    have aux_sym_4055 : A 1 (2 * R) ≤ A 2 (F R) := (aux_le_lem_8738 q0).trans_eq AuxNs4961.aux_eq_lem_6854
    have aux_sym_521 : 2 * D.n + 1 ≤ A 2 (F R) := AuxNs4961.ad aux_sym_10729 (AuxNs4961.aux_sym_255 aux_sym_10729 (AuxNs4961.aux_sym_2745 aux_sym_10729 (by decide)) (nR.trans aux_sym_9391)) (AuxNs4961.aux_sym_2745 aux_sym_10729 (by decide))
    exact (AuxNs4961.aux_sym_255 aux_sym_10729 aux_sym_4055 aux_sym_521).trans (h_step_27341 3 (by decide))
  · exact (AuxNs4961.aux_sym_255 aux_sym_10729 (aux_le_lem_8738 aux_sym_9391 : A 22 R ≤ A 22 (F R)) (AuxNs4961.aux_sym_151 le_rfl : F R ≤ A 22 (F R))).trans (h_step_27341 23 (by decide))

end aux_sym_4729.aux_sym_3388
