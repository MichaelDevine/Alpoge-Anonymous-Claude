import Proofs.NumberField.NumberFieldMatrixLinearMapEq10
import Proofs.Matrix.MatrixTraceSubmodule20
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078
open aux_sym_2832.aux_sym_2594 (aux_sym_2926 Ext)
open aux_sym_2832.aux_sym_6390 (aux_sym_4484 aux_sym_10749 matrixLinearMapDef_14 aux_sym_1352 aux_decl_329 AuxNs2290 aux_sym_4033)
variable {g r : ℕ}

section aux_sym_10448
variable {k m n : Type} {X Y : ℕ} {α β : Matrix m n ℚ}
theorem aux_sym_8780 : aux_sym_10453 X α ↔ ∃ D : ℕ, 0 < D ∧ D ≤ X ∧ aux_sym_4484 X ((D : ℚ) • α) :=
  ⟨fun ⟨D, A, a, b, c, d⟩ => ⟨D, a, b, A, c, d⟩, fun ⟨D, a, b, A, c, d⟩ => ⟨D, A, a, b, c, d⟩⟩
theorem aux_sym_10453.mono (h : aux_sym_10453 X α) (hX : X ≤ Y) : aux_sym_10453 Y α :=
  let ⟨D, a, b, c⟩ := aux_sym_8780.1 h; aux_sym_8780.2 ⟨D, a, b.trans hX, c.mono hX⟩
theorem aux_sym_10453.aux_sym_233 (h : aux_sym_10453 X α) : 0 < X := let ⟨_, a, b, _⟩ := aux_sym_8780.1 h; a.trans_le b
theorem aux_lem_22503 (h : aux_sym_4484 X α) (hX : 0 < X) : aux_sym_10453 X α := aux_sym_8780.2 ⟨1, one_pos, hX, by simpa using h⟩
def F (c X : ℕ) : ℕ := (c + 2) * (X * X)
theorem aux_lem_13396 (c : ℕ) {f : ℕ → ℕ} (h : aux_sym_6390.Poly f) : aux_sym_6390.Poly fun N => F c (f N) := (aux_sym_6390.Poly.const _).mul (h.mul h)
theorem aux_sym_10656 (c X : ℕ) : X ≤ F c X := (Nat.le_mul_self X).trans (Nat.le_mul_of_pos_left _ (by omega))
theorem aux_sym_10453.up (c : ℕ) (h : aux_sym_10453 X α) : aux_sym_10453 (F c X) α := h.mono (aux_sym_10656 c X)
theorem aux_sym_10453.mul [Fintype m] {c : ℕ} (hc : Fintype.card m ≤ c + 2) {α : Matrix k m ℚ} (h : aux_sym_10453 X α) (h' : aux_sym_10453 X β) :
    aux_sym_10453 (F c X) (α * β) := by
  obtain ⟨D, a, b, e⟩ := aux_sym_8780.1 h
  obtain ⟨D', a', b', e'⟩ := aux_sym_8780.1 h'
  refine aux_sym_8780.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := (e.mul e').mono (Nat.mul_le_mul_right _ hc)
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Nat.cast_mul] at this
theorem aux_sym_10453.aux_sym_191 (h : aux_sym_10453 X α) : aux_sym_10453 X (-α) := let ⟨D, a, b, c⟩ := aux_sym_8780.1 h; aux_sym_8780.2 ⟨D, a, b, smul_neg (D : ℚ) α ▸ c.aux_sym_191⟩
theorem aux_sym_10453.aux_sym_79 (h : aux_sym_10453 X α) : aux_sym_10453 X αᵀ := let ⟨D, a, b, c⟩ := aux_sym_8780.1 h; aux_sym_8780.2 ⟨D, a, b, c.aux_sym_79⟩
theorem aux_sym_10453.add (c : ℕ) (h : aux_sym_10453 X α) (h' : aux_sym_10453 X β) : aux_sym_10453 (F c X) (α + β) := by
  obtain ⟨D, a, b, e⟩ := aux_sym_8780.1 h
  obtain ⟨D', a', b', e'⟩ := aux_sym_8780.1 h'
  refine aux_sym_8780.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := ((e.smul D').add (e'.smul D)).mono (Y := F c X) ((Nat.add_le_add (Nat.mul_le_mul_right _ b')
    (Nat.mul_le_mul_right _ b)).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega)))
  rwa [smul_smul, smul_smul, mul_comm (D' : ℚ), ← smul_add, ← Nat.cast_mul] at this
theorem aux_sym_10453.aux_sym_60 (c : ℕ) (h : aux_sym_10453 X α) (h' : aux_sym_10453 X β) : aux_sym_10453 (F c X) (α - β) := sub_eq_add_neg α β ▸ h.add c h'.aux_sym_191
end aux_sym_10448

theorem aux_lem_19981 {g₀ : ℕ} (f : Fin g₀ → Fin g) : aux_sym_4484 1 (aux_decl_62 ℚ f) := aux_sym_6390.matrix_lem_126.sub' _ _
def aux_sym_1112 (a b c d : ℚ) : AuxNs196 1 ℚ := fromBlocks (of fun _ _ => a) (of fun _ _ => b) (of fun _ _ => c) (of fun _ _ => d)
theorem aux_eq_lem_13691 : J (Fin 1) ℚ = aux_sym_1112 0 (-1) 1 0 := by ext (x | x) (y | y) <;> simp [aux_sym_1112, J, Subsingleton.elim x y]
theorem aux_eq_lem_14363 : (1 : AuxNs196 1 ℚ) = aux_sym_1112 1 0 0 1 := by
  ext (x | x) (y | y) <;> obtain rfl := Subsingleton.elim x y <;> simp [aux_sym_1112]
theorem aux_lem_23495 (a b c d a' b' c' d' : ℚ) : aux_sym_1112 a b c d * aux_sym_1112 a' b' c' d' =
    aux_sym_1112 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext (x | x) (y | y) <;> simp [aux_sym_1112, Matrix.mul_apply]
theorem aux_eq_lem_1811 (a b c d : ℚ) : (aux_sym_1112 a b c d)ᵀ = aux_sym_1112 a c b d := by ext (x | x) (y | y) <;> rfl
theorem aux_eq_lem_9318 (t a b c d : ℚ) : t • aux_sym_1112 a b c d = aux_sym_1112 (t * a) (t * b) (t * c) (t * d) := by ext (x | x) (y | y) <;> rfl
theorem aux_eq_lem_405 (a b c d a' b' c' d' : ℚ) : aux_sym_1112 a b c d - aux_sym_1112 a' b' c' d' = aux_sym_1112 (a - a') (b - b') (c - c') (d - d') := by
  ext (x | x) (y | y) <;> rfl
theorem aux_lem_23475 {X D : ℕ} (h : 0 < D) (h' : D ≤ X) {a b c d : ℚ}
    (H : ∀ x ∈ [a, b, c, d], ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = D * x) : aux_sym_10453 X (aux_sym_1112 a b c d) :=
  aux_sym_8780.2 ⟨D, h, h', aux_sym_6390.iff_of_matrix_lem_27.2 (by rintro (i | i) (j | j) <;> exact H _ (by simp [aux_sym_1112]))⟩

theorem aux_lem_14215 {η : AuxNs196 g ℚ} (h1 : η * η = η) (h2 : ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η) (i : Fin g)
    (ha : η (.inl i) (.inl i) ≠ 0) {X : ℕ} (hX : aux_sym_10453 X η) : ∃ β β' : AuxNs196 g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
      β' * β = 1 ∧ aux_sym_10453 ((F (g + g))^[6] X) β ∧ aux_sym_10453 ((F (g + g))^[6] X) β' ∧
      β * η * β' * aux_decl_62 ℚ (fun _ : Fin 1 => i) = aux_decl_62 ℚ (fun _ : Fin 1 => i) ∧
      ∀ (j : Fin g) (t : ℚ), j ≠ i → η * aux_decl_62 ℚ (fun _ : Fin 1 => j) = t • aux_decl_62 ℚ (fun _ : Fin 1 => j) →
        β' * aux_decl_62 ℚ (fun _ : Fin 1 => j) = aux_decl_62 ℚ fun _ : Fin 1 => j := by
  have aux_sym_7635 := aux_eq_lem_5963 (R := ℚ) (f := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  have aux_sym_4725 := aux_eq_lem_4331 (R := ℚ) (fun _ : Fin 1 => i)
  have aux_sym_5959 := aux_eq_lem_11360 (R := ℚ) (fun _ : Fin 1 => i)
  have aux_sym_6145 := fun (j : Fin g) (h : j ≠ i) => aux_eq_zero_lem_962 (R := ℚ) (f := fun _ : Fin 1 => i) (h := fun _ : Fin 1 => j)
    fun _ _ => h.symm
  have aux_sym_8537 : (aux_decl_62 ℚ fun _ : Fin 1 => i)ᵀ * (η * aux_decl_62 ℚ fun _ : Fin 1 => i) = η (.inl i) (.inl i) • 1 := by
    rw [eq_of_matrix_lem_68, eq_of_matrix_lem_60]
    have a1 := congrFun₂ h2 (.inl i) (.inl i)
    have a2 := congrFun₂ h2 (.inr i) (.inr i)
    have a3 := congrFun₂ h2 (.inl i) (.inr i)
    simp [Matrix.mul_apply, J, Matrix.one_apply] at a1 a2 a3
    ext (x | x) (y | y) <;> simp [Subsingleton.elim x y] <;> linarith
  have s0 := aux_lem_22503 ((aux_lem_19981 fun _ : Fin 1 => i).mono hX.aux_sym_233) hX.aux_sym_233
  have s1 := aux_lem_22503 ((aux_sym_6390.matrix_lem_126 (n := aux_sym_6975 g)).mono hX.aux_sym_233) hX.aux_sym_233
  obtain ⟨D, d1, d2, d3⟩ := aux_sym_8780.1 hX
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_6390.iff_of_matrix_lem_27.1 d3 (.inl i) (.inl i)
  rw [Matrix.smul_apply, smul_eq_mul] at aux_sym_619
  generalize η (.inl i) (.inl i) = a at ha aux_sym_8537 aux_sym_619
  generalize (aux_decl_62 ℚ fun _ : Fin 1 => i) = ι at *
  have z0 : z ≠ 0 := fun e => mul_ne_zero (Nat.cast_ne_zero.2 d1.ne') ha (by rw [← aux_sym_619, e, Int.cast_zero])
  have aux_sym_2634 : ((z.sign * D : ℤ) : ℚ) = z.natAbs * a⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ ha, Int.cast_mul, Int.cast_natCast, mul_assoc, ← aux_sym_619, Nat.cast_natAbs]
    exact_mod_cast Int.sign_mul_self_eq_abs z
  have aux_sym_6603 : |z.sign * D| ≤ X := by rw [abs_mul, Int.abs_sign_of_ne_zero z0]; simpa using d2
  have hm : ∀ x ∈ [0, 1, -1, a⁻¹, -a⁻¹], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = z.natAbs * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨|z|, by simpa using aux_sym_7014, by simp⟩, ⟨-|z|, by simpa using aux_sym_7014, by simp⟩, ⟨_, aux_sym_6603, aux_sym_2634⟩,
      ⟨-_, (abs_neg _).trans_le aux_sym_6603, by rw [Int.cast_neg, aux_sym_2634, mul_neg]⟩, by simp⟩
  have hn : ∀ x ∈ [0, 1, -1, a, -a], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = D * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨D, by simpa using d2, by simp⟩, ⟨-D, by simpa using d2, by simp⟩, ⟨_, aux_sym_7014, aux_sym_619⟩,
      ⟨-_, (abs_neg _).trans_le aux_sym_7014, by rw [Int.cast_neg, aux_sym_619, mul_neg]⟩, by simp⟩
  have h_step_14060 : z.natAbs ≤ X := by rw [Int.abs_eq_natAbs] at aux_sym_7014; exact_mod_cast aux_sym_7014
  obtain ⟨m, m', n, n', aux_sym_10448, aux_sym_8008, aux_sym_7584, h_step_37862, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197⟩ : ∃ m m' n n' : AuxNs196 1 ℚ, aux_sym_10453 X m ∧ aux_sym_10453 X m' ∧ aux_sym_10453 X n ∧ aux_sym_10453 X n' ∧
      mᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m' ∧ m'ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m ∧ a • m = n ∧ a • m' = n' ∧ m' * n = 1 ∧
      (1 - n') * (1 - n) = 1 := by
    refine ⟨aux_sym_1112 0 (-a⁻¹) 1 1, aux_sym_1112 1 a⁻¹ (-1) 0, aux_sym_1112 0 (-1) a a, aux_sym_1112 a 1 (-a) 0,
      aux_lem_23475 (Int.natAbs_pos.2 z0) h_step_14060 fun x hx => hm x (by grind), aux_lem_23475 (Int.natAbs_pos.2 z0) h_step_14060 fun x hx => hm x (by grind),
      aux_lem_23475 d1 d2 fun x hx => hn x (by grind), aux_lem_23475 d1 d2 fun x hx => hn x (by grind), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [aux_eq_lem_13691, aux_eq_lem_14363, aux_lem_23495, aux_eq_lem_1811, aux_eq_lem_9318, aux_eq_lem_405] <;> congr 1 <;> simp [ha]
  have s2 := aux_lem_22503 ((aux_sym_6390.matrix_lem_126 (n := aux_sym_6975 1)).mono hX.aux_sym_233) hX.aux_sym_233
  have c1 : Fintype.card (aux_sym_6975 g) ≤ g + g + 2 := by simp
  have c2 : Fintype.card (aux_sym_6975 1) ≤ g + g + 2 := by simp
  have h3 : ∀ M : Matrix (aux_sym_6975 g) (aux_sym_6975 1) ℚ, η * (η * M) = η * M := fun M => by rw [← Matrix.mul_assoc, h1]
  obtain ⟨w, hw⟩ : ∃ w, w = η * ι * m - ι := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = m' * (ιᵀ * η) - ιᵀ := ⟨_, rfl⟩
  have aux_sym_2220 : aux_sym_10453 _ w := hw ▸ ((hX.mul c1 s0).mul c2 (aux_sym_10448.up _)).aux_sym_60 (g + g) ((s0.up _).up _)
  have h_step_14492 : aux_sym_10453 _ w' := hw' ▸ ((aux_sym_8008.up _).mul c2 (s0.aux_sym_79.mul c1 hX)).aux_sym_60 (g + g) ((s0.aux_sym_79.up _).up _)
  have aux_sym_6682 : ∀ n : AuxNs196 1 ℚ, aux_sym_10453 X n → aux_sym_10453 ((F (g + g))^[6] X) (1 - w * ((1 - n) * w')) := fun n h =>
    (((((s1.up _).up _).up _).up _).up _).aux_sym_60 _ ((aux_sym_2220.up _).mul c2 ((((s2.aux_sym_60 _ h).up _).up _).mul c2 h_step_14492))
  have a1 : wᵀ * J (Fin g) ℚ = J (Fin 1) ℚ * w' := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h2,
      ← Matrix.mul_assoc ιᵀ, aux_sym_5959, Matrix.mul_assoc, ← Matrix.mul_assoc mᵀ, e1, Matrix.mul_sub, Matrix.mul_assoc]
  have a2 : w'ᵀ * J (Fin 1) ℚ = J (Fin g) ℚ * w := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, transpose_transpose, Matrix.sub_mul, Matrix.mul_assoc, e2,
      Matrix.mul_assoc, ← Matrix.mul_assoc ι, ← aux_sym_4725, Matrix.mul_assoc, ← Matrix.mul_assoc ηᵀ, h2, Matrix.mul_sub,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have a3 : (1 - n')ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * (1 - n) := by
    rw [← aux_sym_7858, ← aux_sym_755, transpose_sub, transpose_smul, sub_mul, smul_mul_assoc, e2, mul_sub, mul_smul_comm]; simp
  have aux_sym_6438 : w' * (η * ι * m) = 1 - n := by
    rw [hw', ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc m', Matrix.mul_assoc ιᵀ, h3, aux_sym_8537, sub_mul, mul_assoc,
      smul_one_mul, aux_sym_7858, aux_sym_6595]
  have aux_sym_6135 : w' * ι = n' - 1 := by
    rw [hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, aux_sym_8537, aux_sym_7635, mul_smul_comm, mul_one, aux_sym_755]
  have aux_sym_1912 : w' * w = (1 - n) + (1 - n') := by rw [hw, Matrix.mul_sub, aux_sym_6438, aux_sym_6135]; abel
  have h_step_33036 := mul_eq_one_comm.1 aux_sym_8197
  have aux_sym_7573 := aux_sym_6682 _ h_step_37862
  have h_step_23343 := aux_sym_6682 _ aux_sym_7584
  generalize 1 - n = c' at *
  generalize 1 - n' = c at *
  have aux_sym_8407 : (1 - w * (c' * w')) * (1 - w * (c * w')) = 1 := by
    have : w * (c' * w') * (w * (c * w')) = w * ((c' * ((w' * w) * c)) * w') := by simp only [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, mul_sub, this, aux_sym_1912, add_mul, h_step_33036, mul_add, ← mul_assoc, h_step_33036, Matrix.add_mul, Matrix.mul_add]
    simp
  have aux_sym_6691 : (1 - w * (c * w')) * (η * ι * m) = ι := by
    rw [Matrix.sub_mul, Matrix.mul_assoc w, Matrix.mul_assoc c, aux_sym_6438, aux_sym_8197, hw]; simp
  refine ⟨1 - w * (c * w'), 1 - w * (c' * w'), ?_, aux_sym_8407, ?_, ?_, ?_, fun j t hj h => ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, a1, Matrix.mul_assoc, ← Matrix.mul_assoc cᵀ, a3,
      Matrix.mul_assoc, ← Matrix.mul_assoc w'ᵀ, a2, mul_sub, Matrix.mul_assoc]
    simp
  · exact aux_sym_7573
  · exact h_step_23343
  · have : (1 - w * (c' * w')) * ι = η * ι * m := by
      conv_lhs => rw [← aux_sym_6691, ← Matrix.mul_assoc, aux_sym_8407, Matrix.one_mul]
    rw [Matrix.mul_assoc, this, Matrix.mul_assoc, Matrix.mul_assoc η ι, h3, ← Matrix.mul_assoc η ι, aux_sym_6691]
  · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h,
      Matrix.mul_smul, aux_sym_6145 j hj]
    simp

theorem aux_lem_20784 : auxDef_11408 := fun g => by
  have c1 : Fintype.card (aux_sym_6975 g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, aux_sym_6390.Poly f ∧ ∀ (X : ℕ) (ε : AuxNs196 g ℚ), aux_sym_10453 X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, aux_sym_10453 (f X) α ∧ aux_sym_10453 (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * aux_decl_62 ℚ (fun _ : Fin 1 => j) = t • aux_decl_62 ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, aux_sym_6390.Poly.aux_decl_6, fun X ε a b c => ⟨1, one_mem _, ε, aux_lem_22503 (aux_sym_6390.matrix_lem_126.mono a.aux_sym_233) a.aux_sym_233, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by iterate 9 refine aux_lem_13396 _ ?_
                                                 exact hf, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, aux_sym_10106, h7⟩ := ih X ε a b c
      obtain ⟨β, β', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, ⟨t, aux_sym_5270, aux_sym_4183⟩, aux_sym_7150⟩ : ∃ β β' : AuxNs196 g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ aux_sym_10453 ((F (g + g))^[7] (f X)) β ∧ aux_sym_10453 ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * aux_decl_62 ℚ (fun _ : Fin 1 => i) = t • aux_decl_62 ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * aux_decl_62 ℚ (fun _ : Fin 1 => j) = aux_decl_62 ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150⟩ := aux_lem_14215 (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((aux_lem_22503 (aux_sym_6390.matrix_lem_126.mono h3.aux_sym_233) h3.aux_sym_233).aux_sym_60 (g + g) h3)
          refine ⟨β, β', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 aux_sym_5555, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at aux_sym_4183
            rw [aux_sym_4183, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact aux_sym_7150 j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150⟩ := aux_lem_14215 h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, ⟨1, .inr rfl, by rw [aux_sym_4183, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; aux_sym_7150 j t (fun e => hi (e ▸ hj)) ht⟩
      have h_step_35667 : ∀ A : AuxNs196 g ℚ, aux_sym_10453 (f X) A → aux_sym_10453 ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have aux_sym_9378 : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose aux_sym_5336
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have aux_sym_7587 : ∀ M : AuxNs196 g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, aux_sym_5555, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [aux_sym_5336, mul_assoc, aux_sym_5555, mul_one])) h1, β * η * β',
        (aux_sym_3657.mul c1 (h_step_35667 _ h2)).up _, (aux_sym_3657.mul c1 (h_step_35667 _ h3)).mul c1 (aux_sym_9236.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, aux_sym_7587]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, aux_sym_5336, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, aux_sym_9378]
        simp only [mul_assoc]
      · simp only [mul_assoc, aux_sym_7587, aux_sym_10106]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, aux_sym_5270, aux_sym_4183⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, aux_sym_7150 j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← aux_sym_7150 j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 aux_sym_5555, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  obtain ⟨c, hc⟩ := aux_lem_13396 (g + g) hf
  refine ⟨c, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, aux_sym_10106, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((eq_of_matrix_lem_68 _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [aux_decl_62, Matrix.one_apply, h] using this
    · have := congrFun₂ ((eq_of_matrix_lem_68 _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [aux_decl_62, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (aux_decl_62 ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((aux_lem_22503 ((aux_lem_19981 _).mono h2.aux_sym_233) h2.aux_sym_233).aux_sym_79.mul c1 h2).mono (hc X), ?_⟩
  · rw [aux_eq_lem_11360, transpose_transpose, mul_assoc, aux_eq_lem_5963 (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (aux_eq_lem_15092 (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, aux_sym_10106, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x

end aux_sym_2832.aux_sym_6662
