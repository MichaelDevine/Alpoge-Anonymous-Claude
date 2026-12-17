import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix10

set_option autoImplicit false
noncomputable section
namespace aux_sym_2859
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev aux_sym_1763 : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev aux_sym_8297 : Matrix ι ι ℚ →+* Matrix ι ι ℝ := (Rat.castHom ℝ).mapMatrix
theorem aux_eq_lem_7136 (x y : Matrix ι ι ℤ) : aux_sym_3395 (x * y) = aux_sym_3395 x * aux_sym_3395 y := aux_sym_1763.map_mul x y
theorem aux_eq_lem_3650 (x y : Matrix ι ι ℤ) : aux_sym_3395 (x + y) = aux_sym_3395 x + aux_sym_3395 y := aux_sym_1763.map_add x y
theorem eq_of_matrix_lem_278 (x : Matrix ι ι ℤ) : aux_sym_3395 (-x) = -aux_sym_3395 x := aux_sym_1763.map_neg x
theorem aux_sym_1308 : aux_sym_3395 (1 : Matrix ι ι ℤ) = 1 := aux_sym_1763.map_one
theorem aux_eq_lem_15563 (x y : Matrix ι ι ℚ) : aux_sym_4062 (x * y) = aux_sym_4062 x * aux_sym_4062 y := aux_sym_8297.map_mul x y
omit [Fintype ι] [DecidableEq ι] in
theorem aux_sym_7850 (n : ℤ) (x : Matrix ι ι ℤ) : aux_sym_3395 (n • x) = (n : ℚ) • aux_sym_3395 x := by
  ext i j
  simp [aux_sym_3395]
omit [Fintype ι] [DecidableEq ι] in
theorem aux_lem_3805 {x y : Matrix ι ι ℤ} (h : aux_sym_3395 x = aux_sym_3395 y) : x = y := map_injective Int.cast_injective h
omit [Fintype ι] [DecidableEq ι] in
theorem aux_lem_5426 {x y : Matrix ι ι ℚ} (h : aux_sym_4062 x = aux_sym_4062 y) : x = y := map_injective Rat.cast_injective h
omit [DecidableEq ι] in
theorem aux_eq_lem_14840 (x : Matrix ι ι ℤ) : (aux_sym_3395 x).trace = (x.trace : ℤ) := by simp [aux_sym_3395, Matrix.trace]
omit [DecidableEq ι] in
theorem trace_eq_of_matrix_lem_15 (x : Matrix ι ι ℚ) : (aux_sym_4062 x).trace = (x.trace : ℚ) := by simp [aux_sym_4062, Matrix.trace]
theorem aux_eq_lem_1134 {R : Type} [CommRing R] (x y : Matrix ι ι R) : aux_sym_2926 x *ᵥ aux_sym_5049 y = aux_sym_5049 (x * y) := by
  ext ⟨i, j⟩
  simp [aux_sym_2926, aux_sym_5049, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
omit [Fintype ι] [DecidableEq ι] in
theorem eq_of_matrix_lem_848 (a : Matrix ι ι ℤ) : aux_sym_529 (aux_sym_5049 a) = aux_sym_5049 (aux_sym_4062 (aux_sym_3395 a)) := by
  ext p
  simp [aux_sym_529, aux_sym_5049, aux_sym_4062, aux_sym_3395]
theorem trace_eq_of_matrix_lem_18 (aux_sym_6133 : aux_sym_8961) (E : Matrix ι ι ℤ) (x y : Matrix ι ι ℚ) :
    aux_sym_165 (aux_sym_2926 E) (aux_sym_5049 (aux_sym_4062 x)) (aux_sym_5049 (aux_sym_4062 y)) = ((xᵀ * aux_sym_3395 E * y).trace : ℚ) := by
  rw [((aux_sym_6133 ι E 0 0).1 _ _).1, ← trace_eq_of_matrix_lem_15, aux_eq_lem_15563, aux_eq_lem_15563]
  rfl
theorem aux_le_lem_4037 {p : ℝ} (hp : 2 ≤ p) (n : ℕ) : n ≤ p ^ n :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hp n)

theorem matrix_card_le_lem_17 (aux_sym_6133 : aux_sym_8961) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {X : ℝ} (hE : Std E) (aux_sym_5952 : ∀ i j, |J i j| ≤ X) :
    aux_sym_1914 (aux_sym_2926 E) (aux_sym_2926 J) (aux_sym_529 (aux_sym_5049 (2 • (1 : Matrix ι ι ℤ)))) ≤ 4 * Fintype.card ι ^ 2 * X := by
  have e : aux_sym_4062 (aux_sym_3395 (2 • (1 : Matrix ι ι ℤ))) = 2 • 1 := by
    change aux_sym_8297 (aux_sym_1763 _) = _
    rw [map_nsmul, map_nsmul, map_one, map_one]
  rw [aux_sym_1914, eq_of_matrix_lem_848, aux_eq_lem_1134, ((aux_sym_6133 ι E 0 0).1 _ _).1, e]
  have : (Jᵀ * aux_sym_4062 (aux_sym_3395 E)).trace ≤ Fintype.card ι ^ 2 * X := by
    simp only [Matrix.trace, diag_apply, mul_apply, transpose_apply]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ X fun j _ =>
      (le_abs_self _).trans ?_).trans_eq (by simp only [Finset.card_univ, nsmul_eq_mul]; ring)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (aux_sym_5952 _ _)
    simp only [aux_sym_4062, aux_sym_3395, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 j i
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, transpose_smul, trace_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linarith

theorem aux_sym_7858 (P : intermediateFieldMatrixFinrankDef_3) (aux_sym_6133 : aux_sym_8961) : aux_sym_2639 := by
  intro ι _ _
  obtain ⟨c, P⟩ := P (ι × ι)
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, ?_⟩
  intro E J θ k _ η X C 𝒪 N' T D hE aux_sym_2679 aux_sym_5952 env aux_sym_3759 hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_5940 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, h_step_35953⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => aux_sym_5049 (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (aux_sym_6133 ι E J θ).2.2.2.1 T
    have ne : aux_sym_5049 (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (aux_sym_5049 (2 • 1)) W T' ((aux_sym_6133 ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨aux_sym_5049 a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N aux_sym_3759 => by
        obtain ⟨u, aux_sym_1945, hu⟩ := G σ hσ N aux_sym_3759
        refine ⟨_, (aux_sym_6133 ι E J θ).2.2.2.2.2 N σ u aux_sym_1945, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((aux_eq_lem_1134 u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * aux_sym_3395 E * aux_sym_3395 a).trace = z) →
        Dual (aux_sym_2926 E) (𝒪.map φ) (aux_sym_5049 (aux_sym_4062 w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = aux_sym_5049 (2 • a) from rfl, eq_of_matrix_lem_848, trace_eq_of_matrix_lem_18 aux_sym_6133, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.aux_sym_5331.pos (aux_sym_529 (aux_sym_5049 (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((aux_sym_5049 (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := matrix_card_le_lem_17 aux_sym_6133 hE aux_sym_5952
      have aux_sym_6544 := aux_le_lem_4037 p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize aux_sym_1914 (aux_sym_2926 E) (aux_sym_2926 J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right aux_sym_6544 (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 aux_sym_2679, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) aux_sym_5940, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((h_step_35953 _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((h_step_35953 _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [trace_eq_of_matrix_lem_18 aux_sym_6133] at hz
      exact ⟨z, by exact_mod_cast hz⟩

end aux_sym_2859
