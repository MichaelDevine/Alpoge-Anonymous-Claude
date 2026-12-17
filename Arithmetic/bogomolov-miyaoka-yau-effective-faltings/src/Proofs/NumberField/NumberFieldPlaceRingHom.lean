import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



theorem aux_lem_31735 {L : Type} [Field L] (M N : ℕ+) (x y : L) :
    (((2 * M * N : ℕ+) : ℕ) : L) * (x + y) =
      ((2 * N : ℕ) : L) * (((M : ℕ) : L) * x) + ((2 * M : ℕ) : L) * (((N : ℕ) : L) * y) := by
  push_cast; ring

theorem aux_mem_lem_1222 {L : Type} [Field L] (W : ValuationSubring L) :
    aux_decl_937 fun N : ℕ+ => {x : L | ((N : ℕ) : L) * x ∈ W} where
  mono M N x hx := by
    have e : (((M * N : ℕ+) : ℕ) : L) * x = ((N : ℕ) : L) * (((M : ℕ) : L) * x) := by
      push_cast; ring
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [e]; exact mul_mem (natCast_mem W _) hx
  mul M N x hx y hy := by
    have e : (((M * N : ℕ+) : ℕ) : L) * (x * y) =
        (((M : ℕ) : L) * x) * (((N : ℕ) : L) * y) := by
      push_cast; ring
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [e]; exact mul_mem hx hy
  add M N x hx y hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [aux_lem_31735]
    exact add_mem (mul_mem (natCast_mem W _) hx) (mul_mem (natCast_mem W _) hy)
  total x := by simpa using W.mem_or_inv_mem x
  inv N := by
    simp only [Set.mem_ofPred_eq]
    by_cases h : ((N : ℕ) : L) = 0
    · simp [h]
    · rw [mul_inv_cancel₀ h]; exact one_mem W

theorem norm_le_of_ring_hom_complex_lem_8 {L : Type} [Field L] (χ : L →+* ℂ) :
    aux_decl_937 fun N : ℕ+ => {x : L | ‖χ x‖ ≤ (N : ℕ)} where
  mono M N x hx := by
    simp only [Set.mem_ofPred_eq, PNat.mul_coe, Nat.cast_mul] at hx ⊢
    have h1 : (1 : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
    have h0 : (0 : ℝ) ≤ ((M : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  mul M N x hx y hy := by
    simp only [Set.mem_ofPred_eq, PNat.mul_coe, Nat.cast_mul, map_mul, norm_mul] at hx hy ⊢
    exact mul_le_mul hx hy (norm_nonneg _) (Nat.cast_nonneg _)
  add M N x hx y hy := by
    simp only [Set.mem_ofPred_eq, PNat.mul_coe, Nat.cast_mul, map_add] at hx hy ⊢
    have hM : (1 : ℝ) ≤ ((M : ℕ) : ℝ) := by exact_mod_cast M.pos
    have hN : (1 : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
    have := norm_add_le (χ x) (χ y)
    push_cast
    nlinarith
  total x := by
    simp only [Set.mem_ofPred_eq, PNat.one_coe, Nat.cast_one, map_inv₀, norm_inv]
    by_cases h : ‖χ x‖ ≤ 1
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h)))
  inv N := by
    simp only [Set.mem_ofPred_eq, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
    have hN : (1 : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
    exact (inv_le_one_of_one_le₀ hN).trans hN

theorem aux_le_lem_3640 {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hb]

theorem le_of_number_field_place_lem_4 {L : Type} [Field L] [NumberField L]
    (v : NumberField.FinitePlace L) (n : ℕ) :
    v (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (NumberField.FinitePlace.add_le v _ _).trans (max_le ih (by simp))

theorem le_of_number_field_place_lem {L : Type} [Field L] [NumberField L] (v : NumberField.FinitePlace L) :
    aux_decl_937 fun N : ℕ+ => {x : L | v (((N : ℕ) : L) * x) ≤ 1} where
  mono M N x hx := by
    have e : (((M * N : ℕ+) : ℕ) : L) * x = ((N : ℕ) : L) * (((M : ℕ) : L) * x) := by
      push_cast; ring
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [e, map_mul]
    exact aux_le_lem_3640 (le_of_number_field_place_lem_4 v _) (apply_nonneg v _) hx
  mul M N x hx y hy := by
    have e : (((M * N : ℕ+) : ℕ) : L) * (x * y) =
        (((M : ℕ) : L) * x) * (((N : ℕ) : L) * y) := by
      push_cast; ring
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [e, map_mul]
    exact aux_le_lem_3640 hx (apply_nonneg v _) hy
  add M N x hx y hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [aux_lem_31735]
    refine (NumberField.FinitePlace.add_le v _ _).trans (max_le ?_ ?_) <;>
      rw [map_mul]
    · exact aux_le_lem_3640 (le_of_number_field_place_lem_4 v _) (apply_nonneg v _) hx
    · exact aux_le_lem_3640 (le_of_number_field_place_lem_4 v _) (apply_nonneg v _) hy
  total x := by
    simp only [Set.mem_ofPred_eq, PNat.one_coe, Nat.cast_one, one_mul, map_inv₀]
    by_cases h : v x ≤ 1
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h)))
  inv N := by
    simp only [Set.mem_ofPred_eq]
    have h : ((N : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    rw [mul_inv_cancel₀ h, map_one]

theorem aux_lem_12144 : auxDef_5476 := fun _ _ _ =>
  ⟨aux_mem_lem_1222, norm_le_of_ring_hom_complex_lem_8, fun v => le_of_number_field_place_lem v⟩

end aux_sym_5167.AuxNs2369.AuxNs409
