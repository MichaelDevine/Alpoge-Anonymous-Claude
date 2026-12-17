import Proofs.Matrix.MatrixLinearMapComplex21
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_10572
open Matrix Complex aux_sym_9078 aux_sym_9078.AuxNs6879 aux_sym_9078.aux_sym_6091 aux_sym_9078.aux_sym_10572
variable {g r N : ℕ}

abbrev aux_sym_6129 (g r : ℕ) : aux_sym_6975 g → aux_sym_6975 (g + r) := Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem aux_injective_lem_214 : Function.Injective (aux_sym_6129 g r) := Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩
theorem aux_lem_33221 (i : aux_sym_6975 g) (j : Fin r) : aux_sym_6129 g r i ≠ .inl (Fin.natAdd g j) ∧ aux_sym_6129 g r i ≠ .inr (Fin.natAdd g j) := by
  rcases i with i | i <;> simp [Fin.ext_iff] <;> omega
theorem aux_sym_9044 (x : aux_sym_6975 (g + r)) : (∃ i, x = aux_sym_6129 g r i) ∨ (∃ j, x = .inl (Fin.natAdd g j)) ∨ ∃ j, x = .inr (Fin.natAdd g j) := by
  rcases x with x | x <;> induction x using Fin.addCases
  exacts [.inl ⟨.inl _, rfl⟩, .inr (.inl ⟨_, rfl⟩), .inl ⟨.inr _, rfl⟩, .inr (.inr ⟨_, rfl⟩)]
theorem of_complex_lem_126 (c : ℂ) {a : AuxStruct24 (g + r)} (e : aux_sym_255 a = 0) : aux_sym_255 (c • aux_sym_7755 a) = 0 :=
  funext fun j => mul_eq_zero_of_right c (Int.cast_eq_zero.2 (congrFun e j))
theorem complex_lem_86 (T : aux_sym_3628 (g + r)) {a : AuxStruct24 (g + r)} (e : aux_sym_255 a = 0) (N : ℚ) : aux_sym_8766 T ((N : ℂ)⁻¹ • aux_sym_7755 a) =
    aux_sym_5344 (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) fun i => ((aux_sym_5409 a i : ℤ) : ℚ) / N := by
  rw [aux_eq_lem_7650, eq_of_complex_lem_74 _ (of_complex_lem_126 _ e)]; rfl
theorem of_complex_lem_670 (T : aux_sym_3628 (g + r)) (c : ℂ) (a : AuxStruct24 (g + r)) (j : Fin r) : aux_sym_8766 T (c • aux_sym_7755 (a + Pi.single (.inl (Fin.natAdd g j)) 1)) =
    ex (c * c * aux_sym_251 (Pi.single (.inl (Fin.natAdd g j)) 1) a / 2) * aux_sym_8766 T (c • aux_sym_7755 a) := by
  rw [map_add, smul_add, eq_of_complex_lem_19 T _ (n := 0) ?_ (of_complex_lem_126 _ (a := Pi.single _ 1) (funext fun i => by simp)), aux_eq_lem_3684, aux_eq_lem_3091,
    aux_eq_lem_1337, show aux_sym_178 (0 : AuxStruct24 g) = 0 by simp [aux_sym_178], Int.cast_zero, zero_div, zero_add, mul_assoc]
  funext i
  simp [aux_eq_lem_4516, (aux_lem_33221 i j).1]
theorem complex_eq_lem_25 (T : aux_sym_3628 (g + r)) (h0 : 0 < N) {a b : AuxStruct24 (g + r)} (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : aux_sym_255 a = aux_sym_255 b) :
    aux_sym_8766 T ((N : ℂ)⁻¹ • aux_sym_7755 a) = aux_sym_8766 T ((N : ℂ)⁻¹ • aux_sym_7755 b) := by
  choose n hn using d
  have hc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have m0 : aux_sym_255 n = 0 := funext fun j => (mul_eq_zero.1 ((hn (.inr (Fin.natAdd g j))).symm.trans
    (sub_eq_zero.2 (congrFun e j)))).resolve_left (Int.natCast_ne_zero.2 (by positivity))
  obtain rfl : a = b + (N : ℤ) • (2 * N : ℤ) • n := funext fun i => by
    have := hn i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this
    linear_combination this
  rw [map_add, complex_eq_lem_731, smul_add, Int.cast_natCast, inv_smul_smul₀ hc, complex_eq_lem_731,
    eq_of_complex_lem_19 T _ (n := (2 * N : ℤ) • aux_sym_5409 n) ?_ (of_complex_lem_126 _ m0), aux_eq_lem_3091, aux_eq_lem_3684, aux_eq_lem_1337,
    eq_of_complex_lem_13 (b := 0) (2 * N ^ 2 * aux_sym_178 (aux_sym_5409 n) + aux_sym_251 n b), aux_eq_lem_5043, one_mul]
  · simp only [aux_sym_178, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 * N : ℤ) _ (2 * N), ← Finset.mul_sum]
    push_cast; field_simp; ring
  · exact (complex_eq_lem_731 _ _).symm
section
variable {A : AuxNs196 (g + r) ℤ}
theorem aux_eq_lem_8250 (h : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (y : AuxStruct24 (g + r)) :
    aux_sym_255 (A *ᵥ y) = aux_sym_255 y := funext fun j => (congrArg (· ⬝ᵥ y) (h j)).trans (single_one_dotProduct _ _)
theorem aux_eq_lem_9233 {y : AuxStruct24 (g + r)} (h1 : aux_sym_246 y = 0) (h2 : aux_sym_255 y = 0) : aux_sym_5409 (A *ᵥ y) = A.submatrix (aux_sym_6129 g r) (aux_sym_6129 g r) *ᵥ aux_sym_5409 y :=
  funext fun i => (Fintype.sum_of_injective _ aux_injective_lem_214 _ _ (fun x h => mul_eq_zero_of_right _ (by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ := aux_sym_9044 x
    exacts [(h ⟨i, rfl⟩).elim, congrFun h1 j, congrFun h2 j])) fun _ => rfl).symm
theorem aux_eq_lem_10974 {G : ℕ} (γ : aux_sym_5458 G) {j : Fin G} (h : γ.1 *ᵥ Pi.single (.inl j) 1 = Pi.single (.inl j) 1) :
    γ.1 (.inr j) = Pi.single (.inr j) 1 := by
  have a : Pi.single (.inl j) 1 ᵥ* J (Fin G) ℤ = -Pi.single (.inr j) 1 := by
    rw [single_one_vecMul]; ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  have := congrArg (Pi.single (.inl j) 1 ᵥ* ·) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [← vecMul_vecMul] at this
  rwa [vecMul_transpose, h, a, neg_vecMul, single_one_vecMul, neg_inj] at this
def AuxNs3155 (N : ℕ) (A : AuxNs196 (g + r) ℤ) : Prop := ∀ i x, (∀ j, x ≠ .inl (Fin.natAdd g j)) → (N : ℤ) ∣ (A - 1) i x
theorem aux_sym_139 {s : ℤ} (h1 : AuxNs1940 N (A.submatrix (aux_sym_6129 g r) (aux_sym_6129 g r)) 1)
    (h2 : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h3 : ∀ j, A *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h4 : AuxNs1940 N (Aᵀ * J (Fin (g + r)) ℤ * A) (s • J (Fin (g + r)) ℤ)) : AuxNs3155 N A := by
  intro i x hx
  simp only [mulVec_single_one] at h3
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ := aux_sym_9044 x
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ := aux_sym_9044 i
    · exact (submatrix_one _ aux_injective_lem_214).symm.subst (motive := AuxNs1940 N _) h1 i x
    · have a : J (Fin (g + r)) ℤ (.inr (Fin.natAdd g i)) = Pi.single (.inl (Fin.natAdd g i)) 1 := by
        ext (j | j) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
      have := h4 (.inr (Fin.natAdd g i)) (aux_sym_6129 g r x)
      rw [Matrix.sub_apply, mul_apply_eq_vecMul, mul_apply_eq_vecMul, show Aᵀ _ = _ from h3 i, single_one_vecMul, row, a,
        single_one_vecMul, Matrix.smul_apply, a, Pi.single_eq_of_ne (hx i), smul_zero] at this
      rwa [Matrix.sub_apply, one_apply_ne (hx i).symm]
    · rw [Matrix.sub_apply, h2, Pi.single_eq_of_ne (aux_lem_33221 x i).2, one_apply_ne (aux_lem_33221 x i).2.symm]
      exact dvd_zero _
  · exact (hx x rfl).elim
  · exact ⟨0, (sub_eq_zero.2 ((congrFun (h3 x) i).trans (Pi.single_apply _ _ _))).trans (mul_zero _).symm⟩
theorem AuxNs3155.aux_sym_317 (h : AuxNs3155 N A) {y : AuxStruct24 (g + r)} (e : aux_sym_246 y = 0) (i : aux_sym_6975 (g + r)) : (N : ℤ) ∣ (A *ᵥ y) i - y i := by
  rw [← sub_add_cancel A 1, add_mulVec, one_mulVec, Pi.add_apply, add_sub_cancel_right, mulVec, dotProduct]
  refine Finset.dvd_sum fun x _ => ?_
  by_cases! c : ∀ j, x ≠ .inl (Fin.natAdd g j)
  · exact (h i x c).mul_right _
  · obtain ⟨j, rfl⟩ := c
    exact Dvd.dvd.mul_left ⟨0, (congrFun e j).trans (mul_zero _).symm⟩ _
theorem AuxNs3155.mul (h : AuxNs3155 N A) (B : AuxNs196 (g + r) ℤ) (i : aux_sym_6975 (g + r)) {x : aux_sym_6975 (g + r)} (hx : ∀ j, x ≠ .inl (Fin.natAdd g j)) :
    (N : ℤ) ∣ (B * A) i x - B i x := by
  rw [← Matrix.sub_apply, ← mul_sub_one]
  exact Finset.dvd_sum (s := Finset.univ) fun y _ => (h y x hx).mul_left _
end
theorem aux_sym_7709 (A : AuxNs196 g ℤ) (T : aux_sym_3628 g) : aux_sym_47 (-A) T = aux_sym_47 A T := by
  have e : ∀ f : Fin g → aux_sym_6975 g, (aux_sym_9701 (-A)).submatrix f .inl * T + (aux_sym_9701 (-A)).submatrix f .inr =
      ((aux_sym_9701 A).submatrix f .inl * T + (aux_sym_9701 A).submatrix f .inr) * -1 := fun f => by
    rw [mul_neg_one, map_neg, neg_add, ← Matrix.neg_mul]; rfl
  refine (congrArg₂ (fun a b : aux_sym_3628 g => a * b⁻¹) (e .inl) (e .inr)).trans ?_
  beta_reduce
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (A := -1) (B := -1) (by simp), mul_neg_one, neg_one_mul, neg_mul_neg]; rfl
theorem aux_lem_8107 {A : AuxNs196 g ℤ} (h : AuxNs1940 N A (-1)) : AuxNs1940 N (-A) 1 := fun i j =>
  (dvd_neg.2 (h i j)).trans (Eq.dvd (by simp only [Matrix.sub_apply, Matrix.neg_apply]; ring))
theorem aux_lem_18636 (h : 0 < N) {k : ℤ} (e : ex (k / N) = ex (1 / N)) : (N : ℤ) ∣ k - 1 := by
  obtain ⟨s, hs⟩ := aux_eq_lem_10596 e
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  exact ⟨s, Int.cast_injective (α := ℂ) (by push_cast; field_simp at hs; linear_combination hs)⟩
theorem aux_lem_19884 {k : ℤ} (h : (N : ℤ) ∣ k - 1) (A : AuxNs196 g ℤ) : AuxNs1940 N (k • A) A := fun i j =>
  (h.mul_right (A i j)).trans (sub_one_mul k (A i j)).dvd
theorem aux_lem_365 {k : ℤ} (h : (N : ℤ) ∣ k - 1) : AuxNs1940 N (fromBlocks (k • 1) 0 0 1 : AuxNs196 g ℤ) 1 := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  exacts [(h.mul_right _).trans (sub_one_mul k ((1 : Matrix _ _ ℤ) i j)).dvd, dvd_zero _, dvd_zero _, by simp [Matrix.one_apply]]

end aux_sym_2832.aux_sym_10572
