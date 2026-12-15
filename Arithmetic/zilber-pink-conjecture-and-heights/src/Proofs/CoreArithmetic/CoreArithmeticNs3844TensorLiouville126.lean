import Proofs.CoreArithmetic.CoreArithmeticNs3844MatrixLinear1552
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticNs3844
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000 MatrixLinearNs2372.ComplexAnalyticNs108 MatrixLinearNs2372.CoreArithmeticNs3844
variable {g r N : ℕ}

abbrev tensorLiouvilleDef_126 (g r : ℕ) : artinGaloisDef_1040 g → artinGaloisDef_1040 (g + r) := Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem inj_ne_lem : Function.Injective (tensorLiouvilleDef_126 g r) := Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩
theorem core_arithmetic_ne_zero_lem_804 (i : artinGaloisDef_1040 g) (j : Fin r) : tensorLiouvilleDef_126 g r i ≠ .inl (Fin.natAdd g j) ∧ tensorLiouvilleDef_126 g r i ≠ .inr (Fin.natAdd g j) := by
  rcases i with i | i <;> simp [Fin.ext_iff] <;> omega
theorem abs_exists_lem_466 (x : artinGaloisDef_1040 (g + r)) : (∃ i, x = tensorLiouvilleDef_126 g r i) ∨ (∃ j, x = .inl (Fin.natAdd g j)) ∨ ∃ j, x = .inr (Fin.natAdd g j) := by
  rcases x with x | x <;> induction x using Fin.addCases
  exacts [.inl ⟨.inl _, rfl⟩, .inr (.inl ⟨_, rfl⟩), .inl ⟨.inr _, rfl⟩, .inr (.inr ⟨_, rfl⟩)]
theorem core_arithmetic_eq_zero_lem_166 (c : ℂ) {a : ArtinGaloisFramesNs (g + r)} (e : core_arithmetic_le_lem_90 a = 0) : core_arithmetic_le_lem_90 (c • submoduleDef_248 a) = 0 :=
  funext fun j => mul_eq_zero_of_right c (Int.cast_eq_zero.2 (congrFun e j))
theorem core_arithmetic_eq_lem_6024 (T : ArtinGaloisNs1088 (g + r)) {a : ArtinGaloisFramesNs (g + r)} (e : core_arithmetic_le_lem_90 a = 0) (N : ℚ) : IsCoreArithmeticEqPred2394 T ((N : ℂ)⁻¹ • submoduleDef_248 a) =
    mvpolyPolyDef_720 (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) fun i => ((polynomial_rings_eq_lem_3520 a i : ℤ) : ℚ) / N := by
  rw [core_arithmetic_eq_lem_11898, core_arithmetic_eq_lem_1562 _ (core_arithmetic_eq_zero_lem_166 _ e)]; rfl
theorem core_arithmetic_eq_lem_18284 (T : ArtinGaloisNs1088 (g + r)) (c : ℂ) (a : ArtinGaloisFramesNs (g + r)) (j : Fin r) : IsCoreArithmeticEqPred2394 T (c • submoduleDef_248 (a + Pi.single (.inl (Fin.natAdd g j)) 1)) =
    ex (c * c * coreArithmeticDef_62 (Pi.single (.inl (Fin.natAdd g j)) 1) a / 2) * IsCoreArithmeticEqPred2394 T (c • submoduleDef_248 a) := by
  rw [map_add, smul_add, core_arithmetic_eq_lem_534 T _ (n := 0) ?_ (core_arithmetic_eq_zero_lem_166 _ (a := Pi.single _ 1) (funext fun i => by simp)), complex_analytic_eq_lem_218, complex_analytic_eq_zero_lem_10,
    core_arithmetic_ne_zero_lem_88, show sumDef_8 (0 : ArtinGaloisFramesNs g) = 0 by simp [sumDef_8], Int.cast_zero, zero_div, zero_add, mul_assoc]
  funext i
  simp [complex_analytic_eq_lem_268, (core_arithmetic_ne_zero_lem_804 i j).1]
theorem core_arithmetic_eq_lem_820 (T : ArtinGaloisNs1088 (g + r)) (h0 : 0 < N) {a b : ArtinGaloisFramesNs (g + r)} (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : core_arithmetic_le_lem_90 a = core_arithmetic_le_lem_90 b) :
    IsCoreArithmeticEqPred2394 T ((N : ℂ)⁻¹ • submoduleDef_248 a) = IsCoreArithmeticEqPred2394 T ((N : ℂ)⁻¹ • submoduleDef_248 b) := by
  choose n hn using d
  have hc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have m0 : core_arithmetic_le_lem_90 n = 0 := funext fun j => (mul_eq_zero.1 ((hn (.inr (Fin.natAdd g j))).symm.trans
    (sub_eq_zero.2 (congrFun e j)))).resolve_left (Int.natCast_ne_zero.2 (by positivity))
  obtain rfl : a = b + (N : ℤ) • (2 * N : ℤ) • n := funext fun i => by
    have := hn i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this
    linear_combination this
  rw [map_add, matrix_eq_lem_2930, smul_add, Int.cast_natCast, inv_smul_smul₀ hc, matrix_eq_lem_2930,
    core_arithmetic_eq_lem_534 T _ (n := (2 * N : ℤ) • polynomial_rings_eq_lem_3520 n) ?_ (core_arithmetic_eq_zero_lem_166 _ m0), complex_analytic_eq_zero_lem_10, complex_analytic_eq_lem_218, core_arithmetic_ne_zero_lem_88,
    complex_analytic_exists_lem_2 (b := 0) (2 * N ^ 2 * sumDef_8 (polynomial_rings_eq_lem_3520 n) + coreArithmeticDef_62 n b), torus_fourier_ne_zero_lem, one_mul]
  · simp only [sumDef_8, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 * N : ℤ) _ (2 * N), ← Finset.mul_sum]
    push_cast; field_simp; ring
  · exact (matrix_eq_lem_2930 _ _).symm
section
variable {A : AbelianHeightsNs14 (g + r) ℤ}
theorem core_arithmetic_eq_lem_12768 (h : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (y : ArtinGaloisFramesNs (g + r)) :
    core_arithmetic_le_lem_90 (A *ᵥ y) = core_arithmetic_le_lem_90 y := funext fun j => (congrArg (· ⬝ᵥ y) (h j)).trans (single_one_dotProduct _ _)
theorem abs_eq_lem_848 {y : ArtinGaloisFramesNs (g + r)} (h1 : artinGaloisDef_44 y = 0) (h2 : core_arithmetic_le_lem_90 y = 0) : polynomial_rings_eq_lem_3520 (A *ᵥ y) = A.submatrix (tensorLiouvilleDef_126 g r) (tensorLiouvilleDef_126 g r) *ᵥ polynomial_rings_eq_lem_3520 y :=
  funext fun i => (Fintype.sum_of_injective _ inj_ne_lem _ _ (fun x h => mul_eq_zero_of_right _ (by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ := abs_exists_lem_466 x
    exacts [(h ⟨i, rfl⟩).elim, congrFun h1 j, congrFun h2 j])) fun _ => rfl).symm
theorem core_arithmetic_eq_lem_17010 {G : ℕ} (γ : IsMultiplicativeSpectrumPoint G) {j : Fin G} (h : γ.1 *ᵥ Pi.single (.inl j) 1 = Pi.single (.inl j) 1) :
    γ.1 (.inr j) = Pi.single (.inr j) 1 := by
  have a : Pi.single (.inl j) 1 ᵥ* J (Fin G) ℤ = -Pi.single (.inr j) 1 := by
    rw [single_one_vecMul]; ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  have := congrArg (Pi.single (.inl j) 1 ᵥ* ·) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [← vecMul_vecMul] at this
  rwa [vecMul_transpose, h, a, neg_vecMul, single_one_vecMul, neg_inj] at this
def CoreArithmeticNs1836 (N : ℕ) (A : AbelianHeightsNs14 (g + r) ℤ) : Prop := ∀ i x, (∀ j, x ≠ .inl (Fin.natAdd g j)) → (N : ℤ) ∣ (A - 1) i x
theorem suppSumDef {s : ℤ} (h1 : TensorLiouvilleNs68 N (A.submatrix (tensorLiouvilleDef_126 g r) (tensorLiouvilleDef_126 g r)) 1)
    (h2 : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h3 : ∀ j, A *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h4 : TensorLiouvilleNs68 N (Aᵀ * J (Fin (g + r)) ℤ * A) (s • J (Fin (g + r)) ℤ)) : CoreArithmeticNs1836 N A := by
  intro i x hx
  simp only [mulVec_single_one] at h3
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ := abs_exists_lem_466 x
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ := abs_exists_lem_466 i
    · exact (submatrix_one _ inj_ne_lem).symm.subst (motive := TensorLiouvilleNs68 N _) h1 i x
    · have a : J (Fin (g + r)) ℤ (.inr (Fin.natAdd g i)) = Pi.single (.inl (Fin.natAdd g i)) 1 := by
        ext (j | j) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
      have := h4 (.inr (Fin.natAdd g i)) (tensorLiouvilleDef_126 g r x)
      rw [Matrix.sub_apply, mul_apply_eq_vecMul, mul_apply_eq_vecMul, show Aᵀ _ = _ from h3 i, single_one_vecMul, row, a,
        single_one_vecMul, Matrix.smul_apply, a, Pi.single_eq_of_ne (hx i), smul_zero] at this
      rwa [Matrix.sub_apply, one_apply_ne (hx i).symm]
    · rw [Matrix.sub_apply, h2, Pi.single_eq_of_ne (core_arithmetic_ne_zero_lem_804 x i).2, one_apply_ne (core_arithmetic_ne_zero_lem_804 x i).2.symm]
      exact dvd_zero _
  · exact (hx x rfl).elim
  · exact ⟨0, (sub_eq_zero.2 ((congrFun (h3 x) i).trans (Pi.single_apply _ _ _))).trans (mul_zero _).symm⟩
theorem CoreArithmeticNs1836.suppCoeffDef (h : CoreArithmeticNs1836 N A) {y : ArtinGaloisFramesNs (g + r)} (e : artinGaloisDef_44 y = 0) (i : artinGaloisDef_1040 (g + r)) : (N : ℤ) ∣ (A *ᵥ y) i - y i := by
  rw [← sub_add_cancel A 1, add_mulVec, one_mulVec, Pi.add_apply, add_sub_cancel_right, mulVec, dotProduct]
  refine Finset.dvd_sum fun x _ => ?_
  by_cases! c : ∀ j, x ≠ .inl (Fin.natAdd g j)
  · exact (h i x c).mul_right _
  · obtain ⟨j, rfl⟩ := c
    exact Dvd.dvd.mul_left ⟨0, (congrFun e j).trans (mul_zero _).symm⟩ _
theorem CoreArithmeticNs1836.mul (h : CoreArithmeticNs1836 N A) (B : AbelianHeightsNs14 (g + r) ℤ) (i : artinGaloisDef_1040 (g + r)) {x : artinGaloisDef_1040 (g + r)} (hx : ∀ j, x ≠ .inl (Fin.natAdd g j)) :
    (N : ℤ) ∣ (B * A) i x - B i x := by
  rw [← Matrix.sub_apply, ← mul_sub_one]
  exact Finset.dvd_sum (s := Finset.univ) fun y _ => (h y x hx).mul_left _
end
theorem polynomial_rings_eq_lem_5172 (A : AbelianHeightsNs14 g ℤ) (T : ArtinGaloisNs1088 g) : arithmeticAction (-A) T = arithmeticAction A T := by
  have e : ∀ f : Fin g → artinGaloisDef_1040 g, (polynomial_rings_eq_of_matrix_lem_166 (-A)).submatrix f .inl * T + (polynomial_rings_eq_of_matrix_lem_166 (-A)).submatrix f .inr =
      ((polynomial_rings_eq_of_matrix_lem_166 A).submatrix f .inl * T + (polynomial_rings_eq_of_matrix_lem_166 A).submatrix f .inr) * -1 := fun f => by
    rw [mul_neg_one, map_neg, neg_add, ← Matrix.neg_mul]; rfl
  refine (congrArg₂ (fun a b : ArtinGaloisNs1088 g => a * b⁻¹) (e .inl) (e .inr)).trans ?_
  beta_reduce
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (A := -1) (B := -1) (by simp), mul_neg_one, neg_one_mul, neg_mul_neg]; rfl
theorem matrix_lt_lem_52 {A : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N A (-1)) : TensorLiouvilleNs68 N (-A) 1 := fun i j =>
  (dvd_neg.2 (h i j)).trans (Eq.dvd (by simp only [Matrix.sub_apply, Matrix.neg_apply]; ring))
theorem core_arithmetic_dvd_lem_92 (h : 0 < N) {k : ℤ} (e : ex (k / N) = ex (1 / N)) : (N : ℤ) ∣ k - 1 := by
  obtain ⟨s, hs⟩ := complex_analytic_eq_lem_660 e
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  exact ⟨s, Int.cast_injective (α := ℂ) (by push_cast; field_simp at hs; linear_combination hs)⟩
theorem core_arithmetic_dvd_lem_100 {k : ℤ} (h : (N : ℤ) ∣ k - 1) (A : AbelianHeightsNs14 g ℤ) : TensorLiouvilleNs68 N (k • A) A := fun i j =>
  (h.mul_right (A i j)).trans (sub_one_mul k (A i j)).dvd
theorem matrix_abs_eq_lem {k : ℤ} (h : (N : ℤ) ∣ k - 1) : TensorLiouvilleNs68 N (fromBlocks (k • 1) 0 0 1 : AbelianHeightsNs14 g ℤ) 1 := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  exacts [(h.mul_right _).trans (sub_one_mul k ((1 : Matrix _ _ ℤ) i j)).dvd, dvd_zero _, dvd_zero _, by simp [Matrix.one_apply]]

end OptimalSubvarieties.CoreArithmeticNs3844
