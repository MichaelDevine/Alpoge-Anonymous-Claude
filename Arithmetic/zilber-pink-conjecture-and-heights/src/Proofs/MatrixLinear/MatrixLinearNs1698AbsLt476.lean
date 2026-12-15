import Proofs.CoreArithmetic.MatrixLinearNs1698CoreArithmeticEqPart3
import Proofs.CombinatoricsGraph.MatrixLinearNs1698SchemesCurvesIff
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs748 (IsMvpolyPolyCardExistsPred10 Ext)
open OptimalSubvarieties.ArtinGaloisNs1838 (MatrixLinearNs1146 abs_mem_lem_412 matrixDef_446 coreArithmeticDef_352 torusFourierDef ComplexAnalyticNs60 SmoothHypersurfaces)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem abs_lt_lem_476 : combinatoricsGraphDef_32 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [combinatoricsGraphDef_32, J, Matrix.one_apply]
theorem matrix_abs_lt_lem_74 : MatrixLinearNs1146 1 (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp, abs_lt_lem_476⟩
theorem matrix_eq_lem_772 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_norm_le_lem {A : AbelianHeightsNs14 g ℚ} (h : A ∈ symplecticGroup (Fin g) ℚ) : A⁻¹ = -(J (Fin g) ℚ * Aᵀ * J (Fin g) ℚ) := by
  rw [SymplecticGroup.inv_eq_symplectic_inv A h, neg_mul, neg_mul]
section
variable {k m n : Type} {X Y D : ℕ} {A B : Matrix m n ℚ}
def AbelianHeightsNs314 (X : ℕ) (A : Matrix m n ℚ) : Prop := ∀ i j, |A i j| ≤ X
theorem AbelianHeightsNs314.mul [Fintype m] {A : Matrix k m ℚ} (h : AbelianHeightsNs314 X A) (h' : AbelianHeightsNs314 Y B) : AbelianHeightsNs314 (Fintype.card m * (X * Y)) (A * B) :=
  fun i j => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℚ) * Y) fun l _ => by
    rw [abs_mul]; exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by simp))
theorem matrix_linear_eq_lem_8914 (h0 : 0 < D) (h : MatrixLinearNs1146 X ((D : ℚ) • A)) : AbelianHeightsNs314 X A := fun i j => by
  obtain ⟨z, h1, h2⟩ := ArtinGaloisNs1838.matrix_abs_le_lem_22.1 h i j
  have h3 : |(z : ℚ)| ≤ X := by exact_mod_cast h1
  rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast] at h3
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast h0)).trans h3
theorem matrix_linear_eq_lem_6820 (h : MatrixLinearNs1146 X ((D : ℚ) • A)) (h' : AbelianHeightsNs314 Y A) : MatrixLinearNs1146 (D * Y) ((D : ℚ) • A) := ArtinGaloisNs1838.matrix_abs_le_lem_22.2 fun i j => by
  obtain ⟨z, -, h2⟩ := ArtinGaloisNs1838.matrix_abs_le_lem_22.1 h i j
  refine ⟨z, ?_, h2⟩
  have : |(z : ℚ)| ≤ D * Y := by
    rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (h' i j) (Nat.cast_nonneg _)
  exact_mod_cast this
end
theorem matrix_linear_eq_lem_7024 {D : ℕ} {α : AbelianHeightsNs14 g ℚ} (h : CoreArithmeticNs3878 D α) (A B : AbelianHeightsNs14 g ℤ) : CoreArithmeticNs3878 D (combinatoricsGraphDef_32 A * α * combinatoricsGraphDef_32 B) :=
  let ⟨h0, Z, IsConvexMeasureExistsPred82⟩ := h
  ⟨h0, A * Z * B, (matrix_eq_lem_772 _ _).trans (by rw [matrix_eq_lem_772, show combinatoricsGraphDef_32 Z = _ from IsConvexMeasureExistsPred82, mul_smul_comm, smul_mul_assoc])⟩
theorem matrix_eq_lem_1702 : combinatoricsGraphDef_32 (1 : AbelianHeightsNs14 g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_linear_prop_lem_2316 (fr : MatrixLinearNs1854.Frame) (g : ℕ) : ∃ f, ArtinGaloisNs1838.Poly f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, CoreArithmeticNs3878 D α →
    ∃ γ : IsMultiplicativeSpectrumPoint g, AbelianHeightsNs314 (f D) (combinatoricsGraphDef_32 γ.1 * α) := by
  obtain ⟨c₀, c0, red⟩ := fr.val_fld_3052 g
  obtain ⟨c, hc, witt_subspace_eq_lem_3180⟩ := fr.val_fld_1558 g c₀ c0
  refine ⟨_, (ArtinGaloisNs1838.Poly.const (Fintype.card (artinGaloisDef_1040 g))).mul (((ArtinGaloisNs1838.Poly.const (Fintype.card (artinGaloisDef_1040 g))).mul ((ArtinGaloisNs1838.Poly.const 1).mul
    (ArtinGaloisNs1838.Poly.polynomial_rings_eq_lem_6.mul (ArtinGaloisNs1838.Poly.const ⌈c⁻¹⌉₊)))).mul (.const 1)), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : ArtinGaloisNs1088 g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : ArtinGaloisNs1088 g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : ArtinGaloisNs1088 g) ∈ absDef_314 g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := matrix_linear_eq_lem_7024 hD γ.1 1
  rw [matrix_eq_lem_1702, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize combinatoricsGraphDef_32 γ.1 * α = A at *
  obtain ⟨CoreArithmeticNs646, W, hW⟩ := matrix_linear_eq_lem_7024 s2 (J _ ℤ) (J _ ℤ)
  rw [abs_lt_lem_476] at hW
  have tm : ∀ A B : AbelianHeightsNs14 g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have matrix_linear_eq_lem_9940 : matrixMatrixDef_250 (artinGaloisDef_1512 A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [matrixMatrixDef_250, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show artinGaloisDef_132 (I • 1 : ArtinGaloisNs1088 g) = J _ ℝ by simp [artinGaloisDef_132, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact MatrixLinearNs1842.G.matrix_eq_lem_2794), matrix_norm_le_lem s1,
      ← show toR (J _ ℚ) = J _ ℝ from MatrixLinearNs1842.G.abs_lt_lem_436 g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, abelianHeightsDef_260, complexAnalyticDef_38, -⟩, -⟩ := witt_subspace_eq_lem_3180 _ hγ
  have complexAnalyticDef_128 := fun x => ((fr.val_fld_5668 g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [matrix_linear_eq_lem_9940] at complexAnalyticDef_38 complexAnalyticDef_128
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have matrix_linear_eq_lem_8048 := matrix_linear_eq_lem_8914 (D := 1) one_pos (by simpa using matrix_abs_lt_lem_74 (g := g))
  refine (matrix_linear_eq_lem_8048.mul fun x y => ?_).mul matrix_linear_eq_lem_8048
  have D1 : (0 : ℝ) < D := by exact_mod_cast CoreArithmeticNs646
  have matrix_linear_eq_lem_662 : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have mvpoly_poly_eq_lem_1986 : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have matrix_linear_eq_lem_8308 : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [matrix_linear_eq_lem_662, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (complexAnalyticDef_128 x)
    rw [matrix_linear_eq_lem_8308] at this ⊢
    exact_mod_cast this
  have polynomial_rings_eq_lem_4406 := fun x => (le_mul_of_one_le_right hc.le (mvpoly_poly_eq_lem_1986 x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (complexAnalyticDef_38 x x)) (sq_nonneg _)))
  have polynomial_rings_eq_lem_3516 : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (complexAnalyticDef_38 x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (abelianHeightsDef_260 (.inr i))).2 (polynomial_rings_eq_lem_4406 (.inr i))
    · exact (le_mul_inv_iff₀ (abelianHeightsDef_260 (.inr i))).1 (polynomial_rings_eq_lem_4406 (.inl i))
  have polynomial_rings_exists_lem_690 := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← matrix_linear_eq_lem_662] at polynomial_rings_exists_lem_690
  have core_arithmetic_le_lem_4402 : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left polynomial_rings_exists_lem_690 (sq_nonneg c)]) D1.le).2
  have val_fld_2500 : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 core_arithmetic_le_lem_4402).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast val_fld_2500

theorem abs_le_lem_1554 {x x' y : ℚ} {K : ℕ} (h : |(x : ℝ) + x'| ≤ 1 / 2) (h' : |y| ≤ K) : |x' + x - 2⁻¹ * y| ≤ (1 + K : ℕ) := by
  rw [← Rat.cast_add, ← Rat.cast_abs, show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by simp, Rat.cast_le, abs_le] at h
  rw [abs_le] at h' ⊢
  push_cast
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]
theorem matrix_linear_eq_lem_1846 : IsMatrixLinearEqPred1528 := by
  rintro ⟨fr, -, -, ⟨m1, log_sum_prod_exists_lem, -⟩, -⟩ g r
  obtain ⟨f, hf, H⟩ := matrix_linear_prop_lem_2316 fr g
  obtain ⟨e, he⟩ := ArtinGaloisNs1838.Poly.polynomial_rings_eq_lem_6.mul ((hf.add (.const 1)).add (((ArtinGaloisNs1838.Poly.const (Fintype.card (artinGaloisDef_1040 g))).mul
    ((ArtinGaloisNs1838.Poly.const (Fintype.card (artinGaloisDef_1040 g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (artinGaloisDef_1040 g) * (1 * 1) * 1)))))
  refine ⟨e, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 α).1 hα
  obtain ⟨CoreArithmeticNs646, X, x1, core_arithmetic_le_lem_5742⟩ := core_arithmetic_iff_of_matrix_lem_8.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (core_arithmetic_iff_of_matrix_lem_8.2 ⟨CoreArithmeticNs646, X, x1, ((core_arithmetic_iff_of_matrix_lem_4 x1).1 core_arithmetic_le_lem_5742).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ, AbelianHeightsNs314 1 (b'.map Int.cast + combinatoricsGraphDef_32 γ₀.1 * b) :=
    ⟨of fun i j => -round ((combinatoricsGraphDef_32 γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (log_sum_prod_exists_lem g r).2.2.2 γ₀ b' _ ((hc.add ((ArtinGaloisNs1838.matrix_card_abs_le_lem_8 (m1 := m1) (v := b'.map Int.cast)
    (v' := combinatoricsGraphDef_32 γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, sumDef_200, y⟩ := core_arithmetic_iff_of_matrix_lem_8.1 (matrix_linear_eq_lem_7024 hD γ.1 1)
  rw [matrix_eq_lem_1702, mul_one] at y
  rw [h3, (((log_sum_prod_exists_lem g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := (core_arithmetic_iff_of_matrix_lem_4 sumDef_200).1 y
  have matrix_linear_eq_lem_8048 := AbelianHeightsNs314.mul (A := _ᵀ) (fun i j => h2 j i) (matrix_linear_eq_lem_8914 (D := 1) one_pos (by simpa using matrix_abs_lt_lem_74 (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine schemes_curves_iff_lem_200.2 ⟨D, CoreArithmeticNs646, d1, (core_arithmetic_iff_of_matrix_lem_4 d1).2 ⟨(matrix_linear_eq_lem_6820 core_arithmetic_le_lem_1694 h1).mono (le _ (by omega)), (matrix_linear_eq_lem_6820 y2 h2).mono (le _ (by omega)),
    (matrix_linear_eq_lem_6820 h_val_hyp_172 fun i j => (abs_neg _).trans_le (matrix_linear_eq_lem_8048.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (matrix_linear_eq_lem_6820 IsWittSubspaceLtPred50 fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact abs_le_lem_1554 (h4 i j) (matrix_linear_eq_lem_8048.mul h2 i j)

theorem matrix_linear_eq_lem_5806 (val_fld_1812 : IsDetIffPred6) {T T' : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) (h' : T' ∈ absDef_574 g r) (e : matrixLinearDef_1292 T = matrixLinearDef_1292 T') : T = T' := by
  have om : ∀ T T' : ArtinGaloisNs1088 (g + r), matrixDef_792 T * matrixDef_106 T' = T' - T := fun T T' => by
    rw [matrixDef_792, matrixDef_106, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
  have e1 : matrixDef_792 T * matrixLinearDef_1116 T * (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) = -I • (matrixDef_792 T * matrixLinearDef_1116 T) := by
    rw [matrixLinearDef_1116, mul_fromCols, om, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  have e2 : matrixDef_792 T * matrixLinearDef_1292 T = -I • matrixDef_792 T := by
    rw [matrixLinearDef_1292, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ (val_fld_1812 g r _ h).1.isUnit]
  have matrix_linear_eq_lem_9940 : matrixLinearDef_1292 T' * matrixDef_106 T' = I • matrixDef_106 T' := (((val_fld_1812 g r _ h').2.1 _).2 rfl).1
  have matrix_linear_eq_lem_662 := Matrix.mul_assoc (matrixDef_792 T) (matrixLinearDef_1292 T) (matrixDef_106 T')
  rw [e2, e, matrix_linear_eq_lem_9940, Matrix.smul_mul, Matrix.mul_smul, om, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at matrix_linear_eq_lem_662
  exact (sub_eq_zero.1 (matrix_linear_eq_lem_662.resolve_left fun k => I_ne_zero (by linear_combination -k / 2))).symm
theorem matrix_eq_lem_304 {R : Type} [CommRing R] (A B C D : AbelianHeightsNs14 (g + r) R) : matrixLinearDef_806 A B * matrixLinearDef_806 C D = matrixLinearDef_806 (A * C) (B * D) := by
  simp only [matrixLinearDef_806, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem matrix_linear_eq_lem_2410 {R : Type} [CommRing R] : matrixLinearDef_806 (1 : AbelianHeightsNs14 (g + r) R) (1 : AbelianHeightsNs14 (g + r) R) = 1 := by
  simp only [matrixLinearDef_806, reindex_apply, fromBlocks_one, submatrix_one_equiv]
theorem matrix_linear_eq_lem_2106 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : AbelianHeightsNs14 (g + r) R) :
    (matrixLinearDef_806 A B).map φ = matrixLinearDef_806 (A.map φ) (B.map φ) := by
  rw [core_arithmetic_eq_lem_7274, core_arithmetic_eq_lem_7274, Matrix.map_add _ (map_add φ), matrix_eq_lem_1210, matrix_eq_lem_1210]
theorem matrix_linear_iff_lem_464 {α α' : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 α) (h' : IsMatrixLinearMemPred2 α') : IsMatrixLinearMemPred2 (matrixLinearDef_806 α α') := by
  have q : ∀ {g r : ℕ} {A : AbelianHeightsNs14 (g + r) ℚ}, (∀ j, A *ᵥ low ℚ g j = low ℚ g j) ↔ A * MatrixLinearNs1842.G.primeDef g r ℚ = MatrixLinearNs1842.G.primeDef g r ℚ := by
    intro g r A; simpa using MatrixLinearNs1842.G.convex_measure_iff_lem_120 (A := A) (c := 1)
  have matrix_eq_zero_lem_168 : J (Fin ((g + g) + (r + r))) ℚ = matrixLinearDef_806 (J _ ℚ) (J _ ℚ) := by
    rw [← mul_one (J (Fin ((g + g) + (r + r))) ℚ), ← matrix_linear_eq_lem_2410, core_arithmetic_eq_lem_7274, core_arithmetic_eq_lem_7274, mul_add, tensor_liouville_le_lem_250 (matrix_eq_lem_804 _), tensor_liouville_le_lem_250 (matrix_eq_lem_804 _),
      mul_one]
  refine ⟨SymplecticGroup.mem_iff.2 ?_, q.2 ?_⟩
  · rw [matrix_eq_zero_lem_168, show (matrixLinearDef_806 α α')ᵀ = matrixLinearDef_806 αᵀ α'ᵀ by rw [core_arithmetic_eq_lem_7274, core_arithmetic_eq_lem_7274, transpose_add, core_arithmetic_eq_lem_2012, core_arithmetic_eq_lem_2012], matrix_eq_lem_304, matrix_eq_lem_304,
      SymplecticGroup.mem_iff.1 h.1, SymplecticGroup.mem_iff.1 h'.1]
  · conv_rhs => rw [← one_mul (MatrixLinearNs1842.G.primeDef _ _ ℚ), ← matrix_linear_eq_lem_2410]
    simp only [core_arithmetic_eq_lem_7274, add_mul, submodule_eq_lem_266 (core_arithmetic_lt_lem_68 _), q.1 h.2, q.1 h'.2, one_mul]
theorem matrix_linear_eq_lem_9974 {α β : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 α) (h' : IsMatrixLinearMemPred2 β) : IsMatrixLinearMemPred2 (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩

theorem matrix_linear_eq_lem_13130 : IsMatrixLinearEqPred1948 := by
  rintro ⟨fr, -, -, ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, -, val_fld_2816, -⟩, -⟩ val_fld_146 submodule_le_lem_172 g r
  obtain ⟨c, submodule_le_lem_172⟩ := submodule_le_lem_172 (g + g) (r + r)
  have k := ArtinGaloisNs1838.Poly.const (Fintype.card (artinGaloisDef_1040 ((g + g) + (r + r))))
  have p := (ArtinGaloisNs1838.Poly.polynomial_rings_eq_lem_6.add (.const 2)).pow c
  obtain ⟨e, he⟩ := k.mul ((k.mul (p.mul .polynomial_rings_eq_lem_6)).mul (k.mul ((k.mul ((ArtinGaloisNs1838.Poly.const 1).mul p)).mul (.const 1))))
  refine ⟨e, fun α α' D 𝔲 Y T T' h h' ⟨CoreArithmeticNs646, Z, IsConvexMeasureExistsPred82⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, polynomial_rings_not_lem_24, ⟨δ, hδ, convexMeasureDef_106⟩, polynomial_rings_le_lem_1608⟩ => ?_⟩
  have hμ := matrix_linear_iff_lem_464 h h'
  have h_eq_hyp_4272 := ArtinGaloisNs1838.det_iff_lem_4 hμ
  have coreArithmeticDef_854 : ∀ {A : AbelianHeightsNs14 (g + r) ℚ}, IsMatrixLinearMemPred2 A → OptimalSubvarieties.toC A * (OptimalSubvarieties.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (ArtinGaloisNs1838.det_iff_lem_4 h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ absDef_574 g r, ∀ T' ∈ absDef_574 g r, artinGaloisDef_1512 (matrixLinearDef_806 α α') (zmodDef_96 T T') = zmodDef_96 (artinGaloisDef_1512 α T) (artinGaloisDef_1512 α' T') :=
    fun T a T' a' => by
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (val_fld_1812 g r T a).2.2.2 α h
      obtain ⟨polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := (val_fld_1812 g r T' a').2.2.2 α' h'
      have c1 := ((val_fld_146 g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((val_fld_146 g r g r).1 _ _).1.2 ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516⟩
      obtain ⟨core_arithmetic_le_lem_4402, val_fld_2500, -⟩ := (val_fld_1812 _ _ _ c1).2.2.2 _ hμ
      refine matrix_linear_eq_lem_5806 val_fld_1812 core_arithmetic_le_lem_4402 c2 ?_
      rw [val_fld_2500, ((val_fld_146 g r g r).1 _ _).2.2 c1, ((val_fld_146 g r g r).1 _ _).2.2 c2, polynomial_rings_eq_lem_4406, polynomial_rings_exists_lem_690,
        show OptimalSubvarieties.toC (matrixLinearDef_806 α α') = matrixLinearDef_806 (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α') from matrix_linear_eq_lem_2106 (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := matrixLinearDef_806 (OptimalSubvarieties.toC α)⁻¹ (OptimalSubvarieties.toC α')⁻¹) (by rw [matrix_eq_lem_304, coreArithmeticDef_854 h, coreArithmeticDef_854 h', matrix_linear_eq_lem_2410]), matrix_eq_lem_304, matrix_eq_lem_304]
  obtain ⟨hT, hT'⟩ := ((val_fld_146 g r g r).1 _ _).1.1 polynomial_rings_not_lem_24.1
  obtain ⟨val_fld_1926, val_lt_lem_128⟩ := ArtinGaloisNs1838.det_exists_lem_54 h_eq_hyp_4272 𝔮
  have deriv_norm_integral_le_lem_2 : CoreArithmeticNs3878 D (matrixLinearDef_806 α α') := ⟨CoreArithmeticNs646, matrixLinearDef_806 Z Z', (matrix_linear_eq_lem_2106 (Int.castRingHom ℚ) _ _).trans (by
    erw [IsConvexMeasureExistsPred82, hZ']; rw [core_arithmetic_eq_lem_7274, core_arithmetic_eq_lem_7274, matrix_lt_lem_112, matrix_lt_lem_112, smul_add])⟩
  have hν := matrix_linear_eq_lem_9974 hμ ((log_sum_prod_exists_lem _ _).2.2.1 _ (MatrixLinearNs1842.G.matrix_linear_eq_lem_3084 hδ)).1
  obtain ⟨γ, hγ, matrix_linear_le_lem_2338⟩ := submodule_le_lem_172 _ D hν (by simpa only [matrix_eq_lem_1702, one_mul] using matrix_linear_eq_lem_7024 deriv_norm_integral_le_lem_2 1 δ⁻¹.1)
  obtain ⟨E, PolynomialRingsNs1206, -, ib⟩ := schemes_curves_iff_lem_200.1 (matrix_linear_le_lem_2338.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨val_fld_1926, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((val_fld_2816 _ _ _ hμ).2.2.2 _ _ val_lt_lem_128).2.2 _ polynomial_rings_not_lem_24.1).2.1 polynomial_rings_not_lem_24,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← ArtinGaloisNs1838.matrix_eq_of_det_lem_14 h_eq_hyp_4272 A] at hA ⊢
    show ArtinGaloisNs1838.IsMatrixLinearIffPred84 (matrixLinearDef_806 α α') ((matrixLinearDef_806 α α')⁻¹ * A * matrixLinearDef_806 α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (convexMeasureDef_106 ((val_lt_lem_128 _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show matrixLinearDef_806 α α' * A * (matrixLinearDef_806 α α')⁻¹ ∈ Submodule.span ℚ _
    have CoreArithmeticNs3744 : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 PolynomialRingsNs1206.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero CoreArithmeticNs3744 CoreArithmeticNs3744)).1 (Submodule.subset_span ⟨val_fld_1926.smul_mem _ ((val_lt_lem_128 A).1 a1), ?_⟩)
    obtain ⟨B', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ((ib.mul (ArtinGaloisNs1838.MatrixLinearNs1146.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((matrix_abs_lt_lem_74.mul ib.mvpoly_poly_eq_lem_4).mul matrix_abs_lt_lem_74).mvpoly_poly_eq_lem_14).mono (he (D + N))
    refine ⟨B', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans ?_⟩
    have h_eq_hyp_8010 := ArtinGaloisNs1838.det_iff_lem_4 ((log_sum_prod_exists_lem _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← matrix_norm_le_lem (matrix_linear_eq_lem_9974 ((log_sum_prod_exists_lem _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ArtinGaloisNs1838.matrix_mem_lem_264, ArtinGaloisNs1838.matrix_mem_lem_264, inv_inv,
      ← ArtinGaloisNs1838.matrix_mem_lem_264 δ]
    show _ = _ * ((E * E : ℚ) • (matrixLinearDef_806 α α' * A * (matrixLinearDef_806 α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ h_eq_hyp_8010]
  · rw [← (((val_fld_2816 _ _ _ h).2.2.2 _ _ ((val_fld_2816 _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := (val_fld_1812 g r T₁ h1).2.2.2 _ (val_fld_2816 _ _ _ h').1
    have polynomial_rings_eq_lem_3516 := polynomial_rings_eq_lem_4406 _ h'
    rw [mul_nonsing_inv _ (ArtinGaloisNs1838.det_iff_lem_4 h'), ((fr.hL2 _).2.2.1 _).1] at polynomial_rings_eq_lem_3516
    rw [polynomial_rings_eq_lem_3516, ← (((val_fld_2816 _ _ _ h').2.2.2 _ _ ((val_fld_2816 _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, polynomial_rings_le_lem_1608 T₀ h0 _ mvpoly_poly_eq_lem_1986 ?_, rfl⟩
    have polynomial_rings_exists_lem_690 := (((val_fld_2816 _ _ _ (val_fld_2816 _ _ _ hμ).1).2.2.2 _ _ (ArtinGaloisNs1838.artin_galois_eq_lem_822 h_eq_hyp_4272 val_lt_lem_128)).2.2 _ ad.1).2.1 ad
    rwa [polynomial_rings_eq_lem_3516, ← act _ h0.1 _ mvpoly_poly_eq_lem_1986, ← ((val_fld_1812 _ _ _ (((val_fld_146 g r g r).1 _ _).1.2 ⟨h0.1, mvpoly_poly_eq_lem_1986⟩)).2.2.2 _ hμ).2.2 _ (val_fld_2816 _ _ _ hμ).1,
      nonsing_inv_mul _ h_eq_hyp_4272, ((fr.hL2 _).2.2.1 _).1] at polynomial_rings_exists_lem_690

end OptimalSubvarieties.MatrixLinearNs1698
