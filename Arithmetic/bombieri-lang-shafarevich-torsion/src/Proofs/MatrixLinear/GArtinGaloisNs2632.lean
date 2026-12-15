import Proofs.PolynomialRings.GMvpolyPolyIdeal
import Proofs.MatrixLinear.MatrixLinearNs540AbsSumLePart2
import Proofs.ArtinGalois.MatrixLinearNs70MvpolyPolyEq
set_option autoImplicit false

namespace MatrixLinearNs2554.G
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172 MatrixLinearNs2160.MatrixLinearNs70 Matrix
open MatrixLinearNs2160.TensorLiouvilleTellNs (matrix_linear_mem_lem_244 mvpoly_poly_sum_eq_lem_94 artin_galois_eq_lem_6328)
attribute [local irreducible] absDef_436
variable {M κ δ k G : ℕ} {D : PolynomialRingsNs2078 M κ δ}
def ArtinGaloisNs2632 (x : MatrixLinearStruct196 M) : Prop := ∀ j, ∃ q : ℚ, x j = q

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (ok : D.ConvexMeasureSitesNs2 k G) (IsMatrixLinearLePred76 : D.CombinatoricsGraphNs978) {a b : Fin (M + 1) → ArtinGaloisNs1316 M ArtinGaloisStruct462} (ha : ∀ j, (a j).IsHomogeneous 1) (hb : ∀ j, (b j).IsHomogeneous 1)
    (matrixLinearDef_184 : ∀ j, bind₁ b (a j) = X j) (poly_prop_of_coeff_lem_4 : ∀ j, bind₁ a (b j) = X j) (mvpoly_poly_tot_deg_exists_lem_18 : ∀ x, ArtinGaloisNs2632 x → ArtinGaloisNs2632 (MatrixLinearNs98 a x)) (IsCoreArithmeticEqPred2272 : ∀ x, ArtinGaloisNs2632 x → ArtinGaloisNs2632 (MatrixLinearNs98 b x)) :
    ∃ D' : PolynomialRingsNs2078 M κ δ, D'.ConvexMeasureSitesNs2 k G ∧ D'.CombinatoricsGraphNs978 ∧ ∀ y ∈ D'.P 1, MatrixLinearNs98 a y ∈ D.P 1 := by
  obtain ⟨F, hF⟩ : ∃ F : Fin (M + 1) → ArtinGaloisNs1316 M ArtinGaloisStruct462, ∀ j, F j = bind₁ a (bind₁ D.F (b j)) := ⟨_, fun _ => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = D.I.comap (bind₁ b) := ⟨_, rfl⟩
  have ideal_iff_lem_78 : ∀ P, P ∈ I ↔ bind₁ b P ∈ D.I := fun P => by rw [hI, Ideal.mem_comap]
  have IsArtinGaloisLtPred82 : ∀ (L : Type) [Field L] [Algebra ArtinGaloisStruct462 L] (y : Fin (M + 1) → L), MatrixLinearNs98 a (matrix_linear_exists_lem_20 F y) = matrix_linear_exists_lem_20 D.F (MatrixLinearNs98 a y) := fun L _ _ y => by
    rw [show matrix_linear_exists_lem_20 F y = MatrixLinearNs98 b (matrix_linear_exists_lem_20 D.F (MatrixLinearNs98 a y)) from funext fun j => by
      rw [matrix_linear_exists_lem_20, hF, ← artin_galois_eq_of_mvpoly_poly_lem_376, ← artin_galois_eq_of_mvpoly_poly_lem_376]; rfl, mvpoly_poly_eq_lem_1138 matrixLinearDef_184]
  have coreArithmeticDef_2818 : ∀ y : MatrixLinearStruct196 M, I ≤ polyIdealPrimeDef ArtinGaloisStruct462 y ↔ D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 (MatrixLinearNs98 a y) := fun y => ⟨fun h P p => (artin_galois_eq_of_mvpoly_poly_lem_376 a y P).trans (h ((ideal_iff_lem_78 _).2 (by
    rwa [mvpoly_poly_eq_lem_2148 matrixLinearDef_184]))), fun h P p => (congrArg (aeval · P) (mvpoly_poly_eq_lem_1138 poly_prop_of_coeff_lem_4 y)).symm.trans ((artin_galois_eq_of_mvpoly_poly_lem_376 b _ P).trans (h ((ideal_iff_lem_78 P).1 p)))⟩
  have e0 : ∀ y : MatrixLinearStruct196 M, MatrixLinearNs98 a y = 0 → y = 0 := fun y h => by rw [← mvpoly_poly_eq_lem_1138 poly_prop_of_coeff_lem_4 y, h, mvpoly_poly_submodule_eq_zero_lem_2 hb]
  have := D.prime
  let D' : PolynomialRingsNs2078 M κ δ := ⟨D.two, D.pos, I, hI ▸ Ideal.IsPrime.comap _, fun P p m => by
      rw [ideal_iff_lem_78, ← artin_galois_eq_of_mvpoly_poly_lem_266 hb]; exact D.hom _ ((ideal_iff_lem_78 P).1 p) m,
    ((Ideal.quotientEquivAlgOfEq ArtinGaloisStruct462 (Ideal.ext fun P => (ideal_iff_lem_78 P).trans Ideal.Quotient.eq_zero_iff_mem.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := (Ideal.Quotient.mkₐ ArtinGaloisStruct462 D.I).comp (bind₁ b))
        ((Ideal.Quotient.mkₐ_surjective ArtinGaloisStruct462 D.I).comp fun P => ⟨_, mvpoly_poly_eq_lem_2148 matrixLinearDef_184 P⟩))).trdeg_eq.trans D.dim,
    F, fun j => by
      have := (hb j).aeval D.F D.artin_galois_eq_lem_1890
      rw [mul_one] at this
      rw [hF]
      exact artin_galois_prop_of_mvpoly_poly_lem_56 ha this, fun P p => by
      rw [ideal_iff_lem_78, bind₁_bind₁, show (fun j => bind₁ b (F j)) = fun j => bind₁ D.F (b j) from funext fun j => by rw [hF, mvpoly_poly_eq_lem_2148 matrixLinearDef_184],
        ← bind₁_bind₁]
      exact D.maps _ ((ideal_iff_lem_78 P).1 p),
    fun y h z => e0 y (D.nd _ ((coreArithmeticDef_2818 y).1 h) (by rw [← IsArtinGaloisLtPred82, z, mvpoly_poly_submodule_eq_zero_lem_2 ha]))⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ v : MatrixLinearStruct196 M, affineHeight (MatrixLinearNs98 a v) ≤ affineHeight v + C := mvpoly_poly_ideal_exists_lem_42 a ha
  obtain ⟨C', hC'⟩ : ∃ C : ℝ, ∀ v : MatrixLinearStruct196 M, affineHeight (MatrixLinearNs98 b v) ≤ affineHeight v + C := mvpoly_poly_ideal_exists_lem_42 b hb
  have coreArithmeticDef_660 : ∀ l y, y ∈ D'.P l ↔ MatrixLinearNs98 a y ∈ D.P l := fun l y => ⟨fun h => ⟨mt (e0 y) h.1, (coreArithmeticDef_2818 y).1 h.2.1, mvpoly_poly_tot_deg_exists_lem_18 y h.2.2.1,
      h.2.2.2.map (Z := fun v w => MatrixLinearNs98 a v = w) (C := C) (fun v w e => (IsArtinGaloisLtPred82 _ v).trans (congrArg _ e)) (fun v w e => by rw [← e]; exact hC v) rfl⟩,
    fun h => ⟨fun z => h.1 (by rw [z, mvpoly_poly_submodule_eq_zero_lem_2 ha]), (coreArithmeticDef_2818 y).2 h.2.1, (congrArg ArtinGaloisNs2632 (mvpoly_poly_eq_lem_1138 poly_prop_of_coeff_lem_4 y)).mp (IsCoreArithmeticEqPred2272 _ h.2.2.1),
      h.2.2.2.map (Z := fun w v => MatrixLinearNs98 a v = w) (C := C') (fun w v e => (IsArtinGaloisLtPred82 _ v).trans (congrArg _ e))
        (fun w v e => by rw [← mvpoly_poly_eq_lem_1138 poly_prop_of_coeff_lem_4 v, e]; exact hC' w) rfl⟩⟩
  refine ⟨D', ⟨ok.le, fun y h => (coreArithmeticDef_2818 y).2 (ok.cut _ fun P p d => ?_), fun y h => (ok.artin_galois_exists_of_submodule_lem _ ((coreArithmeticDef_660 _ y).1 h)).imp fun c u => (coreArithmeticDef_660 _ _).2 (by
      rwa [artin_galois_eq_of_mvpoly_poly_lem_38 ha, pow_one, show D'.F = F from rfl, IsArtinGaloisLtPred82]), fun H ⟨u, e, l, v⟩ => ?_⟩, ⟨fun P p l => ?_, fun L _ _ x φ V e t hφ v w => ?_⟩,
    fun y => (coreArithmeticDef_660 1 y).1⟩
  · rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun m u => (artin_galois_eq_of_mvpoly_poly_lem_376 a y _).trans (h _ ((ideal_iff_lem_78 _).2 (by rw [mvpoly_poly_eq_lem_2148 matrixLinearDef_184]; exact D.hom P p m))
      ((artin_galois_prop_of_mvpoly_poly_lem_56 ha (homogeneousComponent_isHomogeneous m P)).totalDegree_le.trans ((Finset.mem_range_succ_iff.1 u).trans d)))
  · obtain ⟨x, p, q⟩ := ok.dense (bind₁ b H) ⟨mt (ideal_iff_lem_78 H).2 u, e, l, artin_galois_prop_of_mvpoly_poly_lem_56 hb v⟩
    exact ⟨MatrixLinearNs98 b x, (coreArithmeticDef_660 _ _).2 (by rwa [mvpoly_poly_eq_lem_1138 matrixLinearDef_184]), (artin_galois_eq_of_mvpoly_poly_lem_376 b x H).trans_ne q⟩
  · rw [← mvpoly_poly_eq_lem_2148 poly_prop_of_coeff_lem_4 P, IsMatrixLinearLePred76.1 _ ((ideal_iff_lem_78 P).1 p) (artin_galois_prop_of_mvpoly_poly_lem_56 hb l), map_zero]
  have s : ∀ j, x j ∈ Submodule.span ArtinGaloisStruct462 (Set.range (MatrixLinearNs98 a x)) := fun j => congrFun (mvpoly_poly_eq_lem_1138 poly_prop_of_coeff_lem_4 x) j ▸ submodule_mem_of_mvpoly_poly_lem_2 (hb j) (MatrixLinearNs98 a x)
  refine (IsMatrixLinearLePred76.2 L (MatrixLinearNs98 a x) φ V (Ideal.ext fun P => (Eq.congr_left (artin_galois_eq_of_mvpoly_poly_lem_376 a x P)).trans ((Ideal.ext_iff.1 e _).trans ((ideal_iff_lem_78 _).trans (by
      rw [mvpoly_poly_eq_lem_2148 matrixLinearDef_184])))) (eq_top_iff.2 (t.ge.trans (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun j =>
    (Submodule.span_le (p := Subalgebra.toSubmodule (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (MatrixLinearNs98 a x))).toSubalgebra)).2
      (IntermediateField.subset_adjoin _ _) (s j))))) ?_ (fun c u O o => (v c u O o).trans (Finset.sup_le fun j _ => val_le_of_submodule_lem_12 o (s j))) w).trans
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => submodule_mem_of_mvpoly_poly_lem_2 (ha j) x))
  rw [← IsArtinGaloisLtPred82, ← show φ ∘ x = matrix_linear_exists_lem_20 F x from hφ]
  exact funext fun j => by rw [Function.comp_apply, MatrixLinearNs98, comp_aeval_apply]; rfl

theorem linear_recurrence_le_lem (A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ) (x : MatrixLinearStruct196 M) (h : ArtinGaloisNs2632 x) : ArtinGaloisNs2632 (A.map (algebraMap ℚ ArtinGaloisStruct462) *ᵥ x) := fun j => by
  choose q hq using h
  exact ⟨(A *ᵥ q) j, by rw [show x = algebraMap ℚ ArtinGaloisStruct462 ∘ q from funext hq, ← RingHom.map_mulVec]; rfl⟩

theorem polynomial_rings_prop_of_matrix_det_lem_6 (det : IsFinrankEqPred8) : IsDetExistsPred26 := fun M κ δ D k G ok g U IsMatrixLinearLePred76 h_step_hyp_8276 matrixLinearDef_936 PolynomialRingsNs994 low => by
  have := ok.le
  have := D.two
  have li : ∀ c : Fin (M + 1) → ArtinGaloisStruct462, ∑ l, C (c l) * X l ∈ D.I → c = 0 := fun c h => funext fun i => by
    simpa [Pi.single_apply] using congrArg (eval (Pi.single i 1)) (IsMatrixLinearLePred76.1 _ h (.sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _))
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := MatrixLinearNs540.matrixDef_10 (isHomogeneous_X ArtinGaloisStruct462) li ok.dense (g := 0) (H := 1) ⟨(Ideal.ne_top_iff_one _).1 D.prime.1, 0, le_rfl,
    isHomogeneous_one _ _⟩ (by omega)
  simp only [eval_X] at y2
  obtain ⟨B, hB⟩ : ∃ B, B = (of y)ᵀ.adjugate := ⟨_, rfl⟩
  have constantZero : B.det ≠ 0 := by rw [hB, det_adjugate, det_transpose]; exact pow_ne_zero _ y2
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ok.dense _ (MatrixLinearNs540.matrix_linear_eq_lem_1968 (MatrixLinearNs540.prod_eq_lem_78 (g := 1) (H := fun i => ∑ l, C (B i l) * X l) fun i =>
    ⟨fun q => constantZero (det_eq_zero_of_row_eq_zero i (congrFun (li _ q))), 1, le_rfl, .sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _⟩)
      (by rw [Fintype.card_fin]; omega))
  simp only [map_prod, map_sum, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at matrix_linear_ne_zero_lem_38
  replace matrix_linear_ne_zero_lem_38 : ∀ i, (B *ᵥ z) i ≠ 0 := matrix_linear_ne_zero_lem_38
  obtain ⟨A, hA⟩ : ∃ A : Matrix _ _ ℚ, A.map (algebraMap ℚ ArtinGaloisStruct462) = diagonal (fun i => ((B *ᵥ z) i)⁻¹) * B := by
    choose q hq using fun i => (core_arithmetic_le_lem_1694 i).1.2.2.1
    have e : B = (of q)ᵀ.adjugate.map (algebraMap ℚ ArtinGaloisStruct462) := by
      rw [hB, show (of y)ᵀ = (algebraMap ℚ ArtinGaloisStruct462).mapMatrix (of q)ᵀ from Matrix.ext fun i j => hq j i, ← RingHom.map_adjugate]; rfl
    choose r hr using linear_recurrence_le_lem (of q)ᵀ.adjugate z matrix_linear_mem_lem_1776.2.2.1
    exact ⟨of fun i j => (r i)⁻¹ * (of q)ᵀ.adjugate i j, Matrix.ext fun i j => by rw [diagonal_mul, e, hr]; simp⟩
  have PolynomialRingsNs498 : IsUnit A.det := Ne.isUnit ((map_ne_zero (algebraMap ℚ ArtinGaloisStruct462)).1 (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (matrix_linear_ne_zero_lem_38 i)) constantZero))
  have ev : ∀ (N : Matrix (Fin (M + 1)) _ ArtinGaloisStruct462) (x : MatrixLinearStruct196 M), MatrixLinearNs98 (fun i => matrix_linear_mem_lem_244 (N i) X) x = N *ᵥ x := fun N x => funext fun i => artin_galois_eq_lem_6328 _ _
  have core_arithmetic_iff_lem_206 : ∀ N N' : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ, N * N' = 1 → ∀ j, bind₁ (fun i => matrix_linear_mem_lem_244 (N'.map (algebraMap ℚ ArtinGaloisStruct462) i) X)
      (matrix_linear_mem_lem_244 (N.map (algebraMap ℚ ArtinGaloisStruct462) j) X) = X j := fun N N' e j => MvPolynomial.funext fun x => by
    rw [PolynomialRingsNs6.mvpoly_poly_tot_deg_ne_zero_lem_12, artin_galois_eq_lem_6328, eval_X, show PolynomialRingsNs6.MatrixLinearNs98 (fun i => matrix_linear_mem_lem_244 (N'.map (algebraMap ℚ ArtinGaloisStruct462) i) X) x = N'.map (algebraMap ℚ ArtinGaloisStruct462) *ᵥ x from
      funext fun i => artin_galois_eq_lem_6328 _ _]
    exact (congrFun (mulVec_mulVec x _ _) j).trans (by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec])
  obtain ⟨D', o, m, p⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 ok IsMatrixLinearLePred76 (fun j => mvpoly_poly_sum_eq_lem_94 _ (isHomogeneous_X ArtinGaloisStruct462)) (fun j => mvpoly_poly_sum_eq_lem_94 _ (isHomogeneous_X ArtinGaloisStruct462))
    (core_arithmetic_iff_lem_206 _ _ (nonsing_inv_mul A PolynomialRingsNs498)) (core_arithmetic_iff_lem_206 _ _ (mul_nonsing_inv A PolynomialRingsNs498)) (fun x h => by rw [ev]; exact linear_recurrence_le_lem _ x h) fun x h => by rw [ev]; exact linear_recurrence_le_lem _ x h
  refine ⟨D', o, m, fun v h => ?_⟩
  obtain ⟨x, hx, e⟩ : ∃ x ∈ D.P 1, ∀ i, v i = ((B *ᵥ z) i)⁻¹ * (B *ᵥ x) i := ⟨_, p v h, fun i => by
    refine Eq.trans ?_ (mulVec_diagonal (fun i => ((B *ᵥ z) i)⁻¹) _ i)
    rw [mulVec_mulVec, ← hA, ev, mulVec_mulVec, ← Matrix.map_mul, mul_nonsing_inv A PolynomialRingsNs498,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]⟩
  obtain ⟨j, v0⟩ := Function.ne_iff.1 h.1
  replace v0 : v j ≠ 0 := v0
  have IsArtinGaloisEqPred1428 := zero_le_one.trans PolynomialRingsNs994
  have val_iff_lem_160 : ∀ w i, (of fun l => if l = i then w else y l).det = (B *ᵥ w) i := fun w i => by
    rw [hB, ← cramer_eq_adjugate_mulVec, cramer_transpose_apply]
    exact congrArg Matrix.det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [updateRow_apply, e])
  have c : ((M + 1) * (2 * (M + 1) * (1 + (M + 1))) : ℕ) ≤ T 4 k := tensorLiouvilleDef_134 3 0 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0)).mul
    ((Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0))).mul (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0))))
  rw [one_mulVec, ← witt_subspace_eq_lem_554 v (inv_ne_zero v0)]
  refine ((log_height_abs_exists_lem_2 (Fin.cons 1 ((v j)⁻¹ • v) : Fin (M + 2) → ArtinGaloisStruct462) Fin.succ).trans ((MatrixLinearNs540.abs_sum_le_lem_246 _).trans (Finset.sum_le_card_nsmul _ _
    (2 * (M + 1 : ℕ) * (U + (1 : ℕ) * (M + 1 : ℕ))) fun i _ => ?_))).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (by linarith)))
  swap
  · rw [Finset.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 PolynomialRingsNs994) (show (0 : ℝ) ≤ (M + 1) * (M + 1) * (M + 1) by positivity)]
  by_cases i0 : v i = 0
  · refine le_trans ?_ (show (0 : ℝ) ≤ _ by positivity)
    have := witt_subspace_eq_lem_3438 ![1, (0 : ArtinGaloisStruct462)] 2
    rw [show (fun i => ![1, (0 : ArtinGaloisStruct462)] i ^ 2) = ![1, 0] from funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)] at this
    rw [Pi.smul_apply, i0, smul_zero]
    push_cast at this
    linarith
  have x0 : ∀ i, v i ≠ 0 → (B *ᵥ x) i ≠ 0 := fun i a => right_ne_zero_of_mul ((e i).symm.trans_ne a)
  let ν : Fin 2 × Fin (M + 1) → MatrixLinearStruct196 M := fun u => if u = (0, j) then x else if u = (1, i) then z else y u.2
  have n : ∀ k, ν (0, k) = (if k = j then x else y k) ∧ ν (1, k) = (if k = i then z else y k) ∧
      ν (Equiv.swap (0, j) (1, i) (0, k)) = (if k = j then z else y k) ∧ ν (Equiv.swap (0, j) (1, i) (1, k)) = if k = i then x else y k :=
    fun k => ⟨by simp [ν], by simp [ν], by by_cases u : k = j <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have t := det _ 1 (g.submatrix (Equiv.funUnique _ _) (Equiv.funUnique _ _)) (fun _ => ν) (fun _ => Equiv.swap (0, j) (1, i)) U
    (by rwa [det_submatrix_equiv_self]) (fun l => by
      simp only [Fin.forall_fin_two, n, val_iff_lem_160]
      exact ⟨⟨x0 j v0, matrix_linear_ne_zero_lem_38 j⟩, matrix_linear_ne_zero_lem_38 i, x0 i i0⟩) (by linarith) fun u => by
      rw [submatrix_mulVec_equiv]
      refine (log_height_abs_exists_lem_2 _ _).trans (le_trans (le_of_eq ?_) (low (ν (u 0)) ?_))
      · exact congrArg (fun w => affineHeight (g *ᵥ w)) (funext fun l => Fin.prod_univ_one _)
      · simp only [ν]
        split_ifs
        exacts [hx, D.norm_sum_le_lem (by omega) matrix_linear_mem_lem_1776, D.norm_sum_le_lem (by omega) (core_arithmetic_le_lem_1694 _).1]
  simp only [Fin.prod_univ_two, n, val_iff_lem_160, Fin.sum_univ_one] at t
  refine le_trans (le_of_eq ?_) t
  rw [← witt_subspace_eq_lem_554 _ (mul_ne_zero (x0 j v0) (matrix_linear_ne_zero_lem_38 i))]
  refine congrArg affineHeight (funext (Fin.forall_fin_two.2 ⟨mul_one _, ?_⟩))
  show (B *ᵥ x) j * (B *ᵥ z) i * ((v j)⁻¹ * v i) = (B *ᵥ z) j * (B *ᵥ x) i
  rw [e i, e j, mul_inv, inv_inv, mul_mul_mul_comm, mul_left_comm ((B *ᵥ x) j), mul_inv_cancel₀ (x0 j v0), mul_one,
    mul_inv_cancel_left₀ (matrix_linear_ne_zero_lem_38 i)]

end MatrixLinearNs2554.G
