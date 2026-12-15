module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810CoreArithmetic12
public import Proofs.CombinatoricsGraph.WittSubspaceNs1044PolyCoeffEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2
public import Proofs.CoreArithmetic.ConvexMeasureNs2026CoreArithmeticEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingMatrixLt2Part2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.MatrixLinearNs688

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

section IsSumExistsPred46

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]

theorem matrix_eq_lem_982 (K : Matrix m n ℚ) (T : Matrix p n ℚ)
    (h : ∀ x, K *ᵥ x = 0 → T *ᵥ x = 0) : ∃ H : Matrix p m ℚ, T = H * K := by
  have hle : LinearMap.ker (Matrix.toLin' K) ≤ LinearMap.ker (Matrix.toLin' T) := fun x hx => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
    exact h x hx
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
    ((LinearMap.ker (Matrix.toLin' K)).liftQ (Matrix.toLin' T) hle ∘ₗ
      (Matrix.toLin' K).quotKerEquivRange.symm.toLinearMap)
  refine ⟨LinearMap.toMatrix' ψ, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have hx := LinearMap.congr_fun hψ ⟨Matrix.toLin' K x, LinearMap.mem_range_self _ x⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at hx
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply, hx, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply]

end IsSumExistsPred46

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 (v : Fin k) : F.matrix_linear_eq_lem_10600 v ≠ 0 := by
  unfold WittSubspaceNs1028.matrix_linear_eq_lem_10600 WittSubspaceNs1028.polyProdDef_6
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw).1 (F.inj h).symm

theorem matrix_eq_lem_2542 : ∃ L : Matrix (Fin (2 * F.MatrixLinearNs1918) × Fin k) (Fin (k * (2 * F.MatrixLinearNs1918))) ℚ,
    L * matrixMatrixDef_262 ℚ F.MatrixLinearNs16 = 1 := by
  choose Q hQ using fun v => ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs1044.matrix_eq_lem_1796 F v
  refine ⟨Matrix.of fun core_arithmetic_iff_lem_206 r => ((F.matrix_linear_eq_lem_10600 core_arithmetic_iff_lem_206.2 : ℚ) ^ (2 * (2 * F.MatrixLinearNs1918)))⁻¹ * (Q core_arithmetic_iff_lem_206.2 core_arithmetic_iff_lem_206.1 r : ℚ), ?_⟩
  ext ⟨i, v⟩ ⟨j, w⟩
  have hd : ((F.matrix_linear_eq_lem_10600 v : ℚ) ^ (2 * (2 * F.MatrixLinearNs1918))) ≠ 0 :=
    pow_ne_zero _ (Int.cast_ne_zero.mpr (polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 F v))
  have h : ∑ r, (Q v i r : ℚ) * (F.MatrixLinearNs16 r (j, w) : ℚ) =
      (F.matrix_linear_eq_lem_10600 v : ℚ) ^ (2 * (2 * F.MatrixLinearNs1918)) * (if (j, w) = (i, v) then 1 else 0) := by
    have e1 : ∑ r, (Q v i r : ℚ) * (F.MatrixLinearNs16 r (j, w) : ℚ) = (((Q v * F.MatrixLinearNs16) i (j, w) : ℤ) : ℚ) := by
      rw [Matrix.mul_apply]
      push_cast
      rfl
    rw [e1, hQ v]
    simp only [Matrix.smul_apply, IsCoreArithmeticExistsPred526, smul_eq_mul]
    split_ifs <;> simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.of_apply]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, h, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  by_cases h_step_hyp_29518 : (j, w) = (i, v)
  · rw [if_pos h_step_hyp_29518, if_pos h_step_hyp_29518.symm]
  · rw [if_neg h_step_hyp_29518, if_neg fun h' => h_step_hyp_29518 h'.symm]

def IsMatrixLePred26 (a : ℕ) : Matrix (Fin (2 * F.MatrixLinearNs1918) × Fin k) (Fin (2 * F.MatrixLinearNs1918) × Fin k) ℚ :=
  diagonal fun artinGaloisDef_1574 => (a : ℚ) ^ ((2 * F.MatrixLinearNs1918 - artinGaloisDef_1574.1 : ℕ) : ℤ)

theorem matrix_linear_ne_zero_lem_56 {a : ℕ} (ha : 1 ≤ a) : F.PolynomialRingsNs64 a * IsMatrixLePred26 F a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [WittSubspaceNs1028.PolynomialRingsNs64, IsMatrixLePred26, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext artinGaloisDef_1574
  rw [← zpow_add₀ ha', neg_add_cancel, zpow_zero]

theorem matrix_linear_ne_zero_lem_102 {a : ℕ} (ha : 1 ≤ a) : IsMatrixLePred26 F a * F.PolynomialRingsNs64 a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [WittSubspaceNs1028.PolynomialRingsNs64, IsMatrixLePred26, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext artinGaloisDef_1574
  rw [← zpow_add₀ ha', add_neg_cancel, zpow_zero]

theorem matrix_linear_le_lem_484 (w : Fin (2 * F.MatrixLinearNs1918) × Fin k → ℚ) :
    (F.S.map (diagonal w) : A.M.Sub (Fin (2 * F.MatrixLinearNs1918) × Fin k)) ≤ F.S := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mp hy
  rw [WittSubspaceNs1028.S, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6] at hx ⊢
  intro v
  have hxv := hx v
  unfold matrixDef_52 at hxv ⊢
  rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502] at hxv ⊢
  intro j
  have e : (fun _ : Unit => arithmeticAction A.M.W (diagonal w) x (j, v)) = w (j, v) • (fun _ : Unit => x (j, v)) := by
    funext _
    simp [matrix_sum_iff_lem_12, diagonal_apply]
  exact e ▸ Submodule.smul_mem _ _ (hxv j)

theorem matrix_linear_eq_lem_11724 {a : ℕ} (ha : 1 ≤ a) : (F.S.map (F.PolynomialRingsNs64 a) : A.M.Sub (Fin (2 * F.MatrixLinearNs1918) × Fin k)) = F.S := by
  refine le_antisymm (matrix_linear_le_lem_484 F _) ?_
  calc F.S = (F.S.map (IsMatrixLePred26 F a)).map (F.PolynomialRingsNs64 a) := by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_linear_ne_zero_lem_56 F ha, CoreArithmeticNs170.Sub.matrix_eq_lem]
    _ ≤ F.S.map (F.PolynomialRingsNs64 a) := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (matrix_linear_le_lem_484 F _)

theorem matrix_eq_lem_1178 {a : ℕ} (ha : 1 ≤ a) :
    ∃ idealDef_250 : Matrix (Fin (2 * F.MatrixLinearNs1918) × Fin k) (Fin (k * (2 * F.MatrixLinearNs1918))) ℚ,
      idealDef_250 * (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) = 1 ∧ (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) * idealDef_250 = 1 := by
  obtain ⟨L, hL⟩ := matrix_eq_lem_2542 F
  have h1 : (IsMatrixLePred26 F a * L) * (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul, matrix_linear_ne_zero_lem_102 F ha]
  refine ⟨IsMatrixLePred26 F a * L, h1, ?_⟩
  exact (Matrix.mul_eq_one_comm_of_equiv
    ((finCongr (Nat.mul_comm k (2 * F.MatrixLinearNs1918))).trans finProdFinEquiv.symm).symm).mp h1

theorem matrix_linear_eq_lem_3304 : A.ConvexMeasureNs104 F.S := by
  unfold WittSubspaceNs1028.S
  exact convex_measure_prop_lem_1702 fun v => by unfold matrixDef_52; exact matrix_linear_prop_lem_1896 fun i => (F.E.fin v).2 _

def polyDef_60 (a : ℕ) (c : Fin k) (m : ℕ) : ℤ[X] :=
  C (a : ℤ) * Polynomial.X - C ((a : ℤ) * F.node (F.coreArithmeticDef_12 c m) + 1)

theorem poly_eq_lem_302 (a : ℕ) (c : Fin k) (m : ℕ) :
    polyDef_60 F a c m = C (a : ℤ) * Polynomial.X + C (-((a : ℤ) * F.node (F.coreArithmeticDef_12 c m) + 1)) := by
  rw [polyDef_60, C_neg, sub_eq_add_neg]

theorem poly_eq_lem_116 (a : ℕ) (c : Fin k) (m : ℕ) :
    F.PolynomialRingsChainNs4 a c m = C (a : ℚ) * Polynomial.X + C (-((a : ℚ) * F.node (F.coreArithmeticDef_12 c m) + 1)) := by
  rw [WittSubspaceNs1028.PolynomialRingsChainNs4, C_neg, sub_eq_add_neg]

theorem prod_mem_lem_260 (a : ℕ) (c : Fin k) (n e e' : ℕ) :
    matrixMatrixDef_262 ℚ (matrixCoeffDef_6 (∏ m ∈ Finset.range n, polyDef_60 F a c m) e e') =
      matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) e e' := by
  rw [show matrixMatrixDef_262 ℚ (matrixCoeffDef_6 (∏ m ∈ Finset.range n, polyDef_60 F a c m) e e') =
      (matrixCoeffDef_6 (∏ m ∈ Finset.range n, polyDef_60 F a c m) e e').map (Int.castRingHom ℚ) from rfl,
    poly_matrix_coeff_eq_lem, Polynomial.map_prod]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  simp [polyDef_60, WittSubspaceNs1028.PolynomialRingsChainNs4]

theorem matrix_linear_eq_of_nat_deg_lem_18 (p' p : ℤ[X]) {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    matrixCoeffDef_6 p' e' e'' * matrixCoeffDef_6 p e e' = matrixCoeffDef_6 (p' * p) e e'' := by
  apply CombinatoricsGraphNs838.matrix_inj_lt_lem
  rw [CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem]
  change (matrixCoeffDef_6 p' e' e'').map (Int.castRingHom ℚ) * (matrixCoeffDef_6 p e e').map (Int.castRingHom ℚ) =
    (matrixCoeffDef_6 (p' * p) e e'').map (Int.castRingHom ℚ)
  rw [poly_matrix_coeff_eq_lem, poly_matrix_coeff_eq_lem, poly_matrix_coeff_eq_lem, Polynomial.map_mul]
  have := Polynomial.natDegree_map_le (f := Int.castRingHom ℚ) (p := p)
  exact MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 _ (by omega) e''

theorem matrix_prod_mem_lem {a : ℕ} (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n → ∃ s : Matrix (Fin e) (Fin e') ℤ,
      s * matrixCoeffDef_6 (∏ m ∈ Finset.range n, polyDef_60 F a c m) e e' = 1 := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    refine ⟨1, ?_⟩
    rw [Matrix.one_mul, Finset.prod_range_zero]
    ext i j
    simp [matrixCoeffDef_6, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff]
  | succ n ih =>
    intro e e' he
    obtain ⟨s, hs⟩ := ih (e + 1) e' (by omega)
    have hcop : IsCoprime (a : ℤ) (-((a : ℤ) * F.node (F.coreArithmeticDef_12 c n) + 1)) :=
      IsCoprime.neg_right ⟨-F.node (F.coreArithmeticDef_12 c n), 1, by ring⟩
    obtain ⟨s', hs'⟩ := matrix_eq_of_coprime_lem_2 hcop e
    refine ⟨s' * s, ?_⟩
    have IsPolyCoeffNatDegLePred6 : (polyDef_60 F a c n).natDegree + e ≤ e + 1 := by
      rw [poly_eq_lem_302]
      have := natDegree_linear_le (a := (a : ℤ)) (b := -((a : ℤ) * F.node (F.coreArithmeticDef_12 c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← matrix_linear_eq_of_nat_deg_lem_18 _ _ IsPolyCoeffNatDegLePred6 e', ← Matrix.mul_assoc,
      Matrix.mul_assoc s', hs, Matrix.mul_one, poly_eq_lem_302, ← matrix_coeff_eq_lem_4, hs']

theorem matrix_linear_prop_lem_1208 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) {s : ℚ} (hs : s ≠ 0) :
    F.E.MatrixLinearNs2764 (s * ((a : ℚ) * F.node w + 1), s * a) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp only [Prod.snd_zero] at h2
    exact mul_ne_zero hs (by exact_mod_cast (show a ≠ 0 by omega)) h2
  · have hg : F.E.g v = matrixMatrixDef_262 ℚ (convexMeasureDef_306 (F.node v)) := by rw [F.E.cast, F.prop_fld_1092]
    have matrix_linear_eq_lem_8896 : matrixMatrixDef_262 ℚ (convexMeasureDef_306 (F.node v)) 0 0 = 1 := by simp [convexMeasureDef_306, matrixMatrixDef_262]
    have h_eq_hyp_6922 : matrixMatrixDef_262 ℚ (convexMeasureDef_306 (F.node v)) 0 1 = -(F.node v : ℚ) := by simp [convexMeasureDef_306, matrixMatrixDef_262]
    intro h
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg, matrix_linear_eq_lem_8896, h_eq_hyp_6922] at h
    apply (Int.cast_ne_zero (α := ℚ)).mpr (hu w v)
    apply mul_left_cancel₀ hs
    push_cast [WittSubspaceNs1028.u]
    linear_combination h

theorem prod_mem_lem_336 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n →
      (F.E.polynomialRingsDef_1168 e').tensorLiouvilleDef_10 (matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) e e') = F.E.polynomialRingsDef_1168 e := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    rw [Finset.prod_range_zero, MatrixLinearNs254.matrix_coeff_nat_deg_lt_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
  | succ n ih =>
    intro e e' he
    have IsPolyCoeffNatDegLePred6 : (F.PolynomialRingsChainNs4 a c n).natDegree + e ≤ e + 1 := by
      rw [poly_eq_lem_116]
      have := natDegree_linear_le (a := (a : ℚ)) (b := -((a : ℚ) * F.node (F.coreArithmeticDef_12 c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 _ IsPolyCoeffNatDegLePred6 e', ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
      ih (e + 1) e' (by omega), poly_eq_lem_116, ← matrix_coeff_eq_lem_4]
    have h : F.E.MatrixLinearNs2764 (-((a : ℚ) * F.node (F.coreArithmeticDef_12 c n) + 1), -(a : ℚ)) := by
      simpa [neg_one_mul] using matrix_linear_prop_lem_1208 F ha hu (F.coreArithmeticDef_12 c n) (s := -1) (by norm_num)
    exact F.E.det_eq_lem_368 h e

variable (d : ConvexMeasureNs62 A)

theorem matrix_linear_eq_lem_1520 {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S)
    (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    tor d S (q • t) = tor d S t + ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S.map t : A.M.Sub κ) * Real.log |(q : ℝ)| := by
  unfold tor
  rw [d.matrix_linear_eq_of_matrix_lem_562 hS t hq, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (IsUnit.mk0 q hq),
    CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 (IsUnit.mk0 q hq)]
  ring

theorem mvpoly_poly_ideal_ne_zero_lem_12 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    tor d (⊥ : A.M.Sub ι) t = 0 := by
  unfold tor
  rw [d.matrix_linear_eq_zero_of_matrix_lem_46 convex_measure_eq_lem_6724 (CoreArithmeticNs170.Sub.matrix_eq_lem_58 t), bot_inf_eq, CoreArithmeticNs170.Sub.matrix_eq_lem_58, d.matrix_linear_eq_zero_lem_1686, d.matrix_linear_eq_zero_lem_1686]
  ring

theorem prod_eq_zero_lem_14 {a : ℕ} (c : Fin k) (n e e' : ℕ) (he : e' = e + n) {X : A.M.Sub (Fin e)}
    (hX : A.ConvexMeasureNs104 X) : tor d X (matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) e e') = 0 := by
  obtain ⟨s, hs⟩ := matrix_prod_mem_lem F (a := a) c n e e' he
  rw [← prod_mem_lem_260, matrix_linear_eq_of_matrix_lem_1204 d hX]
  refine (matrix_linear_eq_zero_of_matrix_lem_90 hX _ s ?_).1
  rw [hs, sub_self, CombinatoricsGraphNs838.matrix_eq_zero_lem_2, CoreArithmeticNs170.Sub.matrix_abs_lt_lem]
  exact le_top

end ArtinDedekindLSeries.CoreArithmeticNs1810.MatrixLinearNs688
