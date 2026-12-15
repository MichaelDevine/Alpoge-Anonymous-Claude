import Proofs.CoreArithmetic.GWittSubspaceEq
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.G
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.CoreArithmeticNs4000 (artinGaloisDef_1422 L CoreArithmeticNs3092 CoreArithmeticNs3660 MatrixLinearNs1366 CoreArithmeticNs626 ArtinGaloisNs2546 CoreArithmeticNs1448 LinearRecurrenceNs110 submoduleDef_248 sumDef polynomial_rings_eq_of_matrix_lem_166 witt_subspace_eq_lem_2366 complexAnalyticDef_22 matrix_zmod_iff_lem_18 ideal_matrix_prime_iff_lem_2 schemesCurvesDef_320 core_arithmetic_iff_lem_432 CoreArithmeticNs3798 AbelianHeightsNs314 matrixDef_610 IsMatrixIffPred2 matrix_linear_eq_lem_12874)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : ArtinGaloisNs1088 (g + r)} {u : ℕ → AbelianHeightsNs14 (g + r) ℤ}

def coeff_deg_sum_mem_lem {a b : Type} (X : Matrix a b ℚ) : Matrix a b ℂ := X.map (Rat.castHom ℂ)
theorem matrix_eq_lem_1002 {a b : Type} (X : Matrix a b ℚ) : matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 X) = coeff_deg_sum_mem_lem X := by ext; simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2, coeff_deg_sum_mem_lem]
theorem matrix_eq_lem_1250 {a b : Type} (X : Matrix a b ℤ) : coeff_deg_sum_mem_lem (X.map Int.cast) = witt_subspace_eq_lem_2366 X := by ext; simp [witt_subspace_eq_lem_2366, coeff_deg_sum_mem_lem]
theorem matrix_eq_lem_2252 {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) : coeff_deg_sum_mem_lem (X * Y) = coeff_deg_sum_mem_lem X * coeff_deg_sum_mem_lem Y := Matrix.map_mul
theorem matrix_eq_lem_692 {a b c : Type} [Fintype b] (X : Matrix a b ℝ) (Y : Matrix b c ℝ) : matrixMatrixDef_14 (X * Y) = matrixMatrixDef_14 X * matrixMatrixDef_14 Y :=
  Matrix.map_mul (f := ofRealHom)
theorem matrix_eq_lem_1030 {a b : Type} (q : ℚ) (X : Matrix a b ℚ) : coeff_deg_sum_mem_lem (q • X) = (q : ℂ) • coeff_deg_sum_mem_lem X := by ext; simp [coeff_deg_sum_mem_lem]
theorem matrix_eq_lem_1556 {a b : Type} (X Y : Matrix a b ℚ) : coeff_deg_sum_mem_lem (X + Y) = coeff_deg_sum_mem_lem X + coeff_deg_sum_mem_lem Y := by ext; simp [coeff_deg_sum_mem_lem]
theorem matrix_eq_lem_2004 {a b : Type} (X Y : Matrix a b ℚ) : coeff_deg_sum_mem_lem (X - Y) = coeff_deg_sum_mem_lem X - coeff_deg_sum_mem_lem Y := by ext; simp [coeff_deg_sum_mem_lem]
theorem convex_measure_eq_lem_6694 {a b : Type} {X Y : Matrix a b ℚ} (h : coeff_deg_sum_mem_lem X = coeff_deg_sum_mem_lem Y) : X = Y := by
  ext i j; exact (Rat.castHom ℂ).injective (congrFun (congrFun h i) j)
theorem matrix_lt_lem_48 {a b : Type} {X Y : Matrix a b ℝ} (h : matrixMatrixDef_14 X = matrixMatrixDef_14 Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem core_arithmetic_eq_lem_5044 : coeff_deg_sum_mem_lem (J (Fin g) ℚ) = polynomial_rings_eq_of_matrix_lem_166 (J (Fin g) ℤ) := by rw [← CoreArithmeticNs4000.abs_lt_lem_476]; exact matrix_eq_lem_1250 _
theorem matrix_eq_lem_2030 : matrixMatrixDef_14 (J (Fin g) ℝ) = polynomial_rings_eq_of_matrix_lem_166 (J (Fin g) ℤ) := by rw [← CoreArithmeticNs4000.abs_lt_lem_494]; exact CoreArithmeticNs4000.matrix_eq_lem_2388 _
theorem core_arithmetic_eq_of_matrix_lem_362 {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : AbelianHeightsNs314 fun _ => coeff_deg_sum_mem_lem X := by
  obtain ⟨N, hN, m, h⟩ := CoreArithmeticNs4000.prod_exists_lem_20 fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem core_arithmetic_exists_of_matrix_lem_2 {a b : Type} {X : Matrix a b ℂ} (h : AbelianHeightsNs314 fun _ => X) : ∃ Y, X = coeff_deg_sum_mem_lem Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h 0
  exact ⟨(D : ℚ)⁻¹ • Z.map Int.cast, by
    rw [matrix_eq_lem_1030, matrix_eq_lem_1250, ← e, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem core_arithmetic_eq_lem_12144 (γ : AbelianHeightsNs14 g ℚ) (b : MatrixLinearNs2262 g r ℚ) (c : MatrixLinearNs1734 r ℚ) : witt_subspace_eq_lem_2272 (coeff_deg_sum_mem_lem (combinatorics_graph_eq_lem_20 γ b c)) = ArtinGaloisNs2546 (J (Fin g) ℤ) (coeff_deg_sum_mem_lem γ) (coeff_deg_sum_mem_lem b) (coeff_deg_sum_mem_lem c) := by
  have : witt_subspace_eq_lem_2272 (combinatorics_graph_eq_lem_20 γ b c) = CoreArithmeticNs626 γ b (-(bᵀ * J (Fin g) ℚ * γ)) 1 (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b)) := by
    rw [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920, core_arithmetic_eq_lem_20586, CoreArithmeticNs626, one_smul]
  refine (congrArg coeff_deg_sum_mem_lem this).trans ((CoreArithmeticNs4000.core_arithmetic_eq_of_matrix_lem_284 _ _ _ _ _ _).trans ?_)
  rw [ArtinGaloisNs2546, map_one, ← core_arithmetic_eq_lem_5044]
  congr 1 <;> (ext; simp [coeff_deg_sum_mem_lem, mul_apply])
theorem matrix_linear_eq_lem_11750 (sqrtNormIntegralDef : ArtinGaloisNs94) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (hT : T ∈ absDef_574 g r) {γ : AbelianHeightsNs14 g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : MatrixLinearNs2262 g r ℚ)
    {c : MatrixLinearNs1734 r ℚ} (hc : c.IsSymm) : artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) T ∈ absDef_574 g r ∧ tau_2 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) T) = artinGaloisDef_1512 γ (tau_2 T) ∧
      matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) T)) = coeff_deg_sum_mem_lem γ * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) + coeff_deg_sum_mem_lem b ∧ matrixLinearDef_1370 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) T) = matrixLinearDef_1370 T + (coeff_deg_sum_mem_lem c + (2 : ℂ)⁻¹ •
        ((coeff_deg_sum_mem_lem γ * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T))ᵀ * polynomial_rings_eq_of_matrix_lem_166 (J (Fin g) ℤ) * coeff_deg_sum_mem_lem b - (coeff_deg_sum_mem_lem b)ᵀ * polynomial_rings_eq_of_matrix_lem_166 (J (Fin g) ℤ) * (coeff_deg_sum_mem_lem γ * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T)))) := by
  obtain ⟨a1, a2, -⟩ := (abelian_heights_eq_lem_2914 g r).1 T hT
  have e := ((abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) _ a2).2.2.2.2 γ hγ b c hc
  rw [a1] at e
  have IsMatrixSumEqPred2 : (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T)).IsSymm := (hc.map _).add (IsSymm.smul (by
    generalize toR γ * polynomial_rings_eq_lem_2610 T = q
    simp [IsSymm, matrixLinearDef_962, J_transpose, Matrix.mul_assoc, sub_eq_add_neg, add_comm]) _)
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 _ (CoreArithmeticNs4000.matrix_linear_eq_lem_13876 sqrtNormIntegralDef hγ hT.2).1 (toR γ * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b) _ (a2.add (IsMatrixSumEqPred2.map ofReal))
  have x : coeff_deg_sum_mem_lem γ * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) = matrixMatrixDef_14 (toR γ * polynomial_rings_eq_lem_2610 T) := by rw [matrix_eq_lem_692, ← matrix_eq_lem_1002]; rfl
  rw [e, x]
  refine ⟨c1, c2, (congrArg matrixMatrixDef_14 matrix_linear_eq_lem_12938).trans ?_, combinatoricsGraphDef_634.trans (congrArg _ ?_)⟩
  · ext; simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2, coeff_deg_sum_mem_lem]
  · rw [← matrix_eq_lem_2030]
    generalize toR γ * polynomial_rings_eq_lem_2610 T = q
    ext; simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2, coeff_deg_sum_mem_lem, matrixLinearDef_962, mul_apply]
theorem core_arithmetic_eq_lem_6744 (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (hT : T ∈ absDef_574 g r) (hT' : T' ∈ absDef_574 g r) (a : tau_2 T = tau_2 T') (b : matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) = matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T'))
    (c : matrixLinearDef_1370 T = matrixLinearDef_1370 T') : T = T' := by
  rw [← ((abelian_heights_eq_lem_2914 g r).1 T hT).1, a, matrix_lt_lem_48 b, c, ((abelian_heights_eq_lem_2914 g r).1 T' hT').1]
theorem core_arithmetic_prop_lem_3886 {G : ℕ} {u u' : ℕ → AbelianHeightsNs14 G ℤ} (c : ∀ N N', 0 < N' → N ∣ N' → TensorLiouvilleNs68 N (u N) (u N'))
    (c' : ∀ N N', 0 < N' → N ∣ N' → TensorLiouvilleNs68 N (u' N) (u' N')) {α β : AbelianHeightsNs14 G ℚ}
    (h : CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (u' K) * coeff_deg_sum_mem_lem α - coeff_deg_sum_mem_lem β * polynomial_rings_eq_of_matrix_lem_166 (u K)) : CoreArithmeticNs2200 u u' α β := by
  obtain ⟨D, A, hD, hA⟩ := CoreArithmeticNs4000.core_arithmetic_exists_lem_770 α
  obtain ⟨E, B, hE, hB⟩ := CoreArithmeticNs4000.core_arithmetic_exists_lem_770 β
  refine ⟨E * D, (E : ℤ) • A, (D : ℤ) • B, by positivity, by rw [CoreArithmeticNs4000.matrix_eq_lem_1510, hA, smul_smul]; norm_cast,
    by rw [CoreArithmeticNs4000.matrix_eq_lem_1510, hB, smul_smul, mul_comm]; norm_cast, fun N hN => ?_⟩
  obtain ⟨K, hK, h⟩ := h N hN
  have p : 0 < K * N := by positivity
  obtain ⟨Z, e⟩ := h (K * N) p (Dvd.intro _ rfl)
  have a : witt_subspace_eq_lem_2366 A = (D : ℂ) • coeff_deg_sum_mem_lem α := by rw [← matrix_eq_lem_1250]; exact (congrArg coeff_deg_sum_mem_lem hA).trans (matrix_eq_lem_1030 _ _)
  have b : witt_subspace_eq_lem_2366 B = (E : ℂ) • coeff_deg_sum_mem_lem β := by rw [← matrix_eq_lem_1250]; exact (congrArg coeff_deg_sum_mem_lem hB).trans (matrix_eq_lem_1030 _ _)
  have := matrix_zmod_iff_lem_18.1 (CoreArithmeticNs4000.core_arithmetic_eq_of_matrix_lem_762 (A := u' (K * N) * (E : ℤ) • A) (B := (D : ℤ) • B * u (K * N)) (N := N)
    (Z := (E * D : ℤ) • Z) (by
      simp only [CoreArithmeticNs4000.matrix_mem_lem_22, CoreArithmeticNs4000.matrix_eq_lem_602, a, b, smul_comm (N : ℂ), ← e, mul_smul_comm, smul_mul_assoc]
      change _ • _ • (polynomial_rings_eq_of_matrix_lem_166 _ * _) - _ • _ • (_ * polynomial_rings_eq_of_matrix_lem_166 _) = _
      push_cast; module))
  rw [map_mul, map_mul, ← matrix_zmod_iff_lem_18.1 (c N _ p (Dvd.intro_left _ rfl)), ← matrix_zmod_iff_lem_18.1 (c' N _ p (Dvd.intro_left _ rfl)),
    ← map_mul, ← map_mul] at this
  exact matrix_zmod_iff_lem_18.2 this
theorem matrix_eq_lem_2044 (A B C D : AbelianHeightsNs14 (g + r) ℂ) : witt_subspace_eq_lem_2272 (A * B - C * D) = witt_subspace_eq_lem_2272 A * witt_subspace_eq_lem_2272 B - witt_subspace_eq_lem_2272 C * witt_subspace_eq_lem_2272 D := by
  rw [← core_arithmetic_eq_lem_21892, ← core_arithmetic_eq_lem_21892]; rfl
theorem core_arithmetic_prop_of_matrix_lem_130 {a b : Type} [Fintype a] {N : ℕ} {X Y : Matrix a a ℤ} (h : CoreArithmeticNs4000.IsMatrixMatrixMemPred N X Y) (D : Matrix a b ℤ) :
    CoreArithmeticNs4000.IsMatrixMatrixMemPred N (Dᵀ * X * D) (Dᵀ * Y * D) := ideal_matrix_prime_iff_lem_2.2 (by simp only [Matrix.map_mul]; rw [ideal_matrix_prime_iff_lem_2.1 h])
theorem core_arithmetic_lt_lem_882 {X : ℕ → AbelianHeightsNs14 (g + r) ℂ} (h : CoreArithmeticNs3798 fun K => witt_subspace_eq_lem_2272 (X K)) : CoreArithmeticNs3798 X :=
  (h.matrix_linear_le_lem_2338 (fun i _ => (matrix_linear_eq_lem_9940 g r).symm i) fun _ j => (matrix_linear_eq_lem_9940 g r).symm j).congr fun K _ => by ext; simp [witt_subspace_eq_lem_2272]
theorem core_arithmetic_eq_lem_18204 {α : AbelianHeightsNs14 g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) {D : ℕ} (hD : 0 < D) {A : AbelianHeightsNs14 g ℤ}
    (hA : combinatoricsGraphDef_32 A = (D : ℚ) • α) : Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ ∧ coeff_deg_sum_mem_lem α = (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A :=
  ⟨CoreArithmeticNs4000.core_arithmetic_exists_lem_626 (by
    rw [CoreArithmeticNs4000.matrix_eq_lem_772, CoreArithmeticNs4000.matrix_eq_lem_772, CoreArithmeticNs4000.core_arithmetic_eq_lem_12340, CoreArithmeticNs4000.matrix_eq_lem_1510, CoreArithmeticNs4000.abs_lt_lem_476, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast), by
    rw [show polynomial_rings_eq_of_matrix_lem_166 A = (D : ℂ) • coeff_deg_sum_mem_lem α from (matrix_eq_lem_1250 A).symm.trans ((congrArg coeff_deg_sum_mem_lem hA).trans (matrix_eq_lem_1030 _ _)),
      inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem core_arithmetic_eq_lem_4658 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (hF : MvpolyPolyIdealStruct148) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) : IsComplexAnalyticExistsPred44 := by
  intro g r σ T T' T'' u u'' α hα m m''
  obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 α).1 hα
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_eq_lem_11750 sqrtNormIntegralDef abelian_heights_eq_lem_2914 m.src hγ b hc
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, abs_exists_lem_148⟩, e⟩ := CoreArithmeticNs4000.core_arithmetic_eq_lem_14802 l1 sqrtNormIntegralDef g σ _ _ _ _ _ γ hγ m.pure (a2 ▸ m''.pure)
  obtain ⟨b', hb'⟩ : ∃ b', matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T'') = coeff_deg_sum_mem_lem β * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T') + b' := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨c', hc'⟩ : ∃ c', matrixLinearDef_1370 T'' = matrixLinearDef_1370 T' + (c' + (2 : ℂ)⁻¹ • ((coeff_deg_sum_mem_lem β * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T'))ᵀ * polynomial_rings_eq_of_matrix_lem_166 (J (Fin g) ℤ) * b' -
    b'ᵀ * polynomial_rings_eq_of_matrix_lem_166 (J (Fin g) ℤ) * (coeff_deg_sum_mem_lem β * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T')))) := ⟨matrixLinearDef_1370 T'' - matrixLinearDef_1370 T' - _, by rw [sub_add_cancel, add_sub_cancel]⟩
  have sc : c'.IsSymm := by
    have hO : (polynomial_rings_eq_of_matrix_lem_166 (J (Fin g) ℤ))ᵀ = -polynomial_rings_eq_of_matrix_lem_166 (J (Fin g) ℤ) := by rw [← CoreArithmeticNs4000.matrix_eq_lem_1354, J_transpose, map_neg]
    rw [← add_assoc, ← sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at hc'
    rw [← hc']
    refine (((abelian_heights_eq_lem_2914 g r).1 _ m''.tgt).2.1.sub (IsSymm.smul ?_ _)).sub ((abelian_heights_eq_lem_2914 g r).1 _ m.tgt).2.1
    generalize coeff_deg_sum_mem_lem β * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T') = q
    simp [IsSymm, hO, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := CoreArithmeticNs4000.core_arithmetic_prop_of_matrix_lem_20 (schemesCurvesDef_320 l1 m.pure.src) (schemesCurvesDef_320 l1 m''.pure.src) (schemesCurvesDef_320 l1 m.pure.tgt) (schemesCurvesDef_320 l1 m''.pure.tgt)
    (coreArithmeticDef_210 hF m''.pure.src) (coreArithmeticDef_210 hF m''.pure.tgt) (IsMatrixLinearLePred76 mvpoly_poly_eq_lem_1986 m) (IsMatrixLinearLePred76 mvpoly_poly_eq_lem_1986 m'') hD (core_arithmetic_eq_lem_18204 hγ hD hA).1
    (by rw [a2, ← CoreArithmeticNs4000.matrix_linear_eq_lem_7458, hA, CoreArithmeticNs4000.matrix_linear_eq_zero_lem_526, smul_mul_assoc, mul_smul_comm, (CoreArithmeticNs4000.matrix_linear_eq_lem_13876 sqrtNormIntegralDef hγ m.pure.src).2])
    (core_arithmetic_eq_lem_18204 hβ hD hB).1 (by simp only [← matrix_linear_exists_lem_938]; exact abs_exists_lem_148) (core_arithmetic_eq_lem_18204 hγ hD hA).2 (core_arithmetic_eq_lem_18204 hβ hD hB).2 (core_arithmetic_eq_of_matrix_lem_438 _) (core_arithmetic_eq_of_matrix_lem_438 _)
    (core_arithmetic_eq_of_matrix_lem_438 _) (core_arithmetic_eq_of_matrix_lem_362 b) (core_arithmetic_eq_of_matrix_lem_362 c) (hc.map _) sc a3 polynomial_rings_le_lem_1128 hb' hc'
  obtain ⟨b', rfl⟩ := core_arithmetic_exists_of_matrix_lem_2 p1
  obtain ⟨c', rfl⟩ := core_arithmetic_exists_of_matrix_lem_2 p2
  have sc' : c'.IsSymm := convex_measure_eq_lem_6694 sc
  obtain ⟨d1, d2, d3, core_arithmetic_le_lem_3474⟩ := matrix_linear_eq_lem_11750 sqrtNormIntegralDef abelian_heights_eq_lem_2914 m.tgt hβ b' sc'
  exact ⟨_, (((log_sum_prod_exists_lem g r).1 ℚ).1 _).2 ⟨β, hβ, b', c', sc', rfl⟩, core_arithmetic_prop_lem_3886 m.core_arithmetic_ne_zero_lem_468 m''.core_arithmetic_ne_zero_lem_468 (core_arithmetic_lt_lem_882 (core_arithmetic_ne_zero_lem_70.congr fun K _ =>
      (matrix_eq_lem_2044 _ _ _ _).trans (by rw [core_arithmetic_eq_lem_12144, core_arithmetic_eq_lem_12144]; rfl))),
    core_arithmetic_eq_lem_6744 abelian_heights_eq_lem_2914 m''.tgt d1 (e.trans d2.symm) (hb'.trans d3.symm) (hc'.trans core_arithmetic_le_lem_3474.symm)⟩
theorem core_arithmetic_eq_lem_3294 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (γ : IsMultiplicativeSpectrumPoint (g + r)) (hγ : MatrixLinearNs1276 γ) (h4 : TensorLiouvilleNs68 4 (artin_galois_mem_lem_1100 γ.1) 1)
    (hT : T ∈ absDef_574 g r) : TensorLiouvilleStruct16 (RingEquiv.refl ℂ) T (arithmeticAction γ.1 T) fun _ => γ.1 := by
  obtain ⟨polynomialRingsDef_1072, γ₀, -, -, e0, -⟩ := (log_sum_prod_exists_lem g r).2.2.1 γ hγ
  obtain ⟨δ, hδ, b, c, hc, e⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).1 polynomialRingsDef_1072
  obtain rfl : combinatoricsGraphDef_32 γ₀.1 = δ := by rw [← (((log_sum_prod_exists_lem g r).1 ℚ).2.2 δ hδ b c).1, ← e, e0]; rfl
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_eq_lem_11750 sqrtNormIntegralDef abelian_heights_eq_lem_2914 hT hδ b hc
  rw [← e, ← (sqrtNormIntegralDef _).1] at a1 a2 a3 polynomial_rings_le_lem_1128
  obtain ⟨κ, hκ, h⟩ := CoreArithmeticNs4000.core_arithmetic_ne_zero_lem_298 l1 sqrtNormIntegralDef γ₀ (τ := tau_2 T) hT.2 (CoreArithmeticNs4000.core_arithmetic_eq_lem_2592 l1 (N := 2) (Or.inl (e0 ▸ h4)))
  have q0 : coeff_deg_sum_mem_lem (combinatoricsGraphDef_32 γ₀.1) = polynomial_rings_eq_of_matrix_lem_166 γ₀.1 := matrix_eq_lem_1250 _
  have e1 : polynomial_rings_eq_of_matrix_lem_166 (witt_subspace_eq_lem_2272 γ.1) = ArtinGaloisNs2546 (J (Fin g) ℤ) (polynomial_rings_eq_of_matrix_lem_166 γ₀.1) (coeff_deg_sum_mem_lem b) (coeff_deg_sum_mem_lem c) := by
    rw [← q0, ← core_arithmetic_eq_lem_12144, ← e]; exact congrArg witt_subspace_eq_lem_2272 (matrix_eq_lem_1250 γ.1).symm
  refine core_arithmetic_prop_lem_2658 l1 mvpoly_poly_eq_lem_1986 hT a1 ⟨CoreArithmeticNs4000.linear_recurrence_eq_of_matrix_lem_8 ?_ ⟨κ, hκ, fun y => ?_⟩, fun _ j => funext fun a => ?_⟩
  · have := congrArg witt_subspace_eq_lem_2272 (SymplecticGroup.mem_iff'.1 γ.2)
    rwa [core_arithmetic_eq_lem_21892, core_arithmetic_eq_lem_21892, abs_iff_lem_42] at this
  · rw [a2, a3, polynomial_rings_le_lem_1128, e1, q0, ArtinGaloisNs2546, CoreArithmeticNs4000.core_arithmetic_eq_of_matrix_lem_810 matrix_linear_eq_lem_12874 (by
      rw [← CoreArithmeticNs4000.matrix_eq_lem_1354, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 γ₀.2]), ← (sqrtNormIntegralDef _).1, CoreArithmeticNs3092, CoreArithmeticNs3092, CoreArithmeticNs4000.complex_analytic_eq_of_matrix_lem,
      CoreArithmeticNs4000.complex_analytic_eq_of_matrix_lem, h]
    ring
  · refine Int.cast_injective (α := ℂ) ((congrFun (congrFun e1 _) a).trans ((congrFun (CoreArithmeticNs4000.core_arithmetic_prop_of_matrix_lem_30 _ _ _ _ _ j) a).trans ?_))
    simp [Pi.single_apply]
theorem core_arithmetic_exists_of_matrix_lem_8 (l1 : coefficientNorm) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (m : TensorLiouvilleStruct16 σ T T' u) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℤ) :
    ∃ u', TensorLiouvilleStruct16 σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, artin_galois_mem_lem_1100 (u' N) = artin_galois_mem_lem_1100 (u N) ∧ (u' N).submatrix (matrix_linear_eq_lem_9940 g r' ∘ .inl) (matrix_linear_eq_lem_9940 g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (matrix_linear_eq_lem_9940 g r ∘ .inl) (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inr) * D := by
  have X := IsMatrixLinearLePred76 mvpoly_poly_eq_lem_1986 m
  obtain ⟨κ, V⟩ := X.am.val
  obtain ⟨-, h, l⟩ := X.artinGaloisDef_58 (schemesCurvesDef_320 l1 m.pure.tgt) V
  have p : ∀ T ∈ absDef_574 g r, _ := fun T hT => (abelian_heights_eq_lem_2914 g r').2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T * submoduleMatrixMatrixDef_2 (D.map Int.cast))
    ((matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (D.map Int.cast)))ᵀ * matrixLinearDef_1370 T * matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (D.map Int.cast))) (by
      simp [IsSymm, ((abelian_heights_eq_lem_2914 g r).1 T hT).2.1.eq, Matrix.mul_assoc])
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, -⟩ := p T m.src
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := p T' m.tgt
  obtain ⟨k, M⟩ := CoreArithmeticNs4000.core_arithmetic_eq_of_matrix_lem_290 h (schemesCurvesDef_320 l1 m.pure.tgt) V.1 (fun N N' a b => by
      have x : CoreArithmeticNs4000.IsMatrixMatrixMemPred N (matrixDef_610 (witt_subspace_eq_lem_2272 (u N))) (matrixDef_610 (witt_subspace_eq_lem_2272 (u N'))) := fun i j => X.am.core_arithmetic_ne_zero_lem_468 N N' a b _ _
      have y : CoreArithmeticNs4000.IsMatrixMatrixMemPred N (IsMatrixIffPred2 (witt_subspace_eq_lem_2272 (u N))) (IsMatrixIffPred2 (witt_subspace_eq_lem_2272 (u N'))) := fun i j => X.am.core_arithmetic_ne_zero_lem_468 N N' a b _ _
      simp only [ideal_matrix_prime_iff_lem_2, Matrix.map_mul, ideal_matrix_prime_iff_lem_2.1 x, ideal_matrix_prime_iff_lem_2.1 y, and_self])
    (fun N hN => by
      obtain ⟨-, -, -, -, x⟩ := X.sum_exists_of_lin_indep_lem matrix_linear_eq_lem_12874 hN
      have := core_arithmetic_prop_of_matrix_lem_130 x D
      simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, transpose_mul, transpose_transpose,
        Matrix.mul_assoc] using this) (l.pull D)
  refine ⟨_, core_arithmetic_eq_lem_7720 l1 mvpoly_poly_eq_lem_1986 a1 c1 (by rw [IsZmodEqPred, a2, a3, polynomial_rings_le_lem_1128, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, matrix_eq_lem_692, matrix_eq_lem_692, matrix_eq_lem_1002, matrix_eq_lem_1250]; exact M),
    fun N => ⟨by rw [matrix_linear_exists_lem_938, matrix_linear_exists_lem_938, core_arithmetic_eq_lem_20586]; rfl, ?_⟩⟩
  exact (congrArg matrixDef_610 (core_arithmetic_eq_lem_20586 _)).trans rfl

end OptimalSubvarieties.G
