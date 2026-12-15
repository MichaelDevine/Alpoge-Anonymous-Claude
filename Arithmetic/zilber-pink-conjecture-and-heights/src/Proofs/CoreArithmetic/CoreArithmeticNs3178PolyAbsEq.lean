import Proofs.MatrixLinear.CoreArithmeticNs3178MvpolyPoly720
import Proofs.MatrixLinear.MatrixLinearNs2118CoreArithmeticIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs3178
open Matrix MatrixLinearNs2372 CoreArithmeticNs170
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 CoreArithmeticNs4008 SchemesCurvesNs450 Pair IsMatrixMatrixExistsPred24)
open CoreArithmeticNs3740 (matrixDef_582 AbelianHeightsNs490 euclid_norm_eq_lem_8 MatrixLinearNs974 ConvexMeasureNs1758 core_arithmetic_le_lem_14 MatrixLinearNs1120 CoreArithmeticNs82 matrixMatrixDef_106)
variable {m g g' X Y B : ℕ} {D : PolynomialRingsNs280} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a e' e₂ : CoreArithmeticNs1920 m ℚ} {z : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ}
  {x x' y : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℚ} {i : Fin 2} {l l' : CoreArithmeticNs1920 D.n ℚ} {S T : Matrix (artinGaloisDef_1040 g) (Fin m ⊕ artinGaloisDef_1040 g') ℚ}
  {S' T' : Matrix (Fin m ⊕ artinGaloisDef_1040 g') (artinGaloisDef_1040 g) ℚ} {σ : ArtinGaloisNs1088 g'} {h k : CoreArithmeticNs1920 D.n ℝ}
variable (R : CoreArithmeticNs3162 ρ ψ a z y t e X q) (V : ConvexMeasureSitesNs ρ ψ a e' z e y q i l) (F : CoreArithmeticNs2796 ψ e' S S') (hσ : σ ∈ absDef_314 g')
include R
theorem poly_abs_eq_lem_4 {A : CoreArithmeticNs1920 m ℝ} (u : A * artin_galois_iff_lem_86 a = artin_galois_iff_lem_86 a * A) (v : ∀ x, A * combinatoricsGraphDef_26 ρ x = combinatoricsGraphDef_26 ρ (k *ᵥ x) * A) (w : SchemesCurvesNs116 ρ ψ a h (e i) e')
    (w' : SchemesCurvesNs116 ρ ψ a (k * h) (e i) e₂) : artin_galois_iff_lem_86 e₂ * A = A * artin_galois_iff_lem_86 e' := by
  have p := R.pair.1
  obtain ⟨A₁, a1, mvpoly_poly_eq_lem_1986⟩ := w
  obtain ⟨A₂, a2, polynomial_rings_eq_lem_4406⟩ := w'
  have core_arithmetic_le_lem_2850 := (det_abs_eq_lem_8 p a2).2.1
  obtain ⟨c, hc⟩ : ∃ c, A₂ * c = A * A₁ := ⟨A₂⁻¹ * (A * A₁), by rw [← mul_assoc, core_arithmetic_le_lem_2850, one_mul]⟩
  have U := IsUnit.of_mul_eq_one _ core_arithmetic_le_lem_2850
  have := linear_recurrence_eq_of_matrix_lem_16 ((card_exists_lem_12 _ _).symm.trans ((congrArg artin_galois_iff_lem_86 (p.inv i).2.2.2.2.2.1.symm).trans (card_exists_lem_12 _ _))) (matrix_linear_mem_lem_1220 (A := c) R.convex_measure_eq_lem_564
    (U.mul_left_cancel (by rw [← mul_assoc, hc, mul_assoc, a1.2.1, ← mul_assoc, u, ← mul_assoc, a2.2.1, mul_assoc, mul_assoc, hc]))
    fun x => U.mul_left_cancel (by
      rw [← mul_assoc, hc, mul_assoc, a1.2.2, ← mul_assoc, v, ← mul_assoc, a2.2.2, mul_assoc, mul_assoc, hc, mulVec_mulVec]))
  exact (IsUnit.of_mul_eq_one _ (det_abs_eq_lem_8 p a1).2.1).mul_right_cancel (by
    rw [mul_assoc, ← hc, ← mul_assoc, polynomial_rings_eq_lem_4406, mul_assoc, this, ← mul_assoc, hc, mul_assoc, mul_assoc, mvpoly_poly_eq_lem_1986])
include V F hσ
theorem artinGaloisDef_1432 (V' : ConvexMeasureSitesNs ρ ψ a e₂ z e y q i l') (F' : CoreArithmeticNs2796 ψ e₂ T T') (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (hx' : k *ᵥ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l')) (d : AbelianHeightsNs490 Y T)
    (d' : AbelianHeightsNs490 Y S') (b : AbelianHeightsNs490 Y e') {A : CoreArithmeticNs1920 m ℤ} (o : A.det ≠ 0) (s : (ψ⁻¹ * (submoduleDef_248 A)ᵀ * ψ * submoduleDef_248 A).trace + (g' + g' : ℕ) ≤ Y)
    (u : submoduleDef_248 A * a = a * submoduleDef_248 A) (v : ∀ x, artin_galois_iff_lem_86 (submoduleDef_248 A) * combinatoricsGraphDef_26 ρ x = combinatoricsGraphDef_26 ρ (k *ᵥ x) * artin_galois_iff_lem_86 (submoduleDef_248 A)) (w : SchemesCurvesNs116 ρ ψ a h (e i) e')
    (w' : SchemesCurvesNs116 ρ ψ a (k * h) (e i) e₂) (hB : (Y + 2) ^ 3 ≤ B) : ∃ φ, MatrixLinearNs1120 B (core_arithmetic_eq_lem_246 ρ z S S' σ x) (core_arithmetic_eq_lem_246 ρ z T T' σ (k *ᵥ x)) φ := by
  have p := R.pair.1
  have zmodZmodDef_140 : AbelianHeightsNs490 1 (submoduleDef_248 A) := val_iff_lem_124.2 ⟨1, one_pos, le_rfl, by rw [Nat.cast_one, one_smul]; exact submoduleDef_176 A⟩
  replace o : IsUnit (submoduleDef_248 A).det := ((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 o)).isUnit
  generalize submoduleDef_248 A = A at *
  replace u := (card_exists_lem_12 _ _).symm.trans ((congrArg artin_galois_iff_lem_86 u).trans (card_exists_lem_12 _ _))
  have c : e₂ * A = A * e' := matrix_inj_eq_lem_40 ((card_exists_lem_12 _ _).trans ((poly_abs_eq_lem_4 R u v w w').trans (card_exists_lem_12 _ _).symm))
  have j : artin_galois_iff_lem_86 A * matrixDef_326 ρ z x = matrixDef_326 ρ z (k *ᵥ x) * artin_galois_iff_lem_86 A := by
    simp only [matrixDef_326, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, v, linear_recurrence_eq_of_matrix_lem_16 u p.cm.2.2.2.2.2.1]
  have derivMvpolyPolyDef_2 : MatrixLinearNs1012 ψ A (ψ⁻¹ * Aᵀ * ψ) := by rw [MatrixLinearNs1012, mul_assoc, mul_nonsing_inv_cancel_left _ _ p.cm.2.1.isUnit]
  have mvpoly_poly_eq_lem_1066 := (V.mv x hx).2.2.1
  have tr := poly_tot_deg_mem_of_mvpoly_lem (mvpolyPolyIdealDef_138 R hx.1) (mvpolyPolyIdealDef_138 R hx'.1) (matrix_linear_eq_lem_4634 j) derivMvpolyPolyDef_2.r ((card_exists_lem_12 _ _).symm.trans (congrArg artin_galois_iff_lem_86 V.id.1)) V.id.2.1.r
    (mvpoly_poly_eq_lem_1066.smul_right _).exp_right
  rw [← card_exists_lem_12, ← card_exists_lem_12, matrix_linear_eq_lem_12836, matrix_linear_eq_lem_12836, Rat.cast_le] at tr
  refine ⟨_, det_abs_exists_lem_2 R V F hσ V' F' hσ hx hx' d d' (φ := fromBlocks (A * e') 0 0 1) (φ' := fromBlocks A⁻¹ 0 0 1)
    (matrix_linear_eq_of_matrix_lem_100 (one_mul Y ▸ matrix_eq_lem_466 zmodZmodDef_140 b) matrix_linear_mem_lem_1776) (by simp [fromBlocks_multiply, nonsing_inv_mul_cancel_left _ _ o])
    (by simp [fromBlocks_multiply, ← c, ← mul_assoc, V'.id.1]) (by simp [fromBlocks_multiply, mul_assoc, V.id.1]) ?_
    ((derivMvpolyPolyDef_2.mul V.id.2.1).matrixLinearDef_486 MatrixLinearNs1012.mvpoly_poly_eq_lem) (le_trans ?_ ((add_le_add_left tr _).trans s)) hB⟩
  · rw [show sumDef (fromBlocks (A * e') 0 0 (1 : AbelianHeightsNs14 g' ℚ)) = fromBlocks (artin_galois_iff_lem_86 (A * e')) 0 0 1 by simp [fromBlocks_map, artin_galois_iff_lem_86], card_exists_lem_12]
    simp [fromBlocks_multiply, mul_assoc, mvpoly_poly_eq_lem_1066.eq, ← mul_assoc (artin_galois_iff_lem_86 A), j]
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_one, matrix_linear_eq_of_matrix_lem_322, trace_one, Fintype.card_sum, Fintype.card_fin]
    rw [mul_assoc e', trace_mul_comm e', mul_assoc, mul_assoc A, V.id.1, ← mul_assoc]
theorem sum_exists_lem_6 (d : AbelianHeightsNs490 Y S) (d' : AbelianHeightsNs490 Y S') {A : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (hA : A ⊆ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) {d₀ : ℕ} (d0 : 0 < d₀)
    (matrixLinearDef_1608 : ∀ (N : ℕ) (G : CoreArithmeticNs1920 m ℤ), 0 < N → ∀ x ∈ A, ∀ x' ∈ A, MatrixLinearNs774 (d₀ * N) G 1 → (submoduleDef_248 G)ᵀ * ψ * submoduleDef_248 G = ψ → submoduleDef_248 G * (1 - e') = 1 - e' →
      artin_galois_iff_lem_86 (submoduleDef_248 G) * (matrixDef_326 ρ z x * artin_galois_iff_lem_86 e') = matrixDef_326 ρ z x' * artin_galois_iff_lem_86 e' * artin_galois_iff_lem_86 (submoduleDef_248 G) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ ∧ PureShimura.arithmeticAction γ '' A = A ∧
        PureShimura.arithmeticAction γ x = x' ∧ ∀ y, coreArithmeticDef_224 l y = y → artin_galois_iff_lem_86 (submoduleDef_248 G) * (matrixDef_326 ρ z y * artin_galois_iff_lem_86 e') = matrixDef_326 ρ z (PureShimura.arithmeticAction γ y) * artin_galois_iff_lem_86 e' * artin_galois_iff_lem_86 (submoduleDef_248 G)) :
    ∃ d ≤ d₀ * (Y * Y) * (8 * g' + 1), CoreArithmeticNs82 D l (core_arithmetic_eq_lem_246 ρ z S S' σ) D.core_arithmetic_eq_of_matrix_lem_476 A d := by
  obtain ⟨n, n0, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := matrix_linear_prop_of_matrix_lem_20 d d'
  refine ⟨d₀ * n * (8 * g' + 1), by gcongr, by positivity, fun N MatrixLinearNs996 _ x hx x' hx' δ cg w => ?_⟩
  have G : CoreArithmeticNs2796 (artin_galois_iff_lem_86 ψ) (artin_galois_iff_lem_86 e') (sumDef S) (sumDef S') := F.map (Rat.castHom ℝ)
  have ok := fun {y} => matrix_linear_mem_lem_1384 (x := y) R V F hσ
  have ac : ∀ τ ∈ absDef_314 g, MatrixLinearNs2372.arithmeticAction δ.1 τ ∈ absDef_314 g ∧ sumDef (submoduleDef_248 δ.1) * artinGaloisDef_132 τ = artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction δ.1 τ) * sumDef (submoduleDef_248 δ.1) := fun τ h =>
    (show CoreArithmeticNs4000.artin_galois_iff_lem_86 δ.1 = sumDef (submoduleDef_248 δ.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm) ▸ CoreArithmeticNs4000.core_arithmetic_mem_lem_172 abelian_heights_eq_lem_1568 δ h
  have c1 := (ac _ (ok (hA hx)).1).2
  rw [← w] at c1
  choose K hK using cg
  have eK : submoduleDef_248 δ.1 - 1 = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • (n : ℚ) • submoduleDef_248 (of K) := Matrix.ext fun a b => by
    have := congrArg (Int.cast : ℤ → ℚ) (hK a b)
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply, map_apply, of_apply, smul_eq_mul, eq_intCast] at this ⊢
    push_cast at this ⊢
    rw [this]; ring
  have sp : (submoduleDef_248 δ.1)ᵀ * J (Fin g) ℚ * submoduleDef_248 δ.1 = J (Fin g) ℚ := by
    rw [← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 δ.2]
  have core_arithmetic_iff_lem_206 : submoduleDef_248 δ.1 * submoduleDef_248 δ⁻¹.1 = 1 := Matrix.map_mul.symm.trans (by
    rw [show δ.1 * δ⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel δ), Matrix.map_one _ (map_zero _) (map_one _)])
  generalize submoduleDef_248 δ⁻¹.1 = Δ' at core_arithmetic_iff_lem_206
  generalize submoduleDef_248 δ.1 = Δ at *
  have derivMvpolyPolyDef_2 : MatrixLinearNs1012 (J (Fin g) ℚ) Δ Δ' := by rw [MatrixLinearNs1012, ← congrArg (· * Δ') sp, mul_assoc, core_arithmetic_iff_lem_206, mul_one]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = mvpolyPolyDef_720 S S' (0, 1) := ⟨_, rfl⟩
  have ae : MatrixLinearNs1012 (J (Fin g) ℚ) ε ε := hε ▸ F.matrix_linear_eventually_lem_2 F (MatrixLinearNs1012.matrixLinearDef_486 (M := 0) (M' := 0) (by simp [MatrixLinearNs1012]) MatrixLinearNs1012.mvpoly_poly_eq_lem)
  have core_arithmetic_eq_lem_17194 : (ε * ε).trace = 2 * g' := by rw [hε, coeff_eq_lem_698 F, matrix_linear_eq_lem_2546 F]; simp [two_mul]
  have matrixDef_896 : Z ((n : ℚ) • ε) := hε ▸ polynomial_rings_not_lem_24 _ (Z.matrixLinearDef_486 (fun _ _ => zero_mem _) matrix_linear_mem_lem_1776)
  have ce : ∀ y ∈ A, ∀ y' ∈ A, sumDef ε * artinGaloisDef_132 (core_arithmetic_eq_lem_246 ρ z S S' σ y) = artinGaloisDef_132 (core_arithmetic_eq_lem_246 ρ z S S' σ y') * sumDef ε := fun y u y' v => by
    rw [(ok (hA u)).2, (ok (hA v)).2, hε, sumDef, core_arithmetic_ne_zero_lem_680, coeff_eq_lem_698 G, coeff_eq_lem_698 G, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _), zero_mul, zero_mul, mul_zero, one_mul, mul_one]
  have lt : 4 * (2 * g' : ℚ) < ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) ^ 2 := by
    have : 8 * g' + 1 ≤ d₀ * N * (8 * g' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact_mod_cast (by nlinarith : 4 * (2 * g') < (d₀ * N * (8 * g' + 1)) ^ 2)
  have e1 : Δ * ε = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [sumDef, Matrix.map_mul, mul_assoc, ce x hx x hx, ← mul_assoc, c1, mul_assoc]) (ce x hx x' hx')
    (by rw [← sub_one_mul, eK, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm]) ((submoduleDef_176 _).mul matrixDef_896) (by
      rw [matrix_linear_eq_lem_9482 (derivMvpolyPolyDef_2.mul ae), mul_assoc, ← mul_assoc Δ', mul_eq_one_comm.1 core_arithmetic_iff_lem_206, one_mul, core_arithmetic_eq_lem_17194]) (by rw [matrix_linear_eq_lem_9482 ae, core_arithmetic_eq_lem_17194]) lt
  have e2 : ε * Δ = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [sumDef, Matrix.map_mul, mul_assoc, c1, ← mul_assoc, ce x' hx' x' hx', mul_assoc]) (ce x hx x' hx')
    (by rw [← mul_sub_one, eK, mul_smul_comm, mul_smul_comm, ← smul_mul_assoc]) (matrixDef_896.mul (submoduleDef_176 _)) (by
      rw [matrix_linear_eq_lem_9482 (ae.mul derivMvpolyPolyDef_2), ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, core_arithmetic_iff_lem_206, one_mul, core_arithmetic_eq_lem_17194]) (by rw [matrix_linear_eq_lem_9482 ae, core_arithmetic_eq_lem_17194]) lt
  obtain ⟨g₀, b, c, f, hg⟩ : ∃ g₀ b c f, S' * Δ * S = fromBlocks g₀ b c f := ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have s1 : ε * S = S * fromBlocks (0 : CoreArithmeticNs1920 m ℚ) 0 0 (1 : AbelianHeightsNs14 g' ℚ) := by
    rw [hε, sum_eq_lem_1106, Matrix.mul_assoc, F.e, Matrix.mul_assoc]; simp [fromBlocks_multiply]
  have s2 : S' * ε = fromBlocks (0 : CoreArithmeticNs1920 m ℚ) 0 0 (1 : AbelianHeightsNs14 g' ℚ) * S' := by
    rw [hε, sum_eq_lem_1106, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.e]; simp [fromBlocks_multiply]
  have f1 : fromBlocks g₀ b c f * fromBlocks (0 : CoreArithmeticNs1920 m ℚ) 0 0 (1 : AbelianHeightsNs14 g' ℚ) = fromBlocks e' 0 0 1 * fromBlocks (0 : CoreArithmeticNs1920 m ℚ) 0 0 (1 : AbelianHeightsNs14 g' ℚ) := by
    rw [← hg, ← F.e, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← s1, ← Matrix.mul_assoc Δ, e1]
  have f2 : fromBlocks (0 : CoreArithmeticNs1920 m ℚ) 0 0 (1 : AbelianHeightsNs14 g' ℚ) * fromBlocks g₀ b c f = fromBlocks (0 : CoreArithmeticNs1920 m ℚ) 0 0 (1 : AbelianHeightsNs14 g' ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc S' ε, e2]
  have linear_recurrence_eq_lem_228 : fromBlocks g₀ b c f * fromBlocks e' 0 0 1 = fromBlocks g₀ b c f := by rw [← hg, Matrix.mul_assoc, F.core_arithmetic_mem_lem_6]
  have linear_recurrence_eq_lem_836 : fromBlocks e' 0 0 1 * fromBlocks g₀ b c f = fromBlocks g₀ b c f := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.r]
  have linear_recurrence_eq_lem_360 : (fromBlocks g₀ b c f)ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks g₀ b c f =
      fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, transpose_mul, transpose_mul, Matrix.mul_assoc Sᵀ, Matrix.mul_assoc Δᵀ, F.a, ← Matrix.mul_assoc _ S',
      ← neg_neg (_ * S'), ← F.b, ← congrArg (fun M => -(Sᵀ * M) * S) sp]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S S', F.i, Matrix.one_mul]
  have linear_recurrence_iff_lem_14 : Δ = S * fromBlocks g₀ b c f * S' := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.i, Matrix.one_mul, Matrix.mul_assoc, F.i, Matrix.mul_one]
  obtain ⟨K₁, linear_recurrence_eq_lem_486⟩ := Z.ex (A := ((n : ℚ) • (S' * submoduleDef_248 (of K) * S)).toBlocks₁₁) fun a b => convexMeasureDef_106 _ (submoduleDef_176 _) _ _
  have matrix_linear_eq_zero_lem_944 : submoduleDef_248 (1 + (d₀ * N * (8 * g' + 1)) • K₁) = g₀ + (1 - e') := by
    have := congrArg (fun M => (S' * M * S).toBlocks₁₁) eK
    simp only [Matrix.mul_sub, Matrix.sub_mul, hg, Matrix.mul_one, F.e, Matrix.mul_smul, Matrix.smul_mul] at this
    rw [add_sub_left_comm, show g₀ - e' = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • submoduleDef_248 K₁ from linear_recurrence_eq_lem_486 ▸ this, Nat.cast_smul_eq_nsmul]
    exact (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_nsmul]; rfl)
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    fromBlocks_inj] at f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836
  obtain ⟨-, rfl, -, rfl⟩ := f1
  obtain ⟨-, -, rfl, -⟩ := f2
  replace linear_recurrence_eq_lem_360 : g₀ᵀ * ψ * g₀ = ψ * e' := by simpa [fromBlocks_multiply, fromBlocks_transpose] using linear_recurrence_eq_lem_360
  have complexAnalyticDef_42 := V.id.1
  have g1 : artin_galois_iff_lem_86 g₀ * artin_galois_iff_lem_86 e' = artin_galois_iff_lem_86 g₀ := (card_exists_lem_12 _ _).symm.trans (congrArg artin_galois_iff_lem_86 linear_recurrence_eq_lem_228.1)
  have g2 : artin_galois_iff_lem_86 e' * artin_galois_iff_lem_86 g₀ = artin_galois_iff_lem_86 g₀ := (card_exists_lem_12 _ _).symm.trans (congrArg artin_galois_iff_lem_86 linear_recurrence_eq_lem_836.1)
  have eq : ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ∀ y' ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), sumDef Δ * artinGaloisDef_132 (core_arithmetic_eq_lem_246 ρ z S S' σ y) = artinGaloisDef_132 (core_arithmetic_eq_lem_246 ρ z S S' σ y') * sumDef Δ ↔
      artin_galois_iff_lem_86 (g₀ + (1 - e')) * (matrixDef_326 ρ z y * artin_galois_iff_lem_86 e') = matrixDef_326 ρ z y' * artin_galois_iff_lem_86 e' * artin_galois_iff_lem_86 (g₀ + (1 - e')) := fun y u y' v => by
    have c := (V.mv y u).2.2.1.eq
    rw [(ok u).2, (ok v).2, linear_recurrence_iff_lem_14, ← sum_eq_lem_1106, sumDef, core_arithmetic_ne_zero_lem_680, coeff_eq_lem_698 G, coeff_eq_lem_698 G, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one,
      matrix_iff_lem_124 G, show g₀.map (Rat.castHom ℝ) = artin_galois_iff_lem_86 g₀ from rfl, g1, mul_assoc (matrixDef_326 ρ z y'), g2, ← mul_assoc, g2, mul_assoc (artin_galois_iff_lem_86 g₀), ← c, ← mul_assoc,
      ← mul_assoc (artin_galois_iff_lem_86 (_ + _)), mul_assoc (matrixDef_326 ρ z y'), ← card_exists_lem_12 (_ + _), ← card_exists_lem_12 _ (_ + _), add_mul, mul_add, sub_mul, mul_sub, complexAnalyticDef_42, linear_recurrence_eq_lem_228.1,
      linear_recurrence_eq_lem_836.1, one_mul, mul_one, sub_self, add_zero, g1, ← mul_assoc (artin_galois_iff_lem_86 e'), (V.mv y' v).2.2.1.eq, mul_assoc, mul_assoc, ← mul_assoc (artin_galois_iff_lem_86 e'),
      g2, g1]
  obtain ⟨γ, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106⟩ := matrixLinearDef_1608 N _ MatrixLinearNs996 x hx x' hx' (fun a b => ⟨(8 * g' + 1) * K₁ a b, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; push_cast; ring⟩) (by
      rw [matrix_linear_eq_zero_lem_944, transpose_add, add_mul, (MatrixLinearNs1012.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 V.id.2.1 :), add_mul, mul_add, linear_recurrence_eq_lem_360, ← linear_recurrence_eq_lem_836.1, transpose_mul, mul_assoc g₀ᵀ, V.id.2.1]
      simp [mul_assoc, mul_add, mul_sub, sub_mul, complexAnalyticDef_42, ← mul_assoc e' e'])
    (by rw [matrix_linear_eq_zero_lem_944, add_mul, mul_sub, linear_recurrence_eq_lem_228.1, mul_one, sub_self, zero_add, (IsIdempotentElem.one_sub complexAnalyticDef_42).eq])
    (matrix_linear_eq_zero_lem_944 ▸ (eq x (hA hx) x' (hA hx')).1 c1)
  refine ⟨γ, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, fun y u => ?_⟩
  have v : PureShimura.arithmeticAction γ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := ⟨(((L.card_abs_eq_lem_4 D N).1 γ).1 m1).1.2.le ⟨y, u.1, rfl⟩, show coreArithmeticDef_224 l _ = _ by
    rw [← MatrixLinearNs2118.matrix_eq_lem_1854, ← MatrixLinearNs2118.matrix_linear_eq_of_matrix_lem_776, ← log_sum_prod_exists_lem, MatrixLinearNs2118.matrix_linear_eq_of_matrix_lem_776, show coreArithmeticDef_224 l y = y from u.2]⟩
  exact (matrix_linear_eq_lem_7998 g).2.1 (ok v).1 (ac _ (ok u).1).1 (((IsUnit.of_mul_eq_one _ core_arithmetic_iff_lem_206).map (Rat.castHom ℝ).mapMatrix).mul_right_cancel
    (((eq y u _ v).2 (matrix_linear_eq_zero_lem_944 ▸ val_fld_5106 y u.2)).symm.trans (ac _ (ok u).1).2))

end PureShimura.MatrixLinearNs1676.CoreArithmeticNs3178
