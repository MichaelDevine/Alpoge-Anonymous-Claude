import Proofs.CombinatoricsGraph.USumNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix PureShimura.L
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint IsPolynomialRingsNeZeroPred)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 CoreArithmeticNs2402 Dual CoreArithmeticNs632 MatrixLinearNs466 matrixLinearDef_1292 submodule_iff_lem_102 tensor_liouville_eventually_of_submodule_lem submodule_le_lem_34 tensor_liouville_mem_lem_48 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836 CombinatoricsGraphNs324 ideal_eq_lem_78 artin_galois_exists_of_prod_lem)
open scoped N.CoreArithmeticNs3758
variable {n : ℕ} {D : PolynomialRingsNs280}

theorem matrix_eq_lem_926 (γ : matrixLinearDef_768 n) : artin_galois_iff_lem_86 (matrixMatrixDef_106 γ) = artinGaloisDef_1108 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem card_exists_lem_12 (A B : CoreArithmeticNs1920 n ℚ) : artin_galois_iff_lem_86 (A * B) = artin_galois_iff_lem_86 A * artin_galois_iff_lem_86 B := matrix_eq_lem_2850 A B

theorem card_exists_lem {Γ : Subgroup (matrixLinearDef_768 D.n)} {Y : ℕ} (v : ConvexMeasureCellNs8 D Γ Y) : ∃ R : Finset (matrixLinearDef_768 D.n), R.card ≤ Y ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ δ ∈ R,
    δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ δ * γ ∈ Γ := by
  classical
  have : Finite (D.core_arithmetic_eq_of_matrix_lem_476 3 ⧸ Γ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 3)) := Nat.finite_of_card_ne_zero v.2.1.ne'
  have := Fintype.ofFinite (D.core_arithmetic_eq_of_matrix_lem_476 3 ⧸ Γ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 3))
  exact ⟨Finset.univ.image fun q : D.core_arithmetic_eq_of_matrix_lem_476 3 ⧸ Γ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 3) => (q.out⁻¹).1,
    Finset.card_image_le.trans ((Finset.card_univ.trans Nat.card_eq_fintype_card.symm).trans_le v.2.2), fun γ m =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), Subtype.prop _,
      by simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul] using
        QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := Γ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 3)) (QuotientGroup.mk ⟨γ, m⟩))⟩⟩

theorem combinatorics_graph_exists_lem_424 (w : IsConvexMeasureExistsPred44) : ComplexAnalyticNs36 fun c D X => 0 < c ∧ ∀ Z y, MatrixLinearReductionNs D Z y → ∃ P, MatrixLinearNs1958 D y P ((X + Z + 2) ^ c) := fun n =>
  let ⟨c, w⟩ := w n
  ⟨c + 1, fun D X l s d => ⟨c.succ_pos, fun Z y k =>
    have Y : (2 : ℝ) ≤ X + Z + 2 := le_add_of_nonneg_left (by positivity)
    (w D X l s d 3 Z y k).1.imp fun P a => ⟨k.1, Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero), fun i => by
      rw [matrix_linear_mem_lem_56, ← matrix_linear_eq_zero_lem_976]
      exact (a i).trans (computable_le_lem_16 Y c.le_succ)⟩⟩⟩

theorem card_exists_lem_68 (l : D.n ≤ n) {T : ℝ} (t : 2 ≤ T) : ∃ s : Finset (CoreArithmeticNs1920 D.n ℚ × IsPolynomialRingsEqPred490 D.n ℝ),
    (s.card : ℝ) ≤ T ^ (e2 n + (complexAnalyticDef_42 n + 3 * n + 4 + 3) * (3 * (n * n))) ∧ ∀ (B : ℕ) α x P, B ≤ T → D.MatrixLinearNs62 D α → IsMatrixMatrixExistsPred24 B α →
      coreArithmeticDef_224 α x = x → MatrixLinearNs1958 D x P T → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ p ∈ s, p.1 * matrixMatrixDef_106 γ = matrixMatrixDef_106 γ * α ∧ coreArithmeticDef_224 p.1 p.2 = p.2 ∧ ConvexMeasureGenNs D (1 / B) p.2 (arithmeticAction γ x) := by
  classical
  obtain ⟨S, c1, c2⟩ := IsSubmoduleIffPred l t (A := {p : (CoreArithmeticNs1920 D.n ℚ × IsPolynomialRingsEqPred490 D.n ℝ) × matrixLinearDef_768 D.n × ℕ // MatrixLinearNs1958 D p.1.2 p.2.1 T ∧ N.MatrixLinearNs34 D (artin_galois_iff_lem_86 p.1.1) ∧
      artin_galois_iff_lem_86 p.1.1 *ᵥ p.1.2 = p.1.2 ∧ p.2.2 ≤ T ∧ ∀ i j, (p.1.1 i j).den ∣ p.2.2}) (ι := Fin 3 × Fin D.n × Fin D.n)
    (·.1.1.2) (·.1.2.1) (·.2.1) (fun a p => ![(a.1.2.2 : ℝ), (combinatoricsGraphDef_40 a.1.2.1).repr ((a.1.2.2 : ℝ) • artin_galois_iff_lem_86 a.1.1.1 *ᵥ combinatoricsGraphDef_40 a.1.2.1 p.2.1) p.2.2,
      T ^ (n + 2) * (combinatoricsGraphDef_40 a.1.2.1).repr a.1.1.2 p.2.1] p.1) (N := fun _ => T ^ (complexAnalyticDef_42 n + 3 * n + 4))
    (fun _ => pow_nonneg (by linarith) _) (by
      rintro ⟨⟨⟨α, x⟩, P, q⟩, s, a, e, b, -⟩ ⟨c, i, j⟩
      have k := combinatorics_graph_le_lem_3122 t q.cast_nonneg (b.trans_eq (pow_one T).symm)
      fin_cases c
      · exact matrixLinearDef_184 t k (by omega)
      · have := matrix_linear_exists_lem_320 a x (combinatoricsGraphDef_40 P i) (combinatoricsGraphDef_40 P i)
        rw [e] at this
        exact matrixLinearDef_184 t (s.mvpolyPolySuppDef_10 l ((matrix_linear_le_lem_2160 _ _).trans_le (artin_galois_le_lem_212 t k (this.trans_le (s.mvpoly_poly_eq_lem i)) ((matrix_linear_le_lem_368 s.1).complex_analytic_le_lem_20 _))) j) (by omega)
      · exact matrixLinearDef_184 t (s.IsConvexMeasureExistsPred2 l _ i) (by omega))
  refine ⟨S.image (·.1.1), (Nat.cast_le.2 Finset.card_image_le).trans (c1.trans ?_), fun B α x P b a ⟨q, q0, witt_subspace_eq_lem_336, d⟩ e s => ?_⟩
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact artin_galois_le_lem_212 t le_rfl (combinatorics_graph_le_lem_1974 t _ (by gcongr)) (by positivity)
  obtain ⟨⟨⟨⟨α', x'⟩, P', q'⟩, s', a', e', b', d'⟩, m, v, k⟩ := c2 ⟨((α, x), P, q), s, (det_mem_lem_34 a).1, e, (Nat.cast_le.2 witt_subspace_eq_lem_336).trans b, d⟩
  dsimp only at v
  have r := matrix_linear_eq_lem_4614 v
  refine ⟨_, v, _, Finset.mem_image_of_mem _ m, Matrix.map_injective (Rat.cast_injective (α := ℝ)) ((card_exists_lem_12 _ _).trans
    (.trans ?_ (card_exists_lem_12 _ _).symm)), e', s'.1, (ideal_eq_lem_78 _ _ _).ge.trans (abs_le_lem_2022 (r.2 x s.1) (P := P') (sq_nonneg _)
      (R := fun _ => T ^ (n + 2)) (fun i => ?_) fun i => ?_).1⟩
  · rw [matrix_eq_lem_926]
    refine toLin'.injective ((combinatoricsGraphDef_40 P).ext fun i => (combinatoricsGraphDef_40 P').ext_elem fun j => ?_)
    have linear_recurrence_eq_lem_486 : (q' : ℝ) = q := combinatorics_graph_eq_of_abs_lem_10 ⟨q', rfl⟩ ⟨q, rfl⟩ (k (0, i, j))
    have linear_recurrence_eq_lem_500 := combinatorics_graph_eq_of_abs_lem_10 (matrix_linear_eq_lem_2812 (matrix_linear_mem_lem_1806 d' (matrix_linear_exists_lem_610 i)) j) (matrix_linear_eq_lem_2812 (matrix_linear_mem_lem_1806 d (matrix_linear_exists_lem_610 i)) j) (k (1, i, j))
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, linear_recurrence_eq_lem_486] at linear_recurrence_eq_lem_500
    simp only [toLin'_apply, ← mulVec_mulVec, combinatorics_graph_eq_lem_1846, combinatorics_graph_lt_lem_786]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 q0.ne') linear_recurrence_eq_lem_500
  · rw [arithmeticAction, combinatorics_graph_lt_lem_786]
    exact k (2, i, i)
  · have constantZero : (0 : ℝ) < B := Nat.cast_pos.2 (q0.trans_le witt_subspace_eq_lem_336)
    rw [← combinatorics_graph_eq_lem_1846 (P := P), matrix_linear_exists_lem_320 r.1, one_div, inv_pow, le_inv_mul_iff₀ (pow_pos constantZero 2), ← pow_mul]
    exact (artin_galois_le_lem_212 t (combinatorics_graph_le_lem_3122 t constantZero.le (b.trans_eq (pow_one T).symm)) (absDef l t ((matrix_linear_le_lem_368 s.1).complex_analytic_le_lem_20 _) (s.mvpoly_poly_eq_lem i))
      (mul_nonneg (sq_nonneg _) ((matrix_linear_le_lem_368 s.1).complex_analytic_le_lem_20 _))).trans (computable_le_lem_16 t (by omega))

theorem card_le_of_mvpoly_poly_lem_20 (w : IsConvexMeasureExistsPred44) : TensorLiouvilleNs22 := fun n => by
  classical
  obtain ⟨c, w⟩ := combinatorics_graph_exists_lem_424 w n
  refine ⟨1 + c * (e2 n + (complexAnalyticDef_42 n + 3 * n + 4 + 3) * (3 * (n * n))), fun D X l s d Γ Y B v => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ B := B.cast_nonneg
  have t1 : (X + B + 2 : ℝ) ≤ (X + B + 2) ^ c := le_self_pow₀ (by linarith) c0.ne'
  obtain ⟨S, c1, c2⟩ := card_exists_lem_68 l (T := (X + B + 2) ^ c) (by linarith)
  obtain ⟨R, r1, r2⟩ := card_exists_lem v
  refine ⟨(R ×ˢ S).image fun p => (matrixMatrixDef_106 p.1 * p.2.1 * matrixMatrixDef_106 p.1⁻¹, arithmeticAction p.1 p.2.2), Finset.card_image_le.trans ?_, fun α x a b e k => ?_⟩
  · rw [← pow_mul] at c1
    rw [Finset.card_product, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (le_trans (by exact_mod_cast c1) (Nat.pow_le_pow_left (show X + B + 2 ≤ _ by omega) _))
  obtain ⟨P, u⟩ := w B x k
  obtain ⟨γ, g, p, m, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := c2 B α x P (by linarith) a b e u
  obtain ⟨δ, m', g', g2⟩ := r2 γ g
  have r := matrix_linear_eq_lem_4614 g'
  refine ⟨_, g2, _, Finset.mem_image_of_mem _ (Finset.mk_mem_product m' m), ?_, ?_, r.2 _ matrix_linear_eq_lem_9940, ?_⟩
  · show artinGaloisDef_1108 ℚ δ * p.1 * artinGaloisDef_1108 ℚ δ⁻¹ * artinGaloisDef_1108 ℚ (δ * γ) = artinGaloisDef_1108 ℚ (δ * γ) * α
    rw [mul_assoc, ← matrix_eq_lem_940, inv_mul_cancel_left, matrix_eq_lem_940, mul_assoc, mul_assoc]
    exact congrArg _ e1
  · show artin_galois_iff_lem_86 _ *ᵥ artinGaloisDef_1108 ℝ δ *ᵥ p.2 = artinGaloisDef_1108 ℝ δ *ᵥ p.2
    rw [card_exists_lem_12, card_exists_lem_12, matrix_eq_lem_926, matrix_eq_lem_926, mulVec_mulVec, mul_assoc, (matrix_linear_eq_lem_8980 δ).2, mul_one, ← mulVec_mulVec]
    exact congrArg _ e2
  · rw [← ideal_eq_lem_78, ← matrix_linear_exists_lem_320 r.1, mulVec_sub] at matrix_linear_eq_lem_662
    rw [← ideal_eq_lem_78, WittSubspaceNs26.core_arithmetic_eq_lem_24950]
    exact matrix_linear_eq_lem_662

theorem complex_analytic_eq_lem_220 : IsMatrixLinearEqPred1772 := fun _ => card_le_of_mvpoly_poly_lem_20

end PureShimura.CoreArithmeticNs3740.U
