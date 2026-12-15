import Proofs.MatrixLinear.ArtinGaloisNs1838Push
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.ArtinGaloisNs1838
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_eq_lem_2966 (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (b : MatrixLinearNs2262 g r ℚ) (s : MatrixLinearNs1734 r ℚ) : (combinatorics_graph_eq_lem_20 1 b s)⁻¹ = combinatorics_graph_eq_lem_20 1 (-b) (-s) := Matrix.inv_eq_right_inv (by
  rw [(((log_sum_prod_exists_lem g r).1 ℚ).2.2 1 (one_mem _) b s).2.1, Matrix.one_mul, Matrix.one_mul, add_neg_cancel, add_neg_cancel,
    core_arithmetic_eq_lem_25068, map_neg, matrix_linear_eq_zero_lem_718, neg_zero, smul_zero, add_zero]
  exact ((log_sum_prod_exists_lem g r).1 ℚ).2.1)
theorem matrix_linear_eq_lem_9864 (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (b : MatrixLinearNs2262 g r ℚ) {s : MatrixLinearNs1734 r ℚ} (hs : s.IsSymm) :
    combinatorics_graph_eq_lem_20 1 b s * IsConvexMeasureLtPred g r * (combinatorics_graph_eq_lem_20 1 b s)⁻¹ = linearRecurrenceDef 1 0 b ((2 : ℚ) • s) := by
  rw [IsConvexMeasureLtPred, matrix_linear_eq_lem_2780 log_sum_prod_exists_lem (one_mem _) b hs]
  simp only [Matrix.mul_zero, zero_add, one_smul, matrix_linear_eq_zero_lem_1008, mul_one]
theorem matrix_linear_exists_lem_1406 (sqrtNormIntegralDef : ArtinGaloisNs94) (m1 : IsMatrixLinearIffPred110) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (b : MatrixLinearNs2262 g r ℚ) {s : MatrixLinearNs1734 r ℚ}
    (hs : s.IsSymm) : tau_2 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b s) T) = tau_2 T ∧ polynomial_rings_eq_lem_2610 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b s) T) = polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b ∧
      matrixLinearDef_1370 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b s) T) = matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (polynomial_rings_eq_lem_2610 T)) := by
  obtain ⟨a1, a2, -⟩ := (abelian_heights_eq_lem_2914 g r).1 T hT
  have a3 := ((abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) (matrixLinearDef_1370 T) a2).2.2.2.2 1 (one_mem _) b s hs
  rw [show IsConvexMeasureExistsPred2 _ _ _ = T from a1, ((sqrtNormIntegralDef g).2.2.1 _).1, show toR (1 : AbelianHeightsNs14 g ℚ) = 1 from
    Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul] at a3
  have polynomial_rings_le_lem_1128 := ((abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b) _ (a2.add (((hs.map Rat.cast).add ((matrix_card_abs_le_lem_8 (submoduleMatrixMatrixDef_2 b) (polynomial_rings_eq_lem_2610 T) m1).smul
    (2 : ℝ)⁻¹)).map ofReal))).2
  rw [a3]
  exact ⟨polynomial_rings_le_lem_1128.1, polynomial_rings_le_lem_1128.2.1, polynomial_rings_le_lem_1128.2.2.1⟩
theorem matrix_linear_prop_lem_668 (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (val_fld_2816 : IsMatrixLinearMemPred62) {𝔨 𝔩 : Lie (g + r)} {b : MatrixLinearNs2262 g r ℚ} {s : MatrixLinearNs1734 r ℚ} (hs : s.IsSymm)
    (c : CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 b s) 𝔨 𝔩) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    (ArtinGaloisNs1668 𝔩 T → ArtinGaloisNs1668 𝔨 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 (-b) (-s)) T)) ∧ (ConvexMeasureNs1540 𝔩 T → ConvexMeasureNs1540 𝔨 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 (-b) (-s)) T)) :=
  have h := ((val_fld_2816 g r _ (matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) (-b) hs.neg)).2.2.2 𝔩 𝔨
    (matrix_eq_lem_2966 log_sum_prod_exists_lem b s ▸ artin_galois_eq_lem_822 (det_iff_lem_4 (matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) b hs)) c)).2.2 T hT
  ⟨h.1, h.2.1⟩
theorem matrix_linear_exists_lem_426 (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) : ∃ (γ₀ : IsMultiplicativeSpectrumPoint g) (b : MatrixLinearNs2262 g r ℚ) (s : MatrixLinearNs1734 r ℚ),
    combinatoricsGraphDef_32 γ₀.1 ∈ symplecticGroup (Fin g) ℚ ∧ s.IsSymm ∧ combinatoricsGraphDef_32 γ.1 = combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ₀.1) b s := by
  obtain ⟨h1, γ₀, -, -, h2, -⟩ := (log_sum_prod_exists_lem g r).2.2.1 γ h
  obtain ⟨γ', h3, b, s, hs, e⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).1 h1
  obtain rfl : combinatoricsGraphDef_32 γ₀.1 = γ' := by
    rw [← (((log_sum_prod_exists_lem g r).1 ℚ).2.2 γ' h3 b s).1, ← e, h2]
    rfl
  exact ⟨γ₀, b, s, h3, hs, e⟩
theorem card_abs_le_lem_108 (x y : MatrixLinearNs2262 g r ℤ) : matrixDef_370 ℚ (yᵀ * J (Fin g) ℤ * x - xᵀ * J (Fin g) ℤ * y) = matrixLinearDef_962 (abs_mem_lem_412 ℚ x) (abs_mem_lem_412 ℚ y) := by
  rw [map_sub, matrixLinearDef_962, ← abs_lt_lem_434 ℚ]
  exact congrArg₂ _ ((matrix_linear_eq_of_matrix_lem_492 ℚ _ _).trans (congrArg (· * _) (matrix_linear_eq_of_matrix_lem_492 ℚ _ _)))
    ((matrix_linear_eq_of_matrix_lem_492 ℚ _ _).trans (congrArg (· * _) (matrix_linear_eq_of_matrix_lem_492 ℚ _ _)))
theorem card_abs_le_lem_100 {x y : MatrixLinearNs2262 g r ℝ} {X Y : ℝ} (h : ∀ i j, |x i j| ≤ X) (h' : ∀ i j, |y i j| ≤ Y) (i j) :
    |matrixLinearDef_962 x y i j| ≤ 2 * (Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (artinGaloisDef_1040 g) * (X * Y))) := by
  have matrix_eq_zero_lem_168 : ∀ i j, |J (Fin g) ℝ i j| ≤ 1 := fun i j => by
    rw [← abs_lt_lem_434 ℝ]
    show |((J (Fin g) ℤ i j : ℤ) : ℝ)| ≤ 1
    exact_mod_cast abs_le_lem_1772 i j
  exact (abs_sub _ _).trans ((add_le_add (card_abs_le_of_matrix_lem_24 (card_abs_le_of_matrix_lem_24 (A := yᵀ) (fun i j => h' j i) matrix_eq_zero_lem_168) h i j)
    (card_abs_le_of_matrix_lem_24 (card_abs_le_of_matrix_lem_24 (A := xᵀ) (fun i j => h j i) matrix_eq_zero_lem_168) h' i j)).trans_eq (by ring))

theorem first (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (g r : ℕ) : ∃ f, Poly f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : IsMultiplicativeSpectrumPoint (g + r)) N, MatrixLinearNs1276 γ → CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔥 𝔪 → MatrixLinearNs1724 𝔪.toSubmodule N → ConvexMeasureNs1540 𝔥 T →
      ∃ (z : ℤ) (v : MatrixLinearNs2262 g r ℤ) (S : MatrixLinearNs1734 r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ linearRecurrenceDef (z : ℚ) 0 (abs_mem_lem_412 ℚ v) (abs_mem_lem_412 ℚ S) ∈ 𝔥 := by
  obtain ⟨f, pf, hf⟩ := matrix_linear_exists_of_submodule_matrix_lem (MatrixLinearNs258 (g := g) (r := r) m1 ⊤ ⊥ ⊤)
  refine ⟨_, (pf.comp (card_abs_le_lem_128 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)))).add (.const 1), fun 𝔥 𝔪 T γ N hγ val_lt_lem_128 hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(core_arithmetic_eq_lem_3184 _ 0 _ 0 (abs_mem_lem_412 ℚ 0) 0 (abs_mem_lem_412 ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (matrixDef_370 ℚ).map_zero, (matrixDef_370 ℚ).map_zero⟩, matrix_linear_eq_zero_lem_534 m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := matrix_linear_exists_lem_426 log_sum_prod_exists_lem hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := val_fld_4138 g r T hA.1
  have witt_subspace_eq_lem_336 := matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := det_exists_lem_54 (det_iff_lem_4 witt_subspace_eq_lem_336) 𝔥
  obtain ⟨v, S, h3, -⟩ := abs_le_of_sum_lem m1 log_sum_prod_exists_lem (one_mem _) v₀ h1 hA.2.1 c1 (((val_fld_5106 g r).2.2 _ ((val_fld_1812 g r T hA.1).2.2.2 _ witt_subspace_eq_lem_336).1).2.1 𝔨
    ((((val_fld_2816 g r _ witt_subspace_eq_lem_336).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, val_lt_lem_128, e, matrix_linear_eq_lem_2780 log_sum_prod_exists_lem h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (matrix_linear_eq_lem_7846 hm)) (entryLinearMap ℚ ℚ (matrix_linear_eq_lem_9940 g r (.inr (.inr ⟨0, hr⟩))) (matrix_linear_eq_lem_9940 g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (matrix_linear_iff_lem_1014 m1).1 hB'.2
      obtain ⟨v, S, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := abs_le_of_sum_lem m1 log_sum_prod_exists_lem h0 b hs hA.2.1 (e ▸ val_lt_lem_128) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
      rw [← e, e1, matrix_mem_lem_264, combinatoricsGraphDef_32, combinatoricsGraphDef_32, ← matrix_linear_eq_of_matrix_lem_492, ← matrix_linear_eq_of_matrix_lem_492] at polynomial_rings_eq_lem_4406
      have t1 := (matrix_linear_eq_lem_938 t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, coreArithmeticDef_2466 ℤ (γ⁻¹.1 * B * γ.1), artinGaloisDef_1286 ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (matrix_eq_lem_2666 t 0 v S).symm.trans (congrArg (coreArithmeticDef_2466 ℚ) polynomial_rings_eq_lem_4406), (matrix_eq_lem_1266 t 0 v S).symm.trans (congrArg (artinGaloisDef_1286 ℚ) polynomial_rings_eq_lem_4406)] at mvpoly_poly_eq_lem_1986
      exact mvpoly_poly_eq_lem_1986) _ ⟨h3, (matrix_linear_iff_lem_1014 m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((matrix_linear_eq_lem_938 _ _ _ _ _).symm.trans h4)

theorem submodule_exists_lem_4 {𝔩 : Lie (g + r)} {N : ℕ} (sqrtNormIntegralDef : ArtinGaloisNs94) (h : MatrixLinearNs466 𝔩 N) :
    ∃ γ 𝔪, MatrixLinearNs1276 γ ∧ CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 𝔪 ∧ MatrixLinearNs1724 𝔪.toSubmodule N := by
  obtain ⟨γ, h1, h2⟩ := h
  have hu := SymplecticGroup.symplectic_det ((sqrtNormIntegralDef _).2.1 γ).1
  obtain ⟨𝔪, c⟩ := det_exists_lem_54 hu 𝔩
  refine ⟨γ, 𝔪, h1, c, fun A hA => ?_⟩
  rw [← matrix_eq_of_det_lem_14 hu A] at hA ⊢
  refine Submodule.span_le (p := (Submodule.span ℚ _).comap (IsMatrixLinearIffPred84 (combinatoricsGraphDef_32 γ.1))) |>.2 ?_ (h2 ((c _).2 hA))
  rintro A ⟨a1, B, a2, a3⟩
  exact Submodule.subset_span ⟨(c _).1 a1, B, a2, a3.trans (congrArg _ (matrix_mem_lem_264 γ).symm)⟩

theorem mvpoly_poly_eq_lem_12 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (s1 : ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) (witt_subspace_eq_lem_3180 : PolynomialRingsNs136) (witt_subspace_le_lem_560 : MatrixLinearNs1934) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138)
    (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) : IsSubmoduleAbsExistsPred44 := by
  intro g r c hc
  obtain ⟨sum_le_lem_864, pp, hp⟩ := core_arithmetic_eq_lem_304 l1 sqrtNormIntegralDef core_arithmetic_le_lem_6338 s1 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 witt_subspace_le_lem_560 m1 log_sum_prod_exists_lem val_fld_4138 g r hc
  obtain ⟨f1, polynomial_rings_eq_lem_2220, hf1⟩ := first m1 log_sum_prod_exists_lem val_fld_1812 val_fld_5106 val_fld_2816 val_fld_4138 g r
  obtain ⟨𝔭, hp1, hp2⟩ := (val_fld_5106 g r).2.1
  obtain ⟨fn, suppCoeffSumDef_2, hn⟩ := submodule_matrix_exists_lem (artinGaloisDef_1040 (g + r))
  obtain ⟨artin_galois_mem_lem_526, pi, hi⟩ := matrix_linear_exists_of_submodule_matrix_lem 𝔭.toSubmodule
  have P0 := Poly.polynomial_rings_eq_lem_6.add (pi.comp suppCoeffSumDef_2)
  have PolynomialRingsNs244 := (Poly.const (Fintype.card (artinGaloisDef_1040 g × Fin r))).mul ((card_abs_le_lem_128 (artinGaloisDef_1040 g × Fin r)).comp (pp.comp P0))
  have BinaryPolynomial := (Poly.const (Fintype.card (Fin r × Fin r))).mul ((card_abs_le_lem_128 (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := Poly.const (Fintype.card (artinGaloisDef_1040 g))
  obtain ⟨e, he⟩ := (((Poly.const 2).mul ((polynomial_rings_eq_lem_2220.comp P0).pow 2)).mul ((((Poly.const 1).add PolynomialRingsNs244).add BinaryPolynomial).add
    (n0.mul (n0.mul (((Poly.const 1).add PolynomialRingsNs244).mul PolynomialRingsNs244))))).add pp
  refine ⟨e, fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, val_lt_lem_128, hm⟩ := submodule_exists_lem_4 sqrtNormIntegralDef hS
  have val_fld_110 := ((log_sum_prod_exists_lem g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := matrix_linear_exists_lem_426 log_sum_prod_exists_lem hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 b s) 𝔨 𝔥 → CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔥 𝔫 → MatrixLinearNs1724 𝔫.toSubmodule M →
      ArtinGaloisNs1668 𝔥 T → IsConvexMeasureLtPred g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((matrix_card_abs_le_lem_8 b₀ (combinatoricsGraphDef_32 γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := polynomial_rings_prop_lem_216 c1 c2
      rwa [eγ, (((log_sum_prod_exists_lem g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((matrix_linear_prop_lem_668 log_sum_prod_exists_lem val_fld_2816 hs c1 hT.1).1 h2)
      ((matrix_linear_exists_lem_1406 sqrtNormIntegralDef m1 abelian_heights_eq_lem_2914 hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ : ∃ 𝔥 𝔫, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔥 𝔫 ∧ MatrixLinearNs1724 𝔫.toSubmodule (N + artin_galois_mem_lem_526 (fn N)) ∧ ConvexMeasureNs1540 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (ConvexMeasureNs1540 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : ConvexMeasureNs1540 𝔩 T
    · exact ⟨𝔩, 𝔪, val_lt_lem_128, matrix_linear_eq_of_matrix_lem_1150 hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128, -⟩ := (val_fld_5106 g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (matrix_linear_prop_lem_706 (det_iff_lem_4 val_fld_110) val_lt_lem_128 A) ?_,
      matrix_linear_eq_of_matrix_lem_1150 (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((polynomial_rings_le_lem_1128 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, matrix_linear_eq_lem_12938⟩ := det_exists_lem_54 (det_iff_lem_4 val_fld_110) 𝔭
    obtain ⟨h_step_hyp_25170, combinatoricsGraphDef_634⟩ := matrix_linear_exists_lem_996 (det_iff_lem_4 val_fld_110) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((val_fld_2816 g r _ val_fld_110).2.2.2 _ _ matrix_linear_eq_lem_12938).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((matrix_linear_eq_lem_12938 A).1 h)),
      fun h => (hp1 _).2 (((((val_fld_2816 g r _ (val_fld_2816 g r _ val_fld_110).1).2.2.2 _ _ (artin_galois_eq_lem_822 (det_iff_lem_4 val_fld_110) combinatoricsGraphDef_634)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((combinatoricsGraphDef_634 A).2 h))⟩
  obtain ⟨z, v, S, z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have matrix_linear_mem_lem_616 : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • abs_mem_lem_412 ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, sum_eq_lem_1098⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • abs_mem_lem_412 ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := sum_eq_lem_1098 ▸ ((matrix_linear_exists_lem_386 m1 (g2.2.1 _ matrix_linear_ne_zero_lem_38)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := matrix_linear_exists_lem_996 (det_iff_lem_4 (matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) v0 hs0)) 𝔥
  have abelianHeightsDef_260 : IsConvexMeasureLtPred g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ matrix_linear_ne_zero_lem_38
    rw [matrix_linear_eq_lem_9388 _ _ _ _ _ m1, inv_mul_cancel₀ matrix_linear_mem_lem_616, smul_zero] at this
    rwa [c1, matrix_linear_eq_lem_9864 log_sum_prod_exists_lem v0 hs0, ev, sum_eq_lem_1098, smul_inv_smul₀ two_ne_zero]
  have A1 := (matrix_linear_prop_lem_668 log_sum_prod_exists_lem val_fld_2816 hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := val_fld_4138 g r _ A1.1
  obtain ⟨t1, -, matrix_linear_le_lem_2088, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer abelianHeightsDef_260)
  obtain ⟨-, u1, core_arithmetic_eq_lem_20322⟩ := (a2 _ _ _ t1).1.1 (matrix_linear_le_lem_2088 abelianHeightsDef_260 ▸ A1 :)
  obtain ⟨-, matrix_linear_eq_lem_1168, matrix_linear_le_lem_1930⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((val_fld_5106 g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer abelianHeightsDef_260)
  rw [(matrix_linear_exists_lem_1406 sqrtNormIntegralDef m1 abelian_heights_eq_lem_2914 hT.1 _ hs0.neg).2.1] at u1
  rw [(matrix_linear_exists_lem_1406 sqrtNormIntegralDef m1 abelian_heights_eq_lem_2914 hT.1 _ hs0.neg).2.2] at core_arithmetic_eq_lem_20322
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := convex_measure_prop_lem matrix_linear_eq_lem_1168 u1
  obtain ⟨d, core_arithmetic_exists_lem_920⟩ : ∃ d, polynomial_rings_eq_lem_2610 T = matrixDef_30 v0 + matrixDef_30 (abs_mem_lem_412 ℚ b) + d := ⟨polynomial_rings_eq_lem_2610 T - _, (add_sub_cancel _ _).symm⟩
  have d1 : polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (-v0) - matrixDef_30 (abs_mem_lem_412 ℚ b) = d := by rw [core_arithmetic_exists_lem_920, matrix_eq_lem_1764, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (polynomial_rings_eq_lem_4406 i j)
  have d3 : (matrixLinearDef_1370 T).map re - (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (v0 + abs_mem_lem_412 ℚ b)) d - submoduleMatrixMatrixDef_2 (s0 + (2 : ℚ)⁻¹ • matrixLinearDef_962 v0 (abs_mem_lem_412 ℚ b)) ∈ submoduleMatrixSubmoduleDef ℝ (core_arithmetic_eq_lem_192 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (submodule_abs_mem_of_matrix_lem core_arithmetic_eq_lem_20322 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (matrix_linear_mem_of_submodule_lem_86 t1.2.2.2 _ (submodule_matrix_mem_lem_38 mvpoly_poly_eq_lem_1986) d (d1 ▸ Submodule.sub_mem _ u1 (submodule_matrix_mem_lem_38 mvpoly_poly_eq_lem_1986)))))
    rw [one_smul, show ∀ y : MatrixLinearNs1734 r ℝ, (matrixLinearDef_1370 T + matrixMatrixDef_14 y).map re = (matrixLinearDef_1370 T).map re + y from fun _ => rfl, core_arithmetic_exists_lem_920]
    simp only [matrix_eq_lem_1764, map_add, map_neg, polynomial_rings_eq_of_matrix_lem_24, matrix_eq_lem_2512, Rat.cast_inv, Rat.cast_ofNat]
    simp only [core_arithmetic_eq_lem_25068, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, matrix_linear_eq_zero_lem_718]
    module
  obtain ⟨l, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := convex_measure_prop_lem matrix_linear_le_lem_1930 d3
  obtain ⟨v1, matrix_linear_prop_of_mvpoly_poly_lem_276⟩ : ∃ v1, v1 = v0 + abs_mem_lem_412 ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, polynomial_rings_eq_lem_5636⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • matrixLinearDef_962 v0 (abs_mem_lem_412 ℚ b) + abs_mem_lem_412 ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := polynomial_rings_eq_lem_5636 ▸ (hs0.add ((matrix_card_abs_le_lem_8 _ _ m1).smul _)).add (t1.2.1 _ linear_recurrence_eq_lem_486)
  have complexAnalyticDef_38 : combinatorics_graph_eq_lem_20 1 v1 s1 * IsConvexMeasureLtPred g r * (combinatorics_graph_eq_lem_20 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (core_arithmetic_mem_lem_864 m1 abelianHeightsDef_260 mvpoly_poly_eq_lem_1986 (Submodule.smul_mem _ (2 : ℚ) linear_recurrence_eq_lem_486))
    rw [matrix_linear_eq_lem_2780 log_sum_prod_exists_lem (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [matrix_linear_eq_lem_9864 log_sum_prod_exists_lem v1 hs1, matrix_linear_prop_of_mvpoly_poly_lem_276, polynomial_rings_eq_lem_5636]
    convert this using 2 <;> module
  have witt_subspace_eq_lem_336 : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, core_arithmetic_iff_lem_206⟩ : ∃ V, matrixDef_370 ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, witt_subspace_eq_lem_336, matrix_linear_prop_of_mvpoly_poly_lem_276, ev]
    show _ • abs_mem_lem_412 ℚ v + _ • abs_mem_lem_412 ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, matrixDef_370 ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, card_abs_le_lem_108, witt_subspace_eq_lem_336, polynomial_rings_eq_lem_5636, sum_eq_lem_1098, ev, core_arithmetic_eq_lem_25068 (_ • _), map_smul,
      LinearMap.smul_apply, ← core_arithmetic_eq_lem_25068]
    show _ • abs_mem_lem_412 ℚ S + _ + _ • abs_mem_lem_412 ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (artinGaloisDef_1040 g × Fin r) * coreArithmeticDef_352 (artinGaloisDef_1040 g × Fin r) (sum_le_lem_864 (N + artin_galois_mem_lem_526 (fn N))) = MatrixLinearNs328 at he d2
  generalize Fintype.card (Fin r × Fin r) * coreArithmeticDef_352 (Fin r × Fin r) (sum_le_lem_864 (N + artin_galois_mem_lem_526 (fn N))) = M2 at he linear_recurrence_eq_lem_500
  have x1 : ∀ i j, |submoduleMatrixMatrixDef_2 v1 i j| ≤ 1 + MatrixLinearNs328 := fun i j => by
    have : submoduleMatrixMatrixDef_2 v1 i j = polynomial_rings_eq_lem_2610 T i j - d i j := by rw [core_arithmetic_exists_lem_920, matrix_linear_prop_of_mvpoly_poly_lem_276, matrix_eq_lem_1764, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have core_arithmetic_le_lem_5742 : ∀ i j, |submoduleMatrixMatrixDef_2 s1 i j| ≤ (1 + MatrixLinearNs328 + M2 + Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (artinGaloisDef_1040 g) * ((1 + MatrixLinearNs328) * MatrixLinearNs328)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (linear_recurrence_eq_lem_500 i j)
    have h2 := abs_le.1 (card_abs_le_lem_100 x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : submoduleMatrixMatrixDef_2 s1 i j = submoduleMatrixMatrixDef_2 (s0 + (2 : ℚ)⁻¹ • matrixLinearDef_962 v0 (abs_mem_lem_412 ℚ b)) i j + l i j := by rw [polynomial_rings_eq_lem_5636]; simp [submoduleMatrixMatrixDef_2]
    simp only [← matrix_linear_prop_of_mvpoly_poly_lem_276, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [MatrixLinearNs328.cast_nonneg (α := ℝ)]
  have sumDef_200 : ∀ Y ≤ 1 + MatrixLinearNs328 + M2 + Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (artinGaloisDef_1040 g) * ((1 + MatrixLinearNs328) * MatrixLinearNs328)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left matrix_linear_mem_lem_1776 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := det_iff_lem_4 (matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) v1 hs1)
  obtain ⟨h_step_hyp_27536, matrix_linear_eq_lem_12938⟩ := matrix_linear_exists_lem_996 hu 𝔩
  have complexAnalyticDef_128 := (matrix_linear_prop_lem_706 hu matrix_linear_eq_lem_12938 _).2 (coreArithmeticDef_2204 complexAnalyticDef_38)
  obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := par h_step_hyp_27536 𝔩 𝔪 v1 s1 N hs1 matrix_linear_eq_lem_12938 val_lt_lem_128 hm hN complexAnalyticDef_128
  have IsWittSubspaceLtPred50 := (Nat.le_add_left _ _).trans he
  have core_arithmetic_exists_lem_182 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 core_arithmetic_exists_lem_182 core_arithmetic_iff_lem_206 is sumDef_200
  have IsMatrixSumEqPred2 : (matrixDef_370 ℚ W)ᵀ = matrixDef_370 ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, h_step_hyp_27536, q0, (mul_one q).ge.trans (sumDef_200 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun IsMatrixSumEqPred2 i) j),
    fun i j => (abs_le_of_matrix_lem_4 (Y := 1 + MatrixLinearNs328) core_arithmetic_iff_lem_206 (by exact_mod_cast x1) i j).trans (by exact_mod_cast sumDef_200 _ (by omega)),
    fun i j => (abs_le_of_matrix_lem_4 is core_arithmetic_le_lem_5742 i j).trans (by exact_mod_cast sumDef_200 _ le_rfl), ?_, complexAnalyticDef_128, fun h => (matrix_linear_eq_lem_12938 _).2 (artin_galois_eq_lem_10278 h complexAnalyticDef_38),
    matrix_linear_eq_of_matrix_lem_1150 core_arithmetic_le_lem_1694 IsWittSubspaceLtPred50, matrix_linear_eq_of_matrix_lem_1150 y2 IsWittSubspaceLtPred50, matrix_linear_eq_of_matrix_lem_1150 h_val_hyp_172 IsWittSubspaceLtPred50⟩
  rw [← inv_smul_smul₀ core_arithmetic_exists_lem_182 v1, ← inv_smul_smul₀ core_arithmetic_exists_lem_182 s1, ← core_arithmetic_iff_lem_206, ← is] at matrix_linear_eq_lem_12938
  exact matrix_linear_eq_lem_12938

end OptimalSubvarieties.ArtinGaloisNs1838
