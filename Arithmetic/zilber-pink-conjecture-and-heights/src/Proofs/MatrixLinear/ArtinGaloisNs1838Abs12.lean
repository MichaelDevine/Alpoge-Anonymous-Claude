import Proofs.MatrixLinear.ArtinGaloisNs1838MatrixEq2966
import Proofs.MatrixLinear.OptimalSubvarietiesEuclideanPlaneR2
import Proofs.MatrixLinear.TSurjEq
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.ArtinGaloisNs1838
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem absDef_12 (l1 : coefficientNorm) (core_arithmetic_le_lem_1308 : MatrixLinearNs2372.ArtinGaloisNs1838) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (core_arithmetic_le_lem_4034 : PolynomialRingsNs2206) (core_arithmetic_le_lem_1406 : CoreArithmeticNs1968) (h_dvd_hyp_108 : MatrixLinearNs368) (val_fld_3436 : MatrixLinearNs2856) : MatrixLinearNs2180 := by
  intro g 𝔫
  by_cases h : ∃ τ, MatrixLinearNs2372.ArtinGaloisNs1668 𝔫 τ
  swap
  · exact ⟨0, 𝔫.zero_mem, fun τ hτ => absurd ⟨τ, hτ⟩ h⟩
  obtain ⟨τ₀, h⟩ := h
  obtain ⟨N, hN, h1⟩ := (core_arithmetic_le_lem_6338 g 𝔫 τ₀ h).2.2.1
  obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
  refine ⟨_, h2, fun τ hτ => ?_⟩
  obtain ⟨τ', h4, h5⟩ := MatrixLinearNs2372.MatrixLinearNs1854.T.lin_indep_iff_of_mvpoly_poly_lem l1 core_arithmetic_le_lem_1308 core_arithmetic_le_lem_6338 core_arithmetic_le_lem_4034 core_arithmetic_le_lem_1406 h_dvd_hyp_108 val_fld_3436 g 𝔫 τ N t hτ hN h2 h3
  exact ⟨τ', h4, h5.2 _ h2 rfl, h5.2⟩

theorem matrix_abs_lt_lem_74 : MatrixLinearNs1146 1 (J (Fin g) ℚ) := ⟨_, abs_le_lem_1772, abs_lt_lem_434 ℚ⟩
theorem card_prop_lem_44 {X Y : ℕ} {x y : MatrixLinearNs2262 g r ℚ} (h : MatrixLinearNs1146 X x) (h' : MatrixLinearNs1146 Y y) :
    MatrixLinearNs1146 (2 * (Fintype.card (artinGaloisDef_1040 g) ^ 2 * (X * Y))) (matrixLinearDef_962 x y) :=
  (((h'.mvpoly_poly_eq_lem_4.mul matrix_abs_lt_lem_74).mul h).core_arithmetic_prop_lem_12 ((h.mvpoly_poly_eq_lem_4.mul matrix_abs_lt_lem_74).mul h')).mono (le_of_eq (by ring))
theorem card_prop_lem_56 {X k : ℕ} {a : AbelianHeightsNs14 g ℚ} {v : MatrixLinearNs2262 g r ℚ} {S : MatrixLinearNs1734 r ℚ} (hk : k ≤ X) (ha : MatrixLinearNs1146 X a) (core_arithmetic_eq_lem_15176 : MatrixLinearNs1146 X v)
    (hS : MatrixLinearNs1146 X S) : MatrixLinearNs1146 (X + Fintype.card (artinGaloisDef_1040 g) * (X * 1)) (linearRecurrenceDef (k : ℚ) a v S) := matrix_abs_le_lem_22.2 fun i j => by
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨y, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  have le := Nat.le_add_right X (Fintype.card (artinGaloisDef_1040 g) * (X * 1))
  have h1 : MatrixLinearNs1146 _ ((k : ℚ) • (1 : MatrixLinearNs1734 r ℚ)) := (matrix_lt_lem_138.smul k).mono (((mul_one k).trans_le hk).trans le)
  have h0 : ∃ z : ℤ, |z| ≤ (X + Fintype.card (artinGaloisDef_1040 g) * (X * 1) : ℕ) ∧ (z : ℚ) = 0 := ⟨0, Nat.cast_nonneg _, rfl⟩
  rw [linearRecurrenceDef, diff_deriv_eq_lem_2, neg_smul]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [matrix_abs_le_lem_22.1 (ha.mono le) x y, h0, matrix_abs_le_lem_22.1 (core_arithmetic_eq_lem_15176.mono le) x y,
    matrix_abs_le_lem_22.1 ((core_arithmetic_eq_lem_15176.mvpoly_poly_eq_lem_4.mul matrix_abs_lt_lem_74).mvpoly_poly_eq_lem_14.mono (Nat.le_add_left _ _)) x y, matrix_abs_le_lem_22.1 h1.mvpoly_poly_eq_lem_14 x y, matrix_abs_le_lem_22.1 (hS.mono le) x y,
    h0, h0, matrix_abs_le_lem_22.1 h1 x y]

theorem submodule_exists_lem_58 (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (g r : ℕ) : ∃ f, Poly f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : MatrixLinearNs2262 g r ℚ)
    (W : MatrixLinearNs1734 r ℚ), CoreArithmeticNs1322 𝔥 B L → 0 < q → q ≤ X → MatrixLinearNs1146 X V → MatrixLinearNs1146 X W → W.IsSymm →
      CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → MatrixLinearNs1724 𝔥.toSubmodule X → MatrixLinearNs1724 B X → MatrixLinearNs1724 L X →
      MatrixLinearNs1724 𝔨.toSubmodule (f X) := by
  have n0 := Poly.const (Fintype.card (artinGaloisDef_1040 g))
  have core_arithmetic_le_lem_2850 := Poly.polynomial_rings_eq_lem_6.mul .polynomial_rings_eq_lem_6
  have core_arithmetic_le_lem_3670 := (Poly.const 2).mul .polynomial_rings_eq_lem_6
  have core_arithmetic_le_lem_3792 := fun {f} (h : Poly f) => (Poly.const 2).mul ((n0.pow 2).mul (Poly.polynomial_rings_eq_lem_6.mul h))
  have P := (((((core_arithmetic_le_lem_3670.mul .polynomial_rings_eq_lem_6).mul .polynomial_rings_eq_lem_6).add (core_arithmetic_le_lem_3670.mul (n0.mul core_arithmetic_le_lem_2850))).add (core_arithmetic_le_lem_3670.mul (core_arithmetic_le_lem_3792 .polynomial_rings_eq_lem_6))).add (core_arithmetic_le_lem_3792 (n0.mul core_arithmetic_le_lem_2850))).add
    (core_arithmetic_le_lem_3670.mul core_arithmetic_le_lem_3670)
  refine ⟨_, P.add (n0.mul (P.mul (.const 1))), fun ε 𝔥 B L 𝔨 q X V W t q0 witt_subspace_eq_lem_336 hV hW hs val_lt_lem_128 s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := det_iff_lem_4 (matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have core_arithmetic_exists_lem_182 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have PolynomialRingsNs1846 : 1 ≤ X := q0.trans_le witt_subspace_eq_lem_336
  beta_reduce
  generalize IsConvexMeasureExistsPred82 : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | MatrixLinearNs1146 (Z + Fintype.card (artinGaloisDef_1040 g) * (Z * 1)) A}
  let Φ := IsMatrixLinearIffPred84 (combinatorics_graph_eq_lem_20 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ matrixLinearDef_1478 ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, MatrixLinearNs1146 X a → MatrixLinearNs1146 X v → MatrixLinearNs1146 X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v core_arithmetic_eq_lem_15176 S hS ia core_arithmetic_iff_lem_206 is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((val_lt_lem_128 _).1 ((hm _).2 ⟨k, hε, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = linearRecurrenceDef ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • matrixLinearDef_962 V v - matrixLinearDef_962 V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (core_arithmetic_eq_lem_15342 log_sum_prod_exists_lem (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [matrix_linear_eq_lem_9388 _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, core_arithmetic_eq_lem_25068, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have mvpoly_poly_eq_lem_1986 : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have polynomial_rings_eq_lem_4406 : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have polynomial_rings_eq_lem_3516 : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have polynomial_rings_exists_lem_690 : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have core_arithmetic_le_lem_4402 : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) polynomial_rings_exists_lem_690
    have matrix_linear_eq_of_matrix_lem_1332 := MatrixLinearNs1146.mul (m := artinGaloisDef_1040 g) ia hV
    rw [e]
    exact card_prop_lem_56 (by omega) ((ia.smul _).mono (by omega))
      (((((core_arithmetic_iff_lem_206.smul _).mono mvpoly_poly_eq_lem_1986).core_arithmetic_prop_lem_12 ((matrix_linear_eq_of_matrix_lem_1332.smul _).mono (polynomial_rings_eq_lem_3516 _))).add ((hV.smul _).mono core_arithmetic_le_lem_4402)).mono (by omega))
      ((((((is.smul _).mono mvpoly_poly_eq_lem_1986).add (((card_prop_lem_44 hV core_arithmetic_iff_lem_206).smul _).mono (polynomial_rings_eq_lem_3516 _))).core_arithmetic_prop_lem_12 (card_prop_lem_44 hV matrix_linear_eq_of_matrix_lem_1332)).add
        ((hW.smul _).mono polynomial_rings_exists_lem_690)).mono (by omega))
  rw [← matrix_eq_of_det_lem_14 hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, e⟩ := (hm _).1 ((val_lt_lem_128 _).2 hA)
  have linear_recurrence_eq_lem_476 := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem matrix_eq_lem_1320 matrix_eq_lem_1320 matrix_eq_lem_1320)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => linear_recurrence_eq_lem_476 _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ matrix_eq_lem_1320 matrix_eq_lem_1320) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => linear_recurrence_eq_lem_476 0 𝔥.zero_mem _ h2 0 L.zero_mem matrix_eq_lem_1320 ⟨Z, h1, rfl⟩ matrix_eq_lem_1320) v core_arithmetic_eq_lem_15176)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => linear_recurrence_eq_lem_476 0 𝔥.zero_mem 0 B.zero_mem _ h2 matrix_eq_lem_1320 matrix_eq_lem_1320 ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this

theorem matrix_linear_eq_lem_12616 (sqrtNormIntegralDef : ArtinGaloisNs94) (val_fld_1812 : IsDetIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) {α : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 α) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    artinGaloisDef_1512 α (artinGaloisDef_1512 α⁻¹ T) = T := by
  rw [← ((val_fld_1812 g r T hT).2.2.2 _ (val_fld_2816 g r α h).1).2.2 α h, mul_nonsing_inv _ (det_iff_lem_4 h), ((sqrtNormIntegralDef _).2.2.1 T).1]
theorem matrix_linear_mem_of_submodule_lem_94 (m1 : IsMatrixLinearIffPred110) {𝔥 : Lie g} {B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)} {L : Sub r} (t : CoreArithmeticNs1322 𝔥 B L) (ε : Bool) :
    IsConvexMeasureLtPred g r ∈ (mk ε 𝔥 B L).normalizer := (LieSubalgebra.mem_normalizer_iff' _ _).2 fun A hA => by
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  obtain ⟨c, -, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩ := (hm _).1 hA
  rw [IsConvexMeasureLtPred, matrix_linear_eq_lem_6970 _ _ _ _ _ _ m1 (t.1 a ha) tendsto_sum_mem_lem_12]
  refine (hm _).2 ⟨0, fun _ => rfl, 0, 𝔥.zero_mem, v, core_arithmetic_eq_lem_15176, _, L.smul_mem 2 hS, ?_⟩
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, matrix_linear_eq_zero_lem_1008, one_smul, mul_one]

theorem submodule_le_lem_138 (sqrtNormIntegralDef : ArtinGaloisNs94) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (val_fld_1812 : IsDetIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (ms : IsSubmoduleAbsExistsPred44) (g r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ f, Poly f ∧ ∀ (𝔩 : Lie (g + r)) T N, IsSubmoduleMatrixAbsLePred c T → MatrixLinearNs466 𝔩 N → ArtinGaloisNs1668 𝔩 T → (ConvexMeasureNs1540 𝔩 T → MatrixLinearNs1724 𝔩.toSubmodule (f N)) ∧
      ∃ h_step_hyp_27536 : Lie (g + r), MatrixLinearNs1724 h_step_hyp_27536.toSubmodule (f N) ∧ h_step_hyp_27536 ≤ 𝔩 ∧ ArtinGaloisNs1668 h_step_hyp_27536 T ∧ submoduleAbsDef h_step_hyp_27536 T = submoduleAbsDef 𝔩 T ∧
        ∀ 𝔲, subsetEqualIndicator g 𝔲 ≤ 𝔩 → subsetEqualIndicator g 𝔲 ≤ h_step_hyp_27536 := by
  obtain ⟨e, he⟩ := ms g r c hc
  obtain ⟨f, pf, hf⟩ := submodule_exists_lem_58 m1 log_sum_prod_exists_lem g r
  refine ⟨_, pf.comp ⟨e, fun _ => le_rfl⟩, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, witt_subspace_eq_lem_336, hs, core_arithmetic_eq_lem_15176, hs', val_lt_lem_128, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have polynomialRingsDef_1072 := matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) ((q : ℚ)⁻¹ • abs_mem_lem_412 ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := det_iff_lem_4 polynomialRingsDef_1072
  obtain ⟨pq', polynomial_rings_prop_lem_1164, -, core_arithmetic_eq_lem_23628⟩ := val_fld_2816 g r _ polynomialRingsDef_1072
  have n1 := (((val_fld_2816 g r _ pq').2.2.2 _ _ (artin_galois_eq_lem_822 hu val_lt_lem_128)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := val_fld_4138 g r _ n1.1
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨polynomial_rings_not_lem_24, abelianHeightsDef_260, -⟩ := matrix_linear_lt_lem_352 n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 witt_subspace_eq_lem_336 ⟨v, by exact_mod_cast core_arithmetic_eq_lem_15176, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨h_step_hyp_27536, c2⟩ := det_exists_lem_54 hu (mk false (tensorLiouvilleDef_20 𝔨) (submoduleAbsDef_2 𝔨) (core_arithmetic_eq_lem_192 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have complexAnalyticDef_38 := ((a3 _ polynomial_rings_not_lem_24.2.1 (matrix_linear_mem_of_submodule_lem_94 m1 t1 false)).2.2.2 polynomial_rings_not_lem_24).2.1
  rw [e0, e1, e2, ← abelianHeightsDef_260] at complexAnalyticDef_38
  have mvpoly_poly_eq_lem_1986 := (core_arithmetic_eq_lem_23628 _ _ c2).2.2 _ n1.1
  have polynomial_rings_eq_lem_4406 := ((core_arithmetic_eq_lem_23628 _ _ val_lt_lem_128).2.2 _ n1.1).2.2.1
  rw [matrix_linear_eq_lem_12616 sqrtNormIntegralDef val_fld_1812 val_fld_2816 polynomialRingsDef_1072 hT.1] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  refine ⟨fun h => key true 𝔩 (matrix_linear_le_lem_2088 (hA h) ▸ val_lt_lem_128 :), h_step_hyp_27536, key false h_step_hyp_27536 c2, (matrix_linear_iff_of_det_lem_4 hu c2 val_lt_lem_128).1 t2, mvpoly_poly_eq_lem_1986.1 polynomial_rings_not_lem_24,
    by rw [← mvpoly_poly_eq_lem_1986.2.2.1, complexAnalyticDef_38, polynomial_rings_eq_lem_4406], fun 𝔲 h => (matrix_linear_iff_of_det_lem_4 hu (polynomial_rings_prop_lem_1164 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (submodule_abs_iff_lem_4 m1).2 ((matrix_linear_iff_of_det_lem_4 hu (polynomial_rings_prop_lem_1164 𝔲) val_lt_lem_128).2 h hA), rfl⟩

theorem matrix_linear_eq_lem_3648 (sqrtNormIntegralDef : ArtinGaloisNs94) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (ms : IsSubmoduleAbsExistsPred44) : IsSubmoduleAbsIffPred := by
  intro g r c hc
  obtain ⟨f, pf, hf⟩ := submodule_le_lem_138 sqrtNormIntegralDef m1 log_sum_prod_exists_lem val_fld_1812 val_fld_2816 val_fld_4138 ms g r hc
  obtain ⟨e, he⟩ := (card_abs_le_lem_128 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r))).comp pf
  refine ⟨e, fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := det_sum_exists_lem ((hf 𝔥 T N hT hS (((val_fld_5106 g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (coreArithmeticDef_352 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : AbelianHeightsNs14 (g + r) ℤ, toC (combinatoricsGraphDef_32 B) = abs_mem_lem_412 ℂ B := matrix_abs_iff_lem_10 ℂ
  have linear_recurrence_eq_lem_486 : Submodule.span ℂ (Set.range fun k => abs_mem_lem_412 ℂ (h k)) ≤ core_arithmetic_le_lem 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have linear_recurrence_eq_lem_500 : ∀ Y, (∀ k, matrixDef_446 ℂ (abs_mem_lem_412 ℂ (l k)) ⬝ᵥ matrixDef_446 ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => abs_mem_lem_412 ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => linear_recurrence_eq_lem_500 Y ((h4 ℂ Y).1 hY)) linear_recurrence_eq_lem_486, fun Y => ⟨fun hY k => (matrix_eq_lem_986 _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_500 Y fun k => (matrix_eq_lem_986 _ _).trans (hY k))⟩⟩

theorem submodule_abs_eq_lem_2 (G X : ℕ) : {𝔨 : Lie G | MatrixLinearNs1724 𝔨.toSubmodule X}.Finite := by
  have h1 : {A : AbelianHeightsNs14 G ℚ | MatrixLinearNs1146 X A}.Finite := Set.Finite.image (abs_mem_lem_412 ℚ) (s := {B : AbelianHeightsNs14 G ℤ | ∀ i j, |B i j| ≤ X})
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-X : ℤ) X).subset fun B h i j => abs_le.1 (h i j))
  refine Set.Finite.of_finite_image (f := fun 𝔨 => {A ∈ 𝔨.toSubmodule | MatrixLinearNs1146 X A})
    (h1.finite_subsets.subset (Set.image_subset_iff.2 fun _ _ _ h => h.2)) fun 𝔨 h h_step_hyp_25170 h' e => ?_
  exact LieSubalgebra.toSubmodule_injective (le_antisymm (le_trans h (Submodule.span_le.2 fun A hA => (e.le hA).1))
    (le_trans h' (Submodule.span_le.2 fun A hA => (e.ge hA).1)))

theorem sum_ne_zero_of_abs_lem (sqrtNormIntegralDef : ArtinGaloisNs94) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (γ : IsMultiplicativeSpectrumPoint g) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    ∃ δ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 δ ∧ ∀ᶠ T' in 𝓝[absDef_574 g r] T, ∀ c, CombinatoricsGraphNs10 c (arithmeticAction γ.1 (tau_2 T')) → IsSubmoduleMatrixAbsLePred c (arithmeticAction δ.1 T') := by
  obtain ⟨a1, a2, -, IsNormLePred22, cs, -⟩ := abelian_heights_eq_lem_2914 g r
  obtain ⟨b, hb⟩ : ∃ b : MatrixLinearNs2262 g r ℤ, ∀ i j, |(toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (abs_mem_lem_412 ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T) i j), fun i j => by
      simpa [submoduleMatrixMatrixDef_2, sub_eq_add_neg] using abs_sub_round ((toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (log_sum_prod_exists_lem g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((matrix_card_abs_le_lem_8 (submoduleMatrixMatrixDef_2 (abs_mem_lem_412 ℚ b)) (toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((sqrtNormIntegralDef g).2.1 γ).1
  have IsMatrixSumEqPred2 : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).1 ((log_sum_prod_exists_lem g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (diff_deriv_eq_lem_2 ..).symm.trans
      ((congrFun (congrFun (congrArg (coreArithmeticDef_2466 ℚ) e') i) j).trans (diff_deriv_eq_lem_2 ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (diff_deriv_eq_lem_2 ..).symm.trans
      ((congrFun (congrFun (congrArg (artinGaloisDef_1286 ℚ) e') i) j).trans (diff_deriv_eq_lem_2 ..))
    exact sub_left_injective h2 ▸ h1
  have ev : ∀ {m n : Type} [Finite m] [Finite n] (F : MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r → Matrix m n ℝ), Continuous F →
      (∀ i j, |F (polynomial_rings_eq_lem_2610 T, matrixLinearDef_1370 T) i j| ≤ 1 / 2) → ∀ᶠ T' in 𝓝[absDef_574 g r] T, ∀ i j, |F (polynomial_rings_eq_lem_2610 T', matrixLinearDef_1370 T') i j| ≤ 1 :=
    fun F hF h => eventually_all.2 fun i => eventually_all.2 fun j =>
      (((hF.matrix_elem i j).abs.tendsto _).comp ((IsNormLePred22 T hT).prodMk (cs T hT))).eventually_le_const
        ((h i j).trans_lt (by norm_num))
  have c1 : Continuous fun p : MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r => toR (combinatoricsGraphDef_32 γ.1) * p.1 := continuous_const.matrix_mul continuous_fst
  have c2 : Continuous fun p : MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r => matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (abs_mem_lem_412 ℚ b)) (toR (combinatoricsGraphDef_32 γ.1) * p.1) :=
    ((c1.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub (continuous_const.matrix_mul c1)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ev (fun p => toR (combinatoricsGraphDef_32 γ.1) * p.1 + submoduleMatrixMatrixDef_2 (abs_mem_lem_412 ℚ b)) (c1.add continuous_const) hb,
    ev (fun p => p.2.map re + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (abs_mem_lem_412 ℚ b)) (toR (combinatoricsGraphDef_32 γ.1) * p.1) + submoduleMatrixMatrixDef_2 s)
      (((continuous_snd.matrix_map continuous_re).add (c2.const_smul (2 : ℝ)⁻¹)).add continuous_const) hs]
    with T' h1 h2 h3 c hc
  have h4 := (a2 (tau_2 T') h1.2 (polynomial_rings_eq_lem_2610 T') (matrixLinearDef_1370 T') (a1 T' h1).2.1).2.2.2.2 _ hγ (abs_mem_lem_412 ℚ b) s IsMatrixSumEqPred2
  rw [show IsConvexMeasureExistsPred2 _ _ _ = T' from (a1 T' h1).1, ← e, ← (sqrtNormIntegralDef _).1, ← (sqrtNormIntegralDef _).1] at h4
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, -⟩ := a2 _ hc.1 (toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T' + submoduleMatrixMatrixDef_2 (abs_mem_lem_412 ℚ b)) _ ((a1 T' h1).2.1.add (((IsMatrixSumEqPred2.map Rat.cast).add
    ((matrix_card_abs_le_lem_8 (submoduleMatrixMatrixDef_2 (abs_mem_lem_412 ℚ b)) (toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T') m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500.symm ▸ hc, linear_recurrence_eq_lem_320.symm ▸ h2, fun i j => le_of_eq_of_le (congrArg abs ?_) (h3 i j)⟩
  exact (congrArg re (congrFun (congrFun linear_recurrence_eq_lem_844 i) j)).trans
    ((add_assoc (matrixLinearDef_1370 T' i j).re (submoduleMatrixMatrixDef_2 s i j) _).symm.trans (add_right_comm _ _ _))

theorem supp_coeff_eq_lem_2 (sqrtNormIntegralDef : ArtinGaloisNs94) (val_mem_lem_44 : PolynomialRingsNs1328) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (val_fld_3294 : IsMatrixLinearIffPred28)
    (ms : IsSubmoduleAbsExistsPred44) : PolynomialRingsNs1434 := by
  intro g r
  have matrix_linear_prop_lem_2132 : ∀ {𝔥 : Lie (g + r)} {T}, ConvexMeasureNs1540 𝔥 T → ArtinGaloisNs1668 𝔥 T ∧ submoduleAbsDef 𝔥 T = IsSubmoduleAbsExistsPred22 𝔥 := fun h => ((val_fld_5106 g r).2.2 _ h.1).2.2.1 _ h
  have h1 : ∀ 𝔩 : Lie (g + r), ∃ N, MatrixLinearNs466 𝔩 N := fun 𝔩 => (matrix_linear_exists_of_submodule_matrix_lem_2 𝔩.toSubmodule).imp fun N h => ⟨1, fun _ => one_mulVec _, by
    have : combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
    simp only [inv_one, this, Matrix.one_mul, Matrix.mul_one]
    exact h⟩
  refine ⟨h1, fun c N hc => ?_, fun Γ 𝔥 T hΓ hA T' hT' hc => ?_⟩
  · obtain ⟨f, -, hf⟩ := submodule_le_lem_138 sqrtNormIntegralDef m1 log_sum_prod_exists_lem val_fld_1812 val_fld_2816 val_fld_4138 ms g r hc
    exact ⟨_, submodule_abs_eq_lem_2 _ (f N), fun 𝔩 T hT hS => ⟨fun h => (hf 𝔩 T N hT hS (matrix_linear_prop_lem_2132 h).1).1 h, fun h => (hf 𝔩 T N hT hS h).2⟩⟩
  obtain ⟨N, hN⟩ := h1 𝔥
  obtain ⟨O, K, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704⟩ := (val_mem_lem_44 g).2.2.2.2 (tau_2 T') hT'.2
  obtain ⟨c, G, c0, hG⟩ := (val_mem_lem_44 g).2.2.2.1 K core_arithmetic_le_lem_2942 core_arithmetic_le_lem_1400
  obtain ⟨f, -, hf⟩ := submodule_le_lem_138 sqrtNormIntegralDef m1 log_sum_prod_exists_lem val_fld_1812 val_fld_2816 val_fld_4138 ms g r c0
  choose δ hδ prop_fld_1140 using fun γ => sum_ne_zero_of_abs_lem sqrtNormIntegralDef m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 γ hT'
  have tr : ∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → ∀ 𝔩, ∃ 𝔪, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 𝔪 ∧ (MatrixLinearNs466 𝔩 N → MatrixLinearNs466 𝔪 N) ∧ ∀ T ∈ absDef_574 g r,
      (ConvexMeasureNs1540 𝔩 T → ConvexMeasureNs1540 𝔪 (arithmeticAction γ.1 T)) ∧ arithmeticAction γ.1 '' submoduleAbsDef 𝔩 T = submoduleAbsDef 𝔪 (arithmeticAction γ.1 T) := fun γ h 𝔩 => by
    have polynomialRingsDef_1072 := ((log_sum_prod_exists_lem g r).2.2.1 γ h).1
    obtain ⟨𝔪, c⟩ := det_exists_lem_54 (det_iff_lem_4 polynomialRingsDef_1072) 𝔩
    obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := (val_fld_2816 g r _ polynomialRingsDef_1072).2.2.2 _ _ c
    rw [← funext ((sqrtNormIntegralDef _).1 γ.1)] at polynomial_rings_eq_lem_4406
    exact ⟨𝔪, c, mvpoly_poly_eq_lem_1986 γ rfl N, fun T hT => ⟨(polynomial_rings_eq_lem_4406 T hT).2.1, (polynomial_rings_eq_lem_4406 T hT).2.2.1⟩⟩
  have fin : (⋃ γ ∈ (G : Set (IsMultiplicativeSpectrumPoint g)), ⋃ 𝔫 ∈ {𝔨 : Lie (g + r) | MatrixLinearNs1724 𝔨.toSubmodule (f N)},
      {𝔨 | CoreArithmeticNs3204 (combinatoricsGraphDef_32 (δ γ).1) 𝔨 𝔫}).Finite := G.finite_toSet.biUnion fun γ _ => (submodule_abs_eq_lem_2 _ _).biUnion fun 𝔫 _ =>
    Set.Subsingleton.finite fun 𝔨 h h_step_hyp_25170 h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm
  have core_arithmetic_le_lem_5908 := fin.inter_of_left {𝔨 | ∃ T₁, ConvexMeasureNs1540 𝔨 T₁ ∧ submoduleAbsDef 𝔨 T₁ ⊆ abelian_heights_le_lem_94 Γ (submoduleAbsDef 𝔥 T)}
  have ev := eventually_nhdsWithin_iff.1 ((G.eventually_all.2 fun γ _ => prop_fld_1140 γ).and (mem_nhdsWithin_of_mem_nhds
    ((matrix_linear_le_lem_2040.preimage (f := tau_2) (continuous_id.matrix_submatrix _ _)).mem_nhds polynomial_rings_le_lem_1078)))
  have key := mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1 hc).and_eventually ev).mono
    (q := fun X => X ∈ ⋃ 𝔨 ∈ _, IsSubmoduleAbsExistsPred22 𝔨) (by
      rintro _ ⟨⟨γ, hγ, T₁, hT₁, rfl⟩, h⟩
      obtain ⟨𝔨, -, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := tr γ (hΓ γ hγ) 𝔥
      have linear_recurrence_eq_lem_320 := (linear_recurrence_eq_lem_500 T₁ hT₁.1).1 ⟨hT₁.1, hA.2.1, sub_add_cancel (matrixLinearDef_1292 T₁) (matrixLinearDef_1292 T) ▸ (core_arithmetic_le_lem 𝔥).add_mem hT₁.2 hA.2.2⟩
      obtain ⟨h2, h3⟩ := h linear_recurrence_eq_lem_320.1
      obtain ⟨γ₀, g1, g2⟩ := hG _ (core_arithmetic_le_lem_1704 ⟨h3, linear_recurrence_eq_lem_320.1.2⟩)
      obtain ⟨𝔫, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := tr _ (hδ γ₀) 𝔨
      have polynomial_rings_le_lem_1608 := (convexMeasureDef_106 _ linear_recurrence_eq_lem_320.1).1 linear_recurrence_eq_lem_320
      refine Set.mem_biUnion (s := _ ∩ {𝔨 | ∃ T₁, ConvexMeasureNs1540 𝔨 T₁ ∧ submoduleAbsDef 𝔨 T₁ ⊆ abelian_heights_le_lem_94 Γ (submoduleAbsDef 𝔥 T)}) ⟨Set.mem_biUnion g1
        (Set.mem_biUnion (s := {𝔨 : Lie (g + r) | MatrixLinearNs1724 𝔨.toSubmodule (f N)})
          (t := fun 𝔫 => {𝔨 | CoreArithmeticNs3204 (combinatoricsGraphDef_32 (δ γ₀).1) 𝔨 𝔫}) ((hf 𝔫 _ N (h2 γ₀ g1 c g2) (polynomial_rings_not_lem_24 (linear_recurrence_eq_lem_486 hN)) (matrix_linear_prop_lem_2132 polynomial_rings_le_lem_1608).1).1 polynomial_rings_le_lem_1608) n1),
        _, (linear_recurrence_eq_lem_500 T hA.1).1 hA, ?_⟩ ((matrix_linear_prop_lem_2132 linear_recurrence_eq_lem_320).2 ▸ (val_fld_3294 g r 𝔨 _ (matrix_linear_prop_lem_2132 linear_recurrence_eq_lem_320).1).1)
      rw [← (linear_recurrence_eq_lem_500 T hA.1).2]
      rintro _ ⟨X, hX, rfl⟩
      exact ⟨γ, hγ, X, hX, rfl⟩))
  rw [core_arithmetic_le_lem_5908.closure_biUnion, Set.mem_iUnion₂] at key
  obtain ⟨𝔨, ⟨-, T₁, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, linear_recurrence_eq_lem_320⟩ := key
  exact linear_recurrence_eq_lem_500 ((val_fld_3294 g r 𝔨 T₁ (matrix_linear_prop_lem_2132 linear_recurrence_eq_lem_486).1).2.2.1 T' hT' ((matrix_linear_prop_lem_2132 linear_recurrence_eq_lem_486).2.symm ▸ linear_recurrence_eq_lem_320))

end OptimalSubvarieties.ArtinGaloisNs1838
