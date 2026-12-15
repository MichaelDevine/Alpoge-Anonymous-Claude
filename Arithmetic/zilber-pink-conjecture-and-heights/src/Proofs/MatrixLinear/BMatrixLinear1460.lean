import Proofs.CombinatoricsGraph.BCoreArithmeticNs104

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex MatrixLinearNs2372

variable {g r M : ℕ}

theorem matrix_linear_prop_lem_1460 {T T' : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (hT' : T' ∈ absDef_574 g r) (h : ConvexMeasureNs1122 (co M T) (co M T'))
    (o : complexAnalyticDef_96 r) : ConvexMeasureNs1122 (convex_measure_eq_lem_120 M (tau_2 T) (polynomial_rings_eq_lem_2610 T *ᵥ mvpolyPolyDef_182 o)) (convex_measure_eq_lem_120 M (tau_2 T') (polynomial_rings_eq_lem_2610 T' *ᵥ mvpolyPolyDef_182 o)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s * ex (core_arithmetic_eq_lem_23704 (matrixLinearDef_1370 T) o / 2) / ex (core_arithmetic_eq_lem_23704 (matrixLinearDef_1370 T') o / 2), div_ne_zero (mul_ne_zero hs (torus_fourier_ne_zero_lem_4 _)) (torus_fourier_ne_zero_lem_4 _),
    funext fun c => ?_⟩
  have := congrFun e (o, c)
  rw [Pi.smul_apply, combinatorics_graph_eq_lem_4734 hT, combinatorics_graph_eq_lem_4734 hT', smul_eq_mul] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (torus_fourier_ne_zero_lem_4 _), this]
  ring

theorem matrix_linear_eq_lem_710 {T T' : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (hT' : T' ∈ absDef_574 g r) {s : ℂ}
    (e : co M T' = s • co M T) : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T') = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) := funext fun c => by
  rw [Pi.smul_apply, ← matrix_linear_eq_lem_7618 hT.1, ← matrix_linear_eq_lem_7618 hT'.1, e]; rfl

theorem matrix_linear_prop_lem_2520 {τ τ' : ArtinGaloisNs1088 g} (h : ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ')) (a : artinGaloisDef_1040 g → ℤ) :
    ConvexMeasureNs1122 (convex_measure_eq_lem_120 M τ (card_iff_lem_18 a)) (convex_measure_eq_lem_120 M τ' (card_iff_lem_18 a)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s, hs, funext fun c => ?_⟩
  rw [Pi.smul_apply, ← zero_add (card_iff_lem_18 a), core_arithmetic_eq_lem_164, core_arithmetic_eq_lem_164, convex_measure_eq_zero_lem_810, convex_measure_eq_zero_lem_810, e, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_left_comm]

theorem matrix_linear_mem_lem_1310 (g : ℕ) : (I • 1 : ArtinGaloisNs1088 g) ∈ absDef_314 g := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have : (I • 1 : ArtinGaloisNs1088 g).map im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [this]; exact PosDef.one

theorem complex_analytic_eq_lem_138 {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (hn.trans (mul_comm _ _))⟩

namespace CoreArithmeticNs104
variable (X : CoreArithmeticNs104) {c₀ : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
include X

theorem polynomial_rings_prop_of_mvpoly_poly_lem_702 (hG : CoreArithmeticNs3170 g M c₀ 𝒯) (γ : IsMultiplicativeSpectrumPoint (g + r)) (hγ : γ ∈ artin_galois_eq_lem_4852 g r M) :
    (TensorLiouvilleNs68 (2 * M) (artin_galois_mem_lem_1100 γ.1) 1 ∨ r = 0 ∧ TensorLiouvilleNs68 (2 * M) (artin_galois_mem_lem_1100 γ.1) (-1)) ∧
      ∀ i j, (M : ℤ) ∣ γ.1 (matrix_linear_eq_lem_9940 g r (.inl i)) (.inr (Fin.natAdd g j)) := by
  obtain ⟨h, hp⟩ := (X.combinatorics_graph_iff_lem_188 γ).1 hγ
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.log_sum_prod_exists_lem g r).2.2.1 γ h
  have hn : ∀ τ ∈ absDef_314 g, ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ₀.1 τ)) := fun τ hτ => by
    obtain ⟨t1, t2, -⟩ := (X.abelian_heights_eq_lem_2914 g r).2.1 τ hτ 0 0 isSymm_zero
    obtain ⟨s, hs, sum_eq_lem_1098⟩ := hp _ t1
    have := matrix_linear_eq_lem_710 t1 (X.polynomial_rings_mem_lem_578 h t1) sum_eq_lem_1098
    rw [(X.combinatorics_graph_eq_lem_4640 h e t1).1, t2] at this
    exact ⟨s, hs, this⟩
  have key : ∀ (j : Fin r) (a : artinGaloisDef_1040 g → ℤ) i, (M : ℤ) ∣ (γ₀.1 *ᵥ a) i + b i j - a i := fun j a i => by
    obtain ⟨t1, t2, matrix_linear_le_lem_2088, -⟩ := (X.abelian_heights_eq_lem_2914 g r).2.1 _ (matrix_linear_mem_lem_1310 g) (Matrix.of fun i _ => card_iff_lem_18 a i) 0 isSymm_zero
    have h1 := matrix_linear_prop_lem_1460 t1 (X.polynomial_rings_mem_lem_578 h t1) (hp _ t1) (matrix_linear_le_lem_12 j)
    rw [(X.combinatorics_graph_eq_lem_4640 h e t1).1, (X.combinatorics_graph_eq_lem_4640 h e t1).2.1, t2, matrix_linear_le_lem_2088, combinatorics_graph_eq_lem_4528, mulVec_single_one, mulVec_single_one] at h1
    obtain ⟨l, hl⟩ := (X.hf g M hG.polynomial_rings_prop_lem_952.1 (dvd_trans ⟨2, rfl⟩ hG.polynomial_rings_prop_lem_952.2.1) _ (X.combinatorics_graph_mem_lem_266 γ₀ (matrix_linear_mem_lem_1310 g))).2.1 _ _
      (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_3008 (matrix_linear_prop_lem_2520 (hn _ (matrix_linear_mem_lem_1310 g)) a)) h1)
    have h2 : (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ card_iff_lem_18 a) i + ((b i j : ℚ) : ℝ) = a i + M * l i := congrFun hl i
    rw [show toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ card_iff_lem_18 a = _ from (core_arithmetic_eq_of_matrix_lem_452 γ₀.1 _).symm, card_iff_lem_18, Rat.cast_intCast] at h2
    have h3 : (γ₀.1 *ᵥ a) i + b i j = a i + M * l i := by exact_mod_cast h2
    exact ⟨l i, by linarith⟩
  have hb : ∀ i j, (M : ℤ) ∣ b i j := fun i j => by simpa using key j 0 i
  refine ⟨?_, fun i j => ?_⟩
  · rw [← e0]
    rcases hG.base.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ₀ (((X.a2 g M 𝒯 hG.polynomial_rings_prop_lem_952).1 γ₀).2 hn) with h1 | h1
    · exact .inl h1
    rcases r.eq_zero_or_pos with h0 | h0
    · exact .inr ⟨h0, h1⟩
    refine .inl fun i _ => False.elim ?_
    have h4 : (4 : ℤ) ∣ M := by exact_mod_cast hG.polynomial_rings_prop_lem_952.2.1
    have h5 := h4.trans (key ⟨0, h0⟩ (Pi.single i 1) i)
    have core_arithmetic_eq_lem_23628 := h4.trans (hb i ⟨0, h0⟩)
    have h7 := (h4.trans (by push_cast; exact dvd_mul_left _ _)).trans (h1 i i)
    simp only [mulVec_single_one, col_apply, Pi.single_eq_same, Matrix.sub_apply, Matrix.neg_apply, one_apply_eq]
      at h5 h7
    omega
  · have h1 : ((γ.1 (matrix_linear_eq_lem_9940 g r (.inl i)) (.inr (Fin.natAdd g j)) : ℤ) : ℚ) = b i j :=
      (congrFun (congrFun e _) _).trans (combinatorics_graph_eq_lem_5380 _ _ _ i j)
    rw [Int.cast_injective h1]
    exact hb i j

theorem sum_exists_lem_6 (hG : CoreArithmeticNs3170 g M c₀ 𝒯) (T : ArtinGaloisNs1088 (g + r)) (hT : T ∈ absDef_574 g r) (T' : ArtinGaloisNs1088 (g + r)) (hT' : T' ∈ absDef_574 g r)
    (hp : ConvexMeasureNs1122 (co M T) (co M T')) : ∃ γ ∈ artin_galois_eq_lem_4852 g r M, T' = arithmeticAction γ.1 T := by
  have hM := hG.polynomial_rings_prop_lem_952.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.polynomial_rings_prop_lem_952.2.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨κ, hκ, h_step_hyp_62068⟩ := id hp
  have en := matrix_linear_eq_lem_710 hT hT' h_step_hyp_62068
  obtain ⟨γ₀, hc, hn, measurableDef_2⟩ : ∃ γ₀ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 (2 * M) γ₀.1 1 ∧ (∀ τ ∈ absDef_314 g, ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ₀.1 τ))) ∧
      tau_2 T' = arithmeticAction γ₀.1 (tau_2 T) := by
    obtain ⟨γ₀, h0, measurableDef_2⟩ := hG.base.sep (tau_2 T) hT.2 (tau_2 T') hT'.2 ⟨κ, hκ, en⟩
    have hn := ((X.a2 g M 𝒯 hG.polynomial_rings_prop_lem_952).1 γ₀).1 h0
    rcases hG.base.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ₀ h0 with h1 | h1
    · exact ⟨γ₀, h1, hn, measurableDef_2⟩
    have ha : ∀ τ ∈ absDef_314 g, arithmeticAction (-γ₀.1) τ = arithmeticAction γ₀.1 τ := fun τ hτ => by
      have e : combinatoricsGraphDef_32 (-γ₀.1) = -1 * combinatoricsGraphDef_32 γ₀.1 := by ext i j; simp [combinatoricsGraphDef_32]
      rw [(X.sqrtNormIntegralDef g).1, (X.sqrtNormIntegralDef g).1, e, (((X.sqrtNormIntegralDef g).2.2.2 _ ((X.sqrtNormIntegralDef g).2.1 γ₀).1).2 τ hτ).2.2 _
        (SymplecticGroup.neg_mem (one_mem _)), ((X.sqrtNormIntegralDef g).2.2.1 _).2]
    refine ⟨⟨-γ₀.1, SymplecticGroup.neg_mem γ₀.2⟩, fun i j => ?_, fun τ hτ => (ha τ hτ).symm ▸ hn τ hτ,
      measurableDef_2.trans (ha _ hT.2).symm⟩
    rw [show (-γ₀.1 - 1) i j = -((γ₀.1 - -1) i j) by simp [sub_eq_add_neg, add_comm]]
    exact (h1 i j).neg_right
  have matrix_eq_lem_1888 := core_arithmetic_eq_lem_2166 X.law X.hf hM hG.polynomial_rings_prop_lem_952.2.1 hc (τ := tau_2 T) hT.2 (measurableDef_2 ▸ en)
  choose l hl using fun j => (X.hf g M hM h2 _ (X.combinatorics_graph_mem_lem_266 γ₀ (τ := tau_2 T) hT.2)).2.1 _ _
    (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_3008 ⟨κ, hκ, matrix_eq_lem_1888 _⟩) (measurableDef_2 ▸ matrix_linear_prop_lem_1460 hT hT' hp (matrix_linear_le_lem_12 j)))
  obtain ⟨B, hB⟩ : ∃ B : MatrixLinearNs2262 g r ℤ, polynomial_rings_eq_lem_2610 T' = toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (((M : ℤ) • B).map Int.cast) :=
    ⟨Matrix.of fun i j => l j i, Matrix.ext fun i j => by
      have := congrFun (hl j) i
      rw [mulVec_mulVec, combinatorics_graph_eq_lem_4528, mulVec_single_one, mulVec_single_one] at this
      simpa [submoduleMatrixMatrixDef_2] using this⟩
  obtain ⟨D, hD⟩ : ∃ D, D = matrixLinearDef_1370 T' - matrixLinearDef_1370 T -
    matrixMatrixDef_14 ((2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (((M : ℤ) • B).map Int.cast)) (toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T)) := ⟨_, rfl⟩
  have CoreArithmeticNs3580 : D.IsSymm := hD ▸ (((X.abelian_heights_eq_lem_2914 g r).1 T' hT').2.1.sub ((X.abelian_heights_eq_lem_2914 g r).1 T hT).2.1).sub
    (IsSymm.map (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _) ofReal)
  obtain ⟨γ, h, c, e, hx⟩ := (X.log_sum_prod_exists_lem g r).2.2.2 γ₀ ((M : ℤ) • B) (-D.map re) (CoreArithmeticNs3580.map _).neg
  obtain ⟨k, hk⟩ := h2
  have matrix_linear_eq_lem_10524 : ∀ S ∈ absDef_574 g r, ∀ t : ℂ, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ₀.1 (tau_2 S)) = t • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 S) → ∀ o i,
      co M (arithmeticAction γ.1 S) (o, i) = ex (core_arithmetic_eq_lem_23704 (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c)) o / 2) * (t * co M S (o, i)) := fun S hS t ht o i => by
    have e1 : TensorLiouvilleStruct26 (((M : ℤ) • B) *ᵥ coeffDef_70 o) = M * M * TensorLiouvilleStruct26 (B *ᵥ coeffDef_70 o) := by
      simp only [smul_mulVec, TensorLiouvilleStruct26, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : coreArithmeticDef_1360 (((M : ℤ) • B) *ᵥ coeffDef_70 o) (primeDef_258 i) = M * coreArithmeticDef_1360 (B *ᵥ coeffDef_70 o) (primeDef_258 i) := by
      rw [smul_mulVec]; exact smul_dotProduct _ _ _
    have matrix_linear_eq_lem_9940 : (((M * M * TensorLiouvilleStruct26 (B *ᵥ coeffDef_70 o) : ℤ) : ℂ) / 2 + ((M * coreArithmeticDef_1360 (B *ᵥ coeffDef_70 o) (primeDef_258 i) : ℤ) : ℂ) / M) =
        ((k * M * TensorLiouvilleStruct26 (B *ᵥ coeffDef_70 o) + coreArithmeticDef_1360 (B *ᵥ coeffDef_70 o) (primeDef_258 i) : ℤ) : ℂ) := by
      have : (M : ℂ) = 2 * k := by exact_mod_cast hk
      push_cast
      rw [mul_div_cancel_left₀ _ hM']
      linear_combination ((M : ℂ) * TensorLiouvilleStruct26 (B *ᵥ coeffDef_70 o) / 2) * this
    rw [X.combinatorics_graph_eq_lem_5066 h e hS, core_arithmetic_eq_lem_2166 X.law X.hf hM hG.polynomial_rings_prop_lem_952.2.1 hc (τ := tau_2 S) hS.2 ht, e1, e2, matrix_linear_eq_lem_9940, artin_galois_eq_lem_10166, artin_galois_ne_zero_lem_124, one_mul,
      combinatorics_graph_eq_lem_4734 hS, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := X.combinatorics_graph_eq_lem_4640 h e hT
  have matrix_linear_le_lem_512 : matrixLinearDef_1370 (arithmeticAction γ.1 T) + D = matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c) + matrixLinearDef_1370 T' := by
    rw [core_arithmetic_ne_zero_lem_70, hD]
    ext i j
    simp only [matrixMatrixDef_14, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, ofReal_add]
    ring
  have hq : ∀ o, ex (core_arithmetic_eq_lem_23704 D o / 2) = 1 := fun o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hM ⟨k, hk⟩ (tau_2 T') hT'.2).1 (polynomial_rings_eq_lem_2610 T' *ᵥ mvpolyPolyDef_182 o))
    have h1 := matrix_linear_eq_lem_10524 T hT κ (measurableDef_2 ▸ en) o i
    rw [show κ * co M T (o, i) = co M T' (o, i) from (congrFun h_step_hyp_62068 _).symm, combinatorics_graph_eq_lem_4734 (X.polynomial_rings_mem_lem_578 h hT), combinatorics_graph_eq_lem_4734 hT', p1, p2,
      ← measurableDef_2, ← hB, mul_left_comm, ← artin_galois_eq_lem_10166, ← add_div, ← combinatorics_graph_eq_lem_4224, ← matrix_linear_le_lem_512, combinatorics_graph_eq_lem_4224, add_div, artin_galois_eq_lem_10166, ← mul_assoc] at h1
    exact (mul_eq_left₀ (mul_ne_zero hi (torus_fourier_ne_zero_lem_4 _))).1 h1.symm
  have h_step_hyp_41072 : matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c) = D := Matrix.ext fun i j => by
    choose n hn using fun o => complex_analytic_eq_lem_138 (hq o)
    obtain ⟨a, ha⟩ : ∃ a : ℤ, D i j = a := by
      rcases matrixDef_20 CoreArithmeticNs3580 i j with h1 | ⟨o, h1⟩
      · exact ⟨2 * n (matrix_linear_le_lem_12 i), by push_cast; linear_combination h1 + 2 * hn (matrix_linear_le_lem_12 i)⟩
      · exact ⟨n o - n (matrix_linear_le_lem_12 i) - n (matrix_linear_le_lem_12 j), by
          push_cast; linear_combination (1 / 2 : ℂ) * h1 + hn o - hn (matrix_linear_le_lem_12 i) - hn (matrix_linear_le_lem_12 j)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℤ, c i j = a' := by
      have h1 : ((γ.1 (matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) : ℤ) : ℚ) = _ :=
        (congrFun (congrFun e _) _).trans (combinatorics_graph_eq_lem_4986 _ _ _ i j)
      have h3 : (((M : ℤ) • B).map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * ((M : ℤ) • B).map Int.cast =
          (((M : ℤ) • B)ᵀ * J (Fin g) ℤ * ((M : ℤ) • B)).map (Int.castRingHom ℚ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        congr 2
        ext (i | i) (j | j) <;> simp [J, one_apply]
      replace h1 := h1.trans (congrArg (fun A : MatrixLinearNs1734 r ℚ => c i j - 2⁻¹ * A i j) h3)
      rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.map_apply, Matrix.smul_apply] at h1
      generalize (Bᵀ * J (Fin g) ℤ * ((M : ℤ) • B)) i j = w at h1
      have h4 : (M : ℚ) = 2 * k := by exact_mod_cast hk
      refine ⟨γ.1 (matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) + k * w, ?_⟩
      simp only [smul_eq_mul, eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_add] at h1 ⊢
      rw [h1, h4]; ring
    have h5 := abs_le.1 (hx i j)
    simp only [Matrix.neg_apply, Matrix.map_apply, ha, ha', intCast_re, Rat.cast_intCast] at h5
    have core_arithmetic_eq_lem_23628 : a' < a + 1 := by exact_mod_cast (by linarith [h5.2] : (a' : ℝ) < a + 1)
    have h7 : a < a' + 1 := by exact_mod_cast (by linarith [h5.1] : (a : ℝ) < a' + 1)
    simp only [matrixMatrixDef_14, submoduleMatrixMatrixDef_2, Matrix.map_apply, ha, ha', Rat.cast_intCast, ofReal_intCast]
    rw [show a' = a by omega]
  rw [h_step_hyp_41072] at matrix_linear_eq_lem_10524 matrix_linear_le_lem_512
  refine ⟨γ, (X.combinatorics_graph_iff_lem_188 γ).2 ⟨h, fun S hS => ?_⟩, ?_⟩
  · obtain ⟨t, ht, e'⟩ := hn (tau_2 S) hS.2
    exact ⟨t, ht, funext fun ⟨o, i⟩ => by rw [matrix_linear_eq_lem_10524 S hS t e', hq, one_mul]; rfl⟩
  · rw [← ((X.abelian_heights_eq_lem_2914 g r).1 T' hT').1, ← ((X.abelian_heights_eq_lem_2914 g r).1 _ (X.polynomial_rings_mem_lem_578 h hT)).1, p1, p2, ← measurableDef_2, ← hB,
      add_right_cancel (matrix_linear_le_lem_512.trans (add_comm _ _))]

theorem core_arithmetic_eq_lem_19028 (hG : CoreArithmeticNs3170 g M c₀ 𝒯) (T : ArtinGaloisNs1088 (g + r)) (hT : T ∈ absDef_574 g r) (Δ : ArtinGaloisNs1088 (g + r)) (s : ℂ) (hΔ : Δ.IsSymm)
    (hd : ∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) : Δ = 0 := by
  have hF := X.hf g M hG.polynomial_rings_prop_lem_952.1 (dvd_trans ⟨2, rfl⟩ hG.polynomial_rings_prop_lem_952.2.1) (tau_2 T) hT.2
  have hs : ∀ t : ℂ, (T + t • Δ).IsSymm := fun t => hT.1.add (hΔ.smul t)
  have t1 : ∀ t : ℂ, tau_2 (T + t • Δ) = tau_2 T + t • tau_2 Δ := fun _ => rfl
  have t2 : ∀ t : ℂ, submoduleDef_176 (T + t • Δ) = submoduleDef_176 T + t • submoduleDef_176 Δ := fun _ => rfl
  have matrix_linear_le_lem_2088 : ∀ t : ℂ, (T + t • Δ).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + t • Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) := fun _ => rfl
  have h0 : ∀ c, deriv (fun t : ℂ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T + t • tau_2 Δ) c) 0 = s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c := fun c => by
    simpa only [matrix_linear_eq_lem_7618 (hs _), matrix_linear_eq_lem_7618 hT.1, t1] using hd (none, c)
  have h1 : tau_2 Δ = 0 := hG.base.core_arithmetic_eq_lem_19028 (tau_2 T) hT.2 _ s (hΔ.submatrix _) h0
  obtain rfl : s = 0 := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.polynomial_rings_prop_lem_952).2.2.2.1 (tau_2 T) hT.2)
    have := h0 c
    simp only [h1, smul_zero, add_zero, deriv_const] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hc
  have h2 : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) 0 0 := fun k => by
    have d0 : DifferentiableAt ℂ (fun (t : ℂ) i j => T i j + t * Δ i j) 0 := by fun_prop
    have d1 := DifferentiableAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => matrix_linear_ne_zero_lem_22 (Matrix.of T') (coreArithmeticDef_1940 k)) 0
      (by simpa only [zero_mul, add_zero] using (((X.mvpoly_poly_eq_lem_1986 g r).1 T hT).2.2.1 (coreArithmeticDef_1940 k)).differentiableAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => co M (T + t • Δ) k) 0 := by
      simp only [abs_eq_zero_lem_256]; exact d1
    have := d2.hasDerivAt
    rwa [hd, zero_mul] at this
  generalize hW : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W at matrix_linear_le_lem_2088
  have h3 : ∀ (t : ℂ) o (c : MatrixLinearNs1568 g M), co M (T + t • Δ) (o, c) = witt_subspace_prop_lem_328 (tau_2 T) (fun i => ((c i : ℕ) : ℝ) / M)
      (submoduleDef_176 T *ᵥ sumDef (mvpolyPolyDef_182 o) + t • submoduleDef_176 Δ *ᵥ sumDef (mvpolyPolyDef_182 o)) *
        ex ((core_arithmetic_eq_lem_23704 W o + t * core_arithmetic_eq_lem_23704 (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o) / 2) := fun t o c => by
    rw [core_arithmetic_eq_lem_23640 (hs t), t1, t2, matrix_linear_le_lem_2088, h1, smul_zero, add_zero, matrix_abs_lt_lem_72, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul]
    rfl
  have h4 : ∀ o, submoduleDef_176 Δ *ᵥ sumDef (mvpolyPolyDef_182 o) = 0 := fun o => by
    obtain ⟨η, hη⟩ := core_arithmetic_exists_lem_1058 (τ := tau_2 T) hT.2 (submoduleDef_176 Δ *ᵥ sumDef (mvpolyPolyDef_182 o))
    obtain ⟨y, hy⟩ := core_arithmetic_exists_lem_1058 (τ := tau_2 T) hT.2 (submoduleDef_176 T *ᵥ sumDef (mvpolyPolyDef_182 o))
    generalize core_arithmetic_eq_lem_23704 (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) = q at h3
    let G : ℂ → ℂ := fun t => ex (-((IsCoreArithmeticLePred4 y + t • IsCoreArithmeticLePred4 η) ⬝ᵥ (mvpolyPolyDef_626 (tau_2 T) y + t • mvpolyPolyDef_626 (tau_2 T) η)) / 2 -
      (core_arithmetic_eq_lem_23704 W o + t * q o) / 2)
    have derivSumDef_2 : DifferentiableAt ℂ G 0 := by unfold G ex dotProduct; fun_prop
    have e : ∀ (t : ℝ) c, convex_measure_eq_lem_120 M (tau_2 T) (y + t • η) c = G t * co M (T + (t : ℂ) • Δ) (o, c) := fun t c => by
      rw [h3, convex_measure_eq_lem_120, convex_measure_eq_lem_46 (τ := tau_2 T) hT.2.1, core_arithmetic_eq_lem_14616, core_arithmetic_eq_lem_14098, core_arithmetic_eq_lem_18502, core_arithmetic_eq_lem_8338, ← hy, ← hη, mul_left_comm, ← artin_galois_eq_lem_10166,
        sub_add_cancel, mul_comm]
    have := hF.2.2.1 y η (deriv G 0 / G 0) fun c => by
      have d := (derivSumDef_2.hasDerivAt.mul (h2 (o, c))).comp_ofReal (z := 0)
      have e0 := e 0 c
      rw [zero_smul, add_zero, ofReal_zero] at e0
      simp only [e]
      rw [e0, ← mul_assoc, div_mul_cancel₀ _ (show G 0 ≠ 0 from torus_fourier_ne_zero_lem_4 _)]
      rw [mul_zero, add_zero] at d
      exact d
    rw [← hη, this, ← zero_smul ℝ (0 : artinGaloisDef_1040 g → ℝ), core_arithmetic_eq_lem_8338, ofReal_zero, zero_smul]
  have h5 : ∀ o, core_arithmetic_eq_lem_23704 (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = 0 := fun o => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (hF.1 (polynomial_rings_eq_lem_2610 T *ᵥ mvpolyPolyDef_182 o))
    rw [convex_measure_eq_lem_120, convex_measure_eq_lem_46 (τ := tau_2 T) hT.2.1, det_eq_lem_350 hT] at hc
    have d := h2 (o, c)
    simp only [h3, h4, smul_zero, add_zero] at d
    generalize core_arithmetic_eq_lem_23704 (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = q at d ⊢
    have d1 := ((((((hasDerivAt_id (0 : ℂ)).mul_const q).const_add (core_arithmetic_eq_lem_23704 W o)).div_const 2).const_mul
      (2 * Real.pi * I)).cexp).const_mul (witt_subspace_prop_lem_328 (tau_2 T) (fun i => ((c i : ℕ) : ℝ) / M) (submoduleDef_176 T *ᵥ sumDef (mvpolyPolyDef_182 o)))
    have d2 := (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 (d1.unique d)).resolve_left
      (right_ne_zero_of_mul hc))).resolve_left (exp_ne_zero _))).resolve_left two_pi_I_ne_zero
    linear_combination 2 * d2
  have core_arithmetic_eq_lem_23628 : ∀ i j, Δ (Fin.castAdd r i) (Fin.natAdd g j) = 0 := fun i j => by
    have := congrFun (h4 (matrix_linear_le_lem_12 j)) i
    rwa [combinatorics_graph_eq_lem_4616, mulVec_single_one] at this
  ext a b
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) b
  · exact congrFun (congrFun h1 i) j
  · exact core_arithmetic_eq_lem_23628 i j
  · exact (hΔ.apply _ _).trans (core_arithmetic_eq_lem_23628 j i)
  · rcases matrixDef_20 (hΔ.submatrix (Fin.natAdd g)) i j with h | ⟨o, h⟩
    · exact h.trans (h5 _)
    · rw [h5, h5, h5, sub_zero, sub_zero] at h
      exact (mul_eq_zero.1 h).resolve_left two_ne_zero

end CoreArithmeticNs104

end OptimalSubvarieties.B
