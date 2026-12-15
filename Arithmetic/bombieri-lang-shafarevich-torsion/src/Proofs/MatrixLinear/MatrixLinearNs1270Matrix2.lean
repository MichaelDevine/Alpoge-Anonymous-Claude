import Proofs.CoreArithmetic.CoreArithmeticNs4000CoreArithmeticEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  (e : μ ≃ ι × κ)
def matrixDef_2 (R : Type) [CommRing R] : Matrix ι ι R →ₐ[R] Matrix μ μ R :=
  AlgHom.ofLinearMap
    { toFun A := (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      map_add' A B := by rw [add_kronecker]; rfl
      map_smul' c A := by rw [smul_kronecker]; rfl }
    (by change ((1 : Matrix ι ι R) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e = 1
        rw [one_kronecker_one, submatrix_one_equiv])
    fun A B => by
      change ((A * B) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e =
        (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e * (B ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      rw [submatrix_mul_equiv, ← mul_kronecker_mul, mul_one]
variable {R R' : Type} [CommRing R] [CommRing R']
theorem matrix_eq_lem_1230 (A : Matrix ι ι R) : matrixDef_2 e R A = (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e := rfl
theorem matrix_eq_zero_lem_184 (A : Matrix ι ι R) (i j : μ) : matrixDef_2 e R A i j = if (e i).2 = (e j).2 then A (e i).1 (e j).1 else 0 := by
  simp [matrix_eq_lem_1230, one_apply]
theorem matrix_lt_lem_38 (f : R → R') (h : f 0 = 0) (A : Matrix ι ι R) : (matrixDef_2 e R A).map f = matrixDef_2 e R' (A.map f) := by
  ext i j; simp only [map_apply, matrix_eq_zero_lem_184]; split_ifs <;> simp [h]
theorem matrix_card_eq_lem_4 (A : Matrix ι ι R) : (matrixDef_2 e R A)ᵀ = matrixDef_2 e R Aᵀ := by
  ext i j; simp only [transpose_apply, matrix_eq_zero_lem_184, eq_comm]
theorem matrix_inj_card_eq_lem (A : Matrix ι ι R) : (matrixDef_2 e R A).trace = Fintype.card κ * A.trace := by
  refine (Equiv.sum_comp e fun p => (A ⊗ₖ (1 : Matrix κ κ R)) p p).trans ((trace_kronecker _ _).trans ?_)
  rw [trace_one, mul_comm]
theorem matrix_det_inj_eq_lem_4 (k : ι → κ) : Function.Injective (matrixDef_2 e R) := fun A B h => by
  ext i j
  simpa [matrix_eq_zero_lem_184] using congrFun (congrFun h (e.symm (i, k i))) (e.symm (j, k i))
theorem matrix_linear_eq_of_matrix_det_lem_18 {A : Matrix ι ι R} (h : IsUnit A.det) : (matrixDef_2 e R A)⁻¹ = matrixDef_2 e R A⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, mul_nonsing_inv _ h, map_one])
def core_arithmetic_eq_lem_154 {X : Type} (y : μ → X) (k : κ) : ι → X := fun j => y (e.symm (j, k))
theorem sum_eq_of_matrix_lem_308 (A : Matrix ι ι R) (y : μ → R) (k : κ) : core_arithmetic_eq_lem_154 e (matrixDef_2 e R A *ᵥ y) k = A *ᵥ core_arithmetic_eq_lem_154 e y k := by
  ext i
  simp only [core_arithmetic_eq_lem_154, mulVec, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp [matrix_eq_zero_lem_184]
omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
theorem matrix_sum_eq_lem_114 (x y : μ → R) : x ⬝ᵥ y = ∑ k, core_arithmetic_eq_lem_154 e x k ⬝ᵥ core_arithmetic_eq_lem_154 e y k := by
  simp only [core_arithmetic_eq_lem_154, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
theorem matrix_eq_lem_86 {Y : Matrix ι ι ℝ} (h : Y.PosDef) : (matrixDef_2 e ℝ Y).PosDef := (h.kronecker PosDef.one).submatrix e.injective
theorem matrix_eq_lem_1358 (A : Matrix ι ι ℤ) : polynomial_rings_eq_of_matrix_lem_166 (matrixDef_2 e ℤ A) = matrixDef_2 e ℂ (polynomial_rings_eq_of_matrix_lem_166 A) := matrix_lt_lem_38 e _ (map_zero _) A
theorem matrix_sum_eq_lem_154 (A : Matrix ι ι ℝ) : matrixMatrixDef_14 (matrixDef_2 e ℝ A) = matrixDef_2 e ℂ (matrixMatrixDef_14 A) := matrix_lt_lem_38 e _ (map_zero _) A
theorem sum_prod_eq_of_matrix_lem_18 (Ω : Matrix ι ι ℤ) (x y : μ → ℂ) : artinGaloisDef_26 (matrixDef_2 e ℤ Ω) x y = ∑ k, artinGaloisDef_26 Ω (core_arithmetic_eq_lem_154 e x k) (core_arithmetic_eq_lem_154 e y k) := by
  simp only [artinGaloisDef_26, matrix_eq_lem_1358, matrix_sum_eq_lem_114 e, sum_eq_of_matrix_lem_308]
omit [DecidableEq κ] in
theorem matrix_sum_prod_eq_lem (f : κ → ℂ) : ex (∑ k, f k) = ∏ k, ex (f k) := by simp only [ex, Finset.mul_sum, exp_sum]
theorem matrix_prod_exists_lem_4 {N : ℕ} {A B : Matrix ι ι ℤ} (h : MatrixLinearNs774 N A B) : MatrixLinearNs774 N (matrixDef_2 e ℤ A) (matrixDef_2 e ℤ B) := fun i j => by
  rw [← map_sub, matrix_eq_zero_lem_184]; split_ifs
  exacts [h _ _, dvd_zero _]

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {χ' : (μ → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ h_step_hyp_59700 : (ι → ℂ) → ℂ}
  {witt_fld h_step_hyp_3756 : (μ → ℂ) → ℂ}
theorem prod_ne_zero_lem_58 (D : SchemesCurvesNs262 Ω χ J Θ) (D' : SchemesCurvesNs262 (matrixDef_2 e ℤ Ω) χ' (matrixDef_2 e ℝ J) witt_fld) (h : ∀ m, χ' m = ∏ k, χ (core_arithmetic_eq_lem_154 e m k)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (core_arithmetic_eq_lem_154 e y k) = c * witt_fld y := by
  suffices H : ∃ c : ℂ, (fun y => ∏ k, Θ (core_arithmetic_eq_lem_154 e y k)) = c • witt_fld by
    obtain ⟨c, hc⟩ := H
    obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
    refine ⟨c, ?_, fun y => congrFun hc y⟩
    rintro rfl
    have := congrFun hc fun i => y₀ (e i).1
    rw [zero_smul] at this
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 this
    exact hy (Eq.trans (by congr 1; ext j; simp [core_arithmetic_eq_lem_154]) hk)
  refine D'.uniq _ ⟨⟨?_, fun p q => ?_⟩, fun v core_arithmetic_eq_lem_15176 y => ?_⟩ fun m => complex_analytic_iff_lem_46.2 fun y => ?_
  · exact continuous_finset_prod _ fun k _ => D.artin_galois_prop_lem_1672.1.1.comp (by unfold core_arithmetic_eq_lem_154; fun_prop)
  · exact Differentiable.fun_finset_prod fun k _ => D.artin_galois_prop_lem_1672.1.2 (core_arithmetic_eq_lem_154 e p k) (core_arithmetic_eq_lem_154 e q k)
  · rw [sum_prod_eq_of_matrix_lem_18, ← Finset.sum_neg_distrib, Finset.sum_div, matrix_sum_prod_eq_lem, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => D.artin_galois_prop_lem_1672.2 (core_arithmetic_eq_lem_154 e v k) ?_ (core_arithmetic_eq_lem_154 e y k)
    rw [← sum_eq_of_matrix_lem_308, ← matrix_sum_eq_lem_154, core_arithmetic_eq_lem_15176]; rfl
  · rw [sum_prod_eq_of_matrix_lem_18, Finset.sum_div, matrix_sum_prod_eq_lem, h, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => D.complex_analytic_mem_lem_106 (core_arithmetic_eq_lem_154 e m k) (core_arithmetic_eq_lem_154 e y k)
theorem matrix_linear_eq_of_matrix_prod_lem {σ : ℂ ≃+* ℂ} {u : ℕ → Matrix ι ι ℤ} (h : MatrixLinearNs1674 Ω σ Θ h_step_hyp_59700 u)
    (h1 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (core_arithmetic_eq_lem_154 e y k) = c * witt_fld y) (h2 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, h_step_hyp_59700 (core_arithmetic_eq_lem_154 e y k) = c * h_step_hyp_3756 y) :
    MatrixLinearNs1674 (matrixDef_2 e ℤ Ω) σ witt_fld h_step_hyp_3756 fun N => matrixDef_2 e ℤ (u N) := by
  obtain ⟨c, c0, hc⟩ := h1
  obtain ⟨d, d0, hd⟩ := h2
  obtain ⟨a, a0, core_arithmetic_eq_lem_15176⟩ := h.val
  have s0 : σ c ≠ 0 := by simpa using c0
  refine ⟨fun N N' x y => matrix_prod_exists_lem_4 e (h.core_arithmetic_ne_zero_lem_468 N N' x y), fun N hN => (h.mul N hN).imp fun k hk => ⟨hk.1, ?_⟩,
    (σ c)⁻¹ * ((∏ _k : κ, a) * d), mul_ne_zero (inv_ne_zero s0) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => a0) d0),
    fun N N' x y z ⟨m, hm⟩ => ?_⟩
  · rw [matrix_card_eq_lem_4, ← map_mul, ← map_mul, ← map_smul]; exact matrix_prod_exists_lem_4 e hk.2
  · rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ s0, ← map_mul, ← hc, map_prod, mul_assoc, ← hd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [matrix_eq_lem_1358, sum_eq_of_matrix_lem_308]
    exact core_arithmetic_eq_lem_15176 N N' x y _ ⟨core_arithmetic_eq_lem_154 e m k, funext fun j => congrFun hm _⟩
end

variable {g G : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (ε : Fin G ≃ Fin g × κ)
def complexAnalyticDef_42 : artinGaloisDef_1040 G ≃ artinGaloisDef_1040 g × κ := (ε.sumCongr ε).trans (Equiv.sumProdDistrib _ _ _).symm
theorem matrix_linear_eq_of_matrix_lem_1422 {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) :
    matrixDef_2 (complexAnalyticDef_42 ε) R (fromBlocks a b c d) = fromBlocks (matrixDef_2 ε R a) (matrixDef_2 ε R b) (matrixDef_2 ε R c) (matrixDef_2 ε R d) := by
  ext (i | i) (j | j) <;> rfl
theorem matrix_linear_mem_lem_1696 (R : Type) [CommRing R] : matrixDef_2 (complexAnalyticDef_42 ε) R (J (Fin g) R) = J (Fin G) R := by
  rw [J, matrix_linear_eq_of_matrix_lem_1422, map_zero, map_neg, map_one, J]
theorem matrix_det_prod_exists_lem_2 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : matrixDef_2 ε ℂ τ ∈ absDef_314 G ∧ artinGaloisDef_132 (matrixDef_2 ε ℂ τ) = matrixDef_2 (complexAnalyticDef_42 ε) ℝ (artinGaloisDef_132 τ) := by
  refine ⟨⟨by rw [Matrix.IsSymm, matrix_card_eq_lem_4, h.1.eq], by rw [matrix_lt_lem_38 ε _ zero_im]; exact matrix_eq_lem_86 ε h.2⟩, ?_⟩
  rw [artinGaloisDef_132, artinGaloisDef_132, matrix_linear_eq_of_matrix_lem_1422, matrix_lt_lem_38 ε _ zero_im, matrix_lt_lem_38 ε _ zero_re, matrix_linear_eq_of_matrix_det_lem_18 ε h.2.det_pos.ne'.isUnit]
  simp only [map_mul, map_neg, map_add]
theorem prod_ne_zero_lem_56 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, artinGaloisDef_1422 τ (core_arithmetic_eq_lem_154 (complexAnalyticDef_42 ε) y k) = c * artinGaloisDef_1422 (matrixDef_2 ε ℂ τ) y := by
  refine prod_ne_zero_lem_58 (complexAnalyticDef_42 ε) (χ' := polynomial_rings_prop_of_mvpoly_poly_lem_412) (schemesCurvesDef_320 l1 h) ?_ fun m => ?_
  · rw [matrix_linear_mem_lem_1696, ← (matrix_det_prod_exists_lem_2 ε h).2]; exact schemesCurvesDef_320 l1 (matrix_det_prod_exists_lem_2 ε h).1
  · rw [polynomial_rings_prop_of_mvpoly_poly_lem_412, matrix_sum_eq_lem_114 ε, Finset.sum_div, matrix_sum_prod_eq_lem]; rfl
theorem matrix_linear_eq_lem_5328 (l1 : coefficientNorm) {σ : ℂ ≃+* ℂ} {τ τ' : ArtinGaloisNs1088 g} {u : ℕ → AbelianHeightsNs14 g ℤ} (h : SchemesCurvesNs244 σ τ τ' u) :
    SchemesCurvesNs244 σ (matrixDef_2 ε ℂ τ) (matrixDef_2 ε ℂ τ') fun N => matrixDef_2 (complexAnalyticDef_42 ε) ℤ (u N) := by
  refine core_arithmetic_iff_lem_432.2 ⟨(matrix_det_prod_exists_lem_2 ε h.src).1, (matrix_det_prod_exists_lem_2 ε h.tgt).1, ?_⟩
  rw [← matrix_linear_mem_lem_1696 ε]
  exact matrix_linear_eq_of_matrix_prod_lem (complexAnalyticDef_42 ε) (core_arithmetic_iff_lem_432.1 h).2.2 (prod_ne_zero_lem_56 ε l1 h.src) (prod_ne_zero_lem_56 ε l1 h.tgt)

theorem matrix_linear_eq_lem_7248 (A : AbelianHeightsNs14 g ℚ) : toR (matrixDef_2 (complexAnalyticDef_42 ε) ℚ A) = matrixDef_2 (complexAnalyticDef_42 ε) ℝ (toR A) := matrix_lt_lem_38 _ _ Rat.cast_zero A
theorem matrix_linear_eq_lem_3366 (A : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (matrixDef_2 (complexAnalyticDef_42 ε) ℤ A) = matrixDef_2 (complexAnalyticDef_42 ε) ℚ (combinatoricsGraphDef_32 A) := matrix_lt_lem_38 _ _ Int.cast_zero A
abbrev matrixLinearDef_724 : AbelianHeightsNs14 g ℚ →ₗ⁅ℚ⁆ AbelianHeightsNs14 G ℚ := (matrixDef_2 (complexAnalyticDef_42 ε) ℚ).toLieHom
theorem submodule_mem_lem_98 (𝔩 : Lie g) : matrixLinearDef_666 (𝔩.map (matrixLinearDef_724 ε)) = (matrixLinearDef_666 𝔩).map (matrixDef_2 (complexAnalyticDef_42 ε) ℝ).toLinearMap := by
  rw [matrixLinearDef_666, matrixLinearDef_666, submoduleDef_216, submoduleDef_216, Submodule.map_span, Set.image_image]
  congr 1; ext Y
  exact ⟨fun ⟨_, ⟨A, a, b⟩, c⟩ => ⟨A, a, by rw [← c, ← b]; exact (matrix_linear_eq_lem_7248 ε A).symm⟩,
    fun ⟨A, a, b⟩ => ⟨_, ⟨A, a, rfl⟩, (matrix_linear_eq_lem_7248 ε A).trans b⟩⟩
theorem matrix_linear_mem_lem_1840 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (k : artinGaloisDef_1040 g → κ) (𝔥 : Lie G) {Y : AbelianHeightsNs14 g ℝ} (h : matrixDef_2 (complexAnalyticDef_42 ε) ℝ Y ∈ matrixLinearDef_666 𝔥) :
    Y ∈ matrixLinearDef_666 (𝔥.comap (matrixLinearDef_724 ε)) := by
  have t : matrixLinearDef_666 (⊤ : Lie g) = ⊤ := by simpa using (core_arithmetic_le_lem_2090 g).1 ∅
  have i := (core_arithmetic_le_lem_2090 G).1 {𝔥, (⊤ : Lie g).map (matrixLinearDef_724 ε)}
  have j : 𝔥 ⊓ (⊤ : Lie g).map (matrixLinearDef_724 ε) = (𝔥.comap (matrixLinearDef_724 ε)).map (matrixLinearDef_724 ε) := by
    ext A
    exact ⟨fun ⟨a, B, _, b⟩ => ⟨B, by subst b; exact a, b⟩, fun ⟨B, a, b⟩ => ⟨by subst b; exact a, B, trivial, b⟩⟩
  rw [sInf_pair, iInf_pair, j, submodule_mem_lem_98, submodule_mem_lem_98, t] at i
  obtain ⟨Y', a, b⟩ := i.ge ⟨h, Y, trivial, rfl⟩
  rwa [← matrix_det_inj_eq_lem_4 (complexAnalyticDef_42 ε) k b]
theorem matrix_linear_le_lem_116 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (k : artinGaloisDef_1040 g → κ) {τ : ArtinGaloisNs1088 g} {𝔩 : Lie g} (h : CoreArithmeticNs236 𝔩 τ) :
    CoreArithmeticNs236 (𝔩.map (matrixLinearDef_724 ε)) (matrixDef_2 ε ℂ τ) ∧ (𝔩 ≤ submoduleDef_14 τ → 𝔩.map (matrixLinearDef_724 ε) ≤ submoduleDef_14 (matrixDef_2 ε ℂ τ)) := by
  obtain ⟨p1, p2⟩ := matrix_det_prod_exists_lem_2 ε h.1.1
  refine ⟨⟨⟨p1, ?_, ?_⟩, fun h_step_hyp_27536 b => LieSubalgebra.map_le_iff_le_comap.2 (h.2 _ fun Y y => matrix_linear_mem_lem_1840 ε core_arithmetic_le_lem_2090 k _ (b ⟨?_, ?_⟩))⟩,
    fun a => LieSubalgebra.map_le_iff_le_comap.2 (a.trans (((core_arithmetic_le_lem_2090 g).2.2.2.2 τ h.1.1).2 _ (matrix_linear_mem_lem_1840 ε core_arithmetic_le_lem_2090 k _ ?_)))⟩
  · rintro _ ⟨A, a, rfl⟩
    change (matrixDef_2 (complexAnalyticDef_42 ε) ℚ A)ᵀ * _ + _ * matrixDef_2 (complexAnalyticDef_42 ε) ℚ A = 0
    rw [matrix_card_eq_lem_4, ← matrix_linear_mem_lem_1696 ε, ← map_mul, ← map_mul, ← map_add, h.1.2.1 A a, map_zero]
  · rintro _ ⟨A, a, rfl⟩
    change _ * toR (matrixDef_2 (complexAnalyticDef_42 ε) ℚ A) - toR (matrixDef_2 (complexAnalyticDef_42 ε) ℚ A) * _ ∈ _
    rw [submodule_mem_lem_98, matrix_linear_eq_lem_7248, p2, ← map_mul, ← map_mul, ← map_sub]
    exact ⟨_, h.1.2.2 A a, rfl⟩
  · rw [submodule_mem_lem_98]; exact ⟨Y, y.1, rfl⟩
  · change artinGaloisDef_132 _ * matrixDef_2 (complexAnalyticDef_42 ε) ℝ Y + matrixDef_2 (complexAnalyticDef_42 ε) ℝ Y * artinGaloisDef_132 _ = 0
    rw [p2, ← map_mul, ← map_mul, ← map_add, show artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ = 0 from y.2, map_zero]
  · rw [← p2]; exact ((core_arithmetic_le_lem_2090 G).2.2.2.2 _ p1).1.2.2

end PureShimura.MatrixLinearNs1270
