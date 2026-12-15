import Proofs.MatrixLinear.MatrixLinearNs812NormExists136

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs812
open Matrix MatrixLinearNs642.B
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 absDef_314 artinGaloisDef_132 combinatoricsGraphDef_32 toR TensorLiouvilleNs68 coefficientNorm ArtinGaloisNs94 ConvexMeasureNs386)
variable {g n : ℕ}
section
variable {R : Type} [Field R] [CharZero R]
omit [CharZero R] in
def ev (x : artinGaloisDef_1040 g → R) : AbelianHeightsNs14 g R →ₗ[R] artinGaloisDef_1040 g → R := ⟨⟨fun A => A *ᵥ x, fun A B => add_mulVec A B x⟩, fun c A => smul_mulVec c A x⟩

theorem matrix_linear_eq_lem_6714 (φ : AbelianHeightsNs14 g R →ₗ[R] AbelianHeightsNs14 g R) (h1 : ∀ A, PolynomialRingsNs660 A → PolynomialRingsNs660 (φ A))
    (h2 : ∀ A B, PolynomialRingsNs660 A → PolynomialRingsNs660 B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) {e f w : artinGaloisDef_1040 g → R} {c : R} (coreArithmeticDef_570 : artinGaloisDef_26 e f = 1)
    (c0 : c ≠ 0) (polynomial_rings_lt_lem_158 : w ≠ 0) (hw : φ (cont_measurable_norm_eq_lem e e) = c • cont_measurable_norm_eq_lem w w) : ∃ β : AbelianHeightsNs14 g R, (∀ A, PolynomialRingsNs660 A → φ A * β = β * A) ∧
      (∀ u, φ (cont_measurable_norm_eq_lem u u) = c • cont_measurable_norm_eq_lem (β *ᵥ u) (β *ᵥ u)) ∧ ∀ u v, c * artinGaloisDef_26 (β *ᵥ u) (β *ᵥ v) = artinGaloisDef_26 u v := by
  have matrix_det_deriv_eq_lem_18 : artinGaloisDef_26 f e = -1 := by rw [matrix_linear_eq_lem_6306, coreArithmeticDef_570]
  have submoduleDef_176 : ∀ r, c • cont_measurable_norm_eq_lem r w = 0 → r = 0 := fun r h => matrix_linear_eq_zero_lem_1366 polynomial_rings_lt_lem_158 ((smul_eq_zero.1 h).resolve_left c0)
  have linear_recurrence_eq_lem_476 : ∀ A, PolynomialRingsNs660 A → φ (cont_measurable_norm_eq_lem (A *ᵥ e) e) = c • cont_measurable_norm_eq_lem (φ A *ᵥ w) w := fun A a => by
    have := h2 A _ a (matrix_linear_eq_lem_13444 e e)
    rw [matrix_linear_eq_lem_11418 a, hw, mul_smul_comm, smul_mul_assoc, ← smul_sub, matrix_linear_eq_lem_11418 (h1 A a), det_ne_zero_of_matrix_lem_30 e, det_ne_zero_of_matrix_lem_30 w, map_add] at this
    linear_combination (norm := module) (2 : R)⁻¹ • this
  have mvpoly_poly_ideal_mem_lem_34 : ∀ v, ∃ A, PolynomialRingsNs660 A ∧ A *ᵥ e = v := fun v => ⟨-cont_measurable_norm_eq_lem v f - (artinGaloisDef_26 v e / 2) • cont_measurable_norm_eq_lem f f,
    (submoduleDef_240 g R).sub_mem ((submoduleDef_240 g R).neg_mem (matrix_linear_eq_lem_13444 v f)) ((submoduleDef_240 g R).smul_mem _ (matrix_linear_eq_lem_13444 f f)), by
      rw [sub_mulVec, neg_mulVec, smul_mulVec, matrix_linear_eq_lem_11086, matrix_linear_eq_lem_11086, matrix_det_deriv_eq_lem_18]; module⟩
  obtain ⟨σ, hσ⟩ := (ev e ∘ₗ (submoduleDef_240 g R).subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun v => let ⟨A, a, q⟩ := mvpoly_poly_ideal_mem_lem_34 v; ⟨⟨A, a⟩, q⟩)
  obtain ⟨β, K⟩ : ∃ β : AbelianHeightsNs14 g R, ∀ A, PolynomialRingsNs660 A → φ A *ᵥ w = β *ᵥ A *ᵥ e :=
    ⟨LinearMap.toMatrix' (ev w ∘ₗ φ ∘ₗ (submoduleDef_240 g R).subtype ∘ₗ σ), fun A a => by
      rw [← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix']
      have := linear_recurrence_eq_lem_476 _ ((submoduleDef_240 g R).sub_mem a (σ (A *ᵥ e)).2)
      rw [sub_mulVec, show (σ (A *ᵥ e)).1 *ᵥ e = A *ᵥ e from LinearMap.congr_fun hσ _, artin_galois_exists_lem_1032, sub_self, map_zero, map_sub,
        sub_mulVec] at this
      exact sub_eq_zero.1 (submoduleDef_176 _ this.symm)⟩
  have S1 : ∀ v, φ (cont_measurable_norm_eq_lem v e) = c • cont_measurable_norm_eq_lem (β *ᵥ v) w := fun v => by
    obtain ⟨A, a, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 v
    rw [linear_recurrence_eq_lem_476 A a, K A a]
  have be : β *ᵥ e = w := sub_eq_zero.1 (submoduleDef_176 _ (by rw [artin_galois_exists_lem_1032, smul_sub, ← S1, hw, sub_self]))
  obtain ⟨d, hd⟩ : ∃ d : AbelianHeightsNs14 g R → (artinGaloisDef_1040 g → R) → artinGaloisDef_1040 g → R, ∀ A v, d A v = φ A *ᵥ β *ᵥ v - β *ᵥ A *ᵥ v := ⟨_, fun _ _ => rfl⟩
  have CoreArithmeticNs2740 : ∀ A, PolynomialRingsNs660 A → ∀ v, φ (cont_measurable_norm_eq_lem (A *ᵥ e) v) = c • cont_measurable_norm_eq_lem (β *ᵥ A *ᵥ e) (β *ᵥ v) + c • cont_measurable_norm_eq_lem (d A v) w := fun A a v => by
    have := h2 A _ a (matrix_linear_eq_lem_13444 v e)
    rw [matrix_linear_eq_lem_11418 a, map_add, S1, S1, mul_smul_comm, smul_mul_assoc, ← smul_sub, matrix_linear_eq_lem_11418 (h1 A a), K A a, det_ne_zero_of_matrix_lem_30 v,
      det_ne_zero_of_matrix_lem_30 (β *ᵥ v)] at this
    rw [hd, artin_galois_exists_lem_1032]
    linear_combination (norm := module) this
  have a : ∀ A t, PolynomialRingsNs660 A → A *ᵥ e = t • e → ∀ v, d A v = 0 := fun A (t : R) a q v => submoduleDef_176 _ (by
    have := CoreArithmeticNs2740 A a v
    rw [q, mulVec_smul, matrix_linear_eq_lem_13956, matrix_linear_eq_lem_13956, map_smul, det_ne_zero_of_matrix_lem_30 e, S1, be, det_ne_zero_of_matrix_lem_30 w] at this
    linear_combination (norm := module) -this)
  have b : ∀ A, PolynomialRingsNs660 A → φ A *ᵥ β *ᵥ e = β *ᵥ A *ᵥ e := fun A a => by rw [be, K A a]
  have he : ∀ x, cont_measurable_norm_eq_lem x e *ᵥ e = artinGaloisDef_26 x e • e := fun x => by rw [matrix_linear_eq_lem_11086, matrix_linear_eq_zero_of_matrix_lem_38, zero_smul, zero_add]
  have st : ∀ x F B v, PolynomialRingsNs660 F → F *ᵥ e = x → PolynomialRingsNs660 B →
      φ (cont_measurable_norm_eq_lem x e) *ᵥ d B v = artinGaloisDef_26 e (B *ᵥ e) • d F v + artinGaloisDef_26 e v • d B x + artinGaloisDef_26 e x • d B v := fun x F B v p q r => by
    have aH : ∀ v, φ (cont_measurable_norm_eq_lem x e) *ᵥ β *ᵥ v = β *ᵥ cont_measurable_norm_eq_lem x e *ᵥ v := fun v => sub_eq_zero.1 (hd _ v ▸ a _ _ (matrix_linear_eq_lem_13444 x e) (he x) v)
    have := a (cont_measurable_norm_eq_lem x e * B - B * cont_measurable_norm_eq_lem x e + artinGaloisDef_26 x e • B - artinGaloisDef_26 e (B *ᵥ e) • F) (artinGaloisDef_26 x (B *ᵥ e)) ((submoduleDef_240 g R).sub_mem
      ((submoduleDef_240 g R).add_mem (matrix_linear_eq_lem_2094 (matrix_linear_eq_lem_13444 x e) r) ((submoduleDef_240 g R).smul_mem _ r)) ((submoduleDef_240 g R).smul_mem _ p)) (by
        rw [sub_mulVec, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, he, q, matrix_linear_eq_lem_11086,
          mulVec_smul]
        module) v
    rw [hd, map_sub, map_add, map_smul, map_smul, h2 _ _ (matrix_linear_eq_lem_13444 x e) r] at this
    simp only [hd, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_add, mulVec_smul, aH, matrix_linear_eq_lem_11086,
      b B r, matrix_linear_eq_lem_6306 x e] at this ⊢
    linear_combination (norm := module) this
  have mvpolyPolyDef_574 : ∀ x, c * artinGaloisDef_26 (β *ᵥ x) w = artinGaloisDef_26 x e := fun x => smul_left_injective R polynomial_rings_lt_lem_158 (by
    have := K _ (matrix_linear_eq_lem_13444 x e)
    rwa [he, mulVec_smul, be, S1, smul_mulVec, matrix_linear_eq_lem_11086, matrix_linear_eq_zero_of_matrix_lem_38, zero_smul, zero_add, smul_smul] at this)
  have n0 : ∀ B v, PolynomialRingsNs660 B → artinGaloisDef_26 w (d B v) = 0 := fun B v r => by
    obtain ⟨F, p, q⟩ := mvpoly_poly_ideal_mem_lem_34 e
    have := st e F B v p q r
    rw [a F 1 p (by rw [q, one_smul]), hd B e, b B r, sub_self, matrix_linear_eq_zero_of_matrix_lem_38, hw, smul_mulVec, matrix_linear_eq_lem_11086, ← two_smul R, smul_zero, smul_zero,
      zero_smul, add_zero, add_zero] at this
    simpa [c0, polynomial_rings_lt_lem_158] using this
  have kill : ∀ z (k : ℕ), artinGaloisDef_26 w z = 0 → φ (cont_measurable_norm_eq_lem f e) *ᵥ z = (k + 1 : R) • z → z = 0 := fun z k p q => by
    rw [S1, smul_mulVec, matrix_linear_eq_lem_11086, p, zero_smul, zero_add] at q
    have := congrArg (artinGaloisDef_26 (β *ᵥ f)) q
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm, mvpolyPolyDef_574, matrix_det_deriv_eq_lem_18] at this
    have t : artinGaloisDef_26 (β *ᵥ f) z = 0 := (mul_eq_zero.1 (by linear_combination -this : (k + 2 : R) * artinGaloisDef_26 (β *ᵥ f) z = 0)).resolve_left
      (by exact_mod_cast (k + 1).succ_ne_zero)
    rw [t, zero_smul, smul_zero] at q
    exact (smul_eq_zero.1 q.symm).resolve_left (by exact_mod_cast k.succ_ne_zero)
  obtain ⟨F, p, q⟩ := mvpoly_poly_ideal_mem_lem_34 f
  have d1 : d F f = 0 := kill _ 2 (n0 _ _ p) (by rw [st f F F f p q p, q, coreArithmeticDef_570]; module)
  have d2 : ∀ v, d F v = 0 := fun v => kill _ 1 (n0 _ _ p) (by rw [st f F F v p q p, q, coreArithmeticDef_570, d1]; module)
  have d3 : ∀ B, PolynomialRingsNs660 B → d B f = 0 := fun B r => kill _ 1 (n0 _ _ r) (by rw [st f F B f p q r, coreArithmeticDef_570, d1]; module)
  have core_arithmetic_le_lem_3474 : ∀ B, PolynomialRingsNs660 B → ∀ v, d B v = 0 := fun B r v => kill _ 0 (n0 _ _ r) (by rw [st f F B v p q r, coreArithmeticDef_570, d2, d3 B r]; module)
  refine ⟨β, fun A a => norm_exists_lem_136 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← hd, core_arithmetic_le_lem_3474 A a], fun u => ?_,
    fun u v => smul_left_injective R polynomial_rings_lt_lem_158 ?_⟩
  · obtain ⟨A, a, q⟩ := mvpoly_poly_ideal_mem_lem_34 u
    have := CoreArithmeticNs2740 A a u
    rwa [core_arithmetic_le_lem_3474 A a, q, ← zero_smul R w, matrix_linear_eq_lem_13956, zero_smul, smul_zero, add_zero] at this
  · have := core_arithmetic_le_lem_3474 _ (matrix_linear_eq_lem_13444 u e) v
    rw [hd, S1, smul_mulVec, matrix_linear_eq_lem_11086, matrix_linear_eq_lem_11086, mulVec_add, mulVec_smul, mulVec_smul, be, matrix_linear_eq_lem_6306 w, matrix_linear_eq_lem_6306 e, ← mvpolyPolyDef_574 v] at this
    linear_combination (norm := module) this
end

def MatrixLinearNs1438 (Y : AbelianHeightsNs14 g ℚ) : Prop := PolynomialRingsNs660 Y ∧ ∃ τ ∈ absDef_314 g, artinGaloisDef_132 τ = toR Y
theorem matrix_eq_lem_766 (A B : AbelianHeightsNs14 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem matrix_abs_lt_lem_42 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite Rat.cast]
theorem MatrixLinearNs1438.core_arithmetic_eq_zero_lem_8 (l1 : coefficientNorm) {Y : AbelianHeightsNs14 g ℚ} (h : MatrixLinearNs1438 Y) : Y * Y = -1 ∧ ∀ u, artinGaloisDef_26 u (Y *ᵥ u) ≤ 0 := by
  obtain ⟨-, τ, t, e⟩ := h
  obtain ⟨a, -, p, -⟩ := (l1 g).1 τ t
  refine ⟨matrix_inj_eq_lem_2 (by rw [matrix_eq_lem_766, ← e, a]; exact ((map_neg (Rat.castHom ℝ).mapMatrix 1).trans (by rw [map_one])).symm),
    fun u => ?_⟩
  have := p.posSemidef.dotProduct_mulVec_nonneg fun i => (u i : ℝ)
  rw [star_trivial, MatrixLinearNs2372.matrixMatrixDef_250, e, ← matrix_abs_lt_lem_42, ← matrix_eq_lem_766, neg_mulVec, dotProduct_neg, neg_nonneg] at this
  rw [matrix_sum_eq_lem_172, mulVec_mulVec]
  simp only [dotProduct, mulVec, toR, map_apply] at this ⊢
  exact_mod_cast this
theorem matrix_linear_prop_lem_28 (sqrtNormIntegralDef : ArtinGaloisNs94) (e : artinGaloisDef_1040 g → ℚ) (t : ℚ) : MatrixLinearNs1438 (J (Fin g) ℚ + t • (cont_measurable_norm_eq_lem e e * J (Fin g) ℚ - J (Fin g) ℚ * cont_measurable_norm_eq_lem e e) +
    (t ^ 2 * (2 * e ⬝ᵥ e)) • cont_measurable_norm_eq_lem e e) := by
  refine ⟨(submoduleDef_240 g ℚ).add_mem ((submoduleDef_240 g ℚ).add_mem matrix_linear_eq_lem_13044 ((submoduleDef_240 g ℚ).smul_mem _ (matrix_linear_eq_lem_2094 (matrix_linear_eq_lem_13444 e e) matrix_linear_eq_lem_13044)))
    ((submoduleDef_240 g ℚ).smul_mem _ (matrix_linear_eq_lem_13444 e e)), ?_⟩
  obtain ⟨τ, t0, c⟩ := MatrixLinearNs642.MatrixLinearNs2296.exp_eq_lem_34 (J_squared (Fin g) ℝ) (by rw [J_squared, neg_neg]; exact PosDef.one)
  have x0 : t • cont_measurable_norm_eq_lem e e * t • cont_measurable_norm_eq_lem e e = 0 := by
    have := matrix_linear_eq_lem_4116 e 1
    rw [mul_one, one_mulVec, matrix_linear_eq_zero_of_matrix_lem_38, mul_zero, zero_smul] at this
    rw [smul_mul_smul_comm, this, smul_zero]
  have s : PolynomialRingsNs660 (t • cont_measurable_norm_eq_lem e e) := (submoduleDef_240 g ℚ).smul_mem _ (matrix_linear_eq_lem_13444 e e)
  obtain ⟨m, q, -⟩ := ((sqrtNormIntegralDef g).2.2.2 (1 + t • cont_measurable_norm_eq_lem e e) (SymplecticGroup.mem_iff'.2 (by
    unfold PolynomialRingsNs660 at s
    rw [transpose_add, transpose_one]
    generalize t • cont_measurable_norm_eq_lem e e = x at *
    linear_combination (norm := noncomm_ring) s + s * x - J (Fin g) ℚ * x0))).2 τ t0
  refine ⟨_, m, ?_⟩
  rw [q, c, inv_eq_right_inv (B := toR (1 - t • cont_measurable_norm_eq_lem e e)) (by
    rw [← matrix_eq_lem_766, show (1 + t • cont_measurable_norm_eq_lem e e) * (1 - t • cont_measurable_norm_eq_lem e e) = 1 by
      generalize t • cont_measurable_norm_eq_lem e e = x at *
      linear_combination (norm := noncomm_ring) -x0]
    exact map_one (Rat.castHom ℝ).mapMatrix), ← matrix_abs_lt_lem_42, ← matrix_eq_lem_766, ← matrix_eq_lem_766]
  congr 1
  simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, matrix_linear_eq_lem_4116, matrix_linear_eq_lem_11714]
  module
theorem integrable_eq_lem_88 {q : ℚ} {m : ℤ} (h : q * q = m) : ∃ k : ℤ, q = k := by
  have := Rat.mul_self_den q
  rw [h, Rat.den_intCast] at this
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_of_mul_eq_one_left this.symm)).symm⟩
theorem deriv_val_exists_of_mvpoly_poly_lem {κ : Type} [Fintype κ] (x : κ → ℚ) : ∃ m y : κ → ℤ, ∀ a, x a = (∑ b, x b * m b) * y a := by
  classical
  obtain ⟨⟨d, d0⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose B hB using h
  obtain ⟨m, hm⟩ := Finset.gcd_eq_sum_mul Finset.univ B
  choose y hy using fun a => Finset.gcd_dvd (f := B) (Finset.mem_univ a)
  have e : ∀ a, (d : ℚ) * x a = B a := fun a => (zsmul_eq_mul _ _).symm.trans (hB a).symm
  refine ⟨m, y, fun a => mul_left_cancel₀ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0) : (d : ℚ) ≠ 0) ?_⟩
  rw [e, ← mul_assoc, Finset.mul_sum, hy a, hm]
  simp only [← mul_assoc, e]
  push_cast
  rfl

theorem tot_deg_ne_zero_lem_2 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (φ : AbelianHeightsNs14 g ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ) (h1 : ∀ A, PolynomialRingsNs660 A → PolynomialRingsNs660 (φ A))
    (h2 : ∀ A B, PolynomialRingsNs660 A → PolynomialRingsNs660 B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) (h3 : ∀ B, PolynomialRingsNs660 B → ∃ A, PolynomialRingsNs660 A ∧ φ A = B)
    (h4 : ∀ A, PolynomialRingsNs660 A → φ A = 0 → A = 0) (h5 : ∀ Y, MatrixLinearNs1438 Y → MatrixLinearNs1438 (φ Y)) (core_arithmetic_eq_lem_23628 : ∀ A, PolynomialRingsNs660 A → ∃ B, φ (combinatoricsGraphDef_32 A) = combinatoricsGraphDef_32 B) :
    ∃ β : IsMultiplicativeSpectrumPoint g, ∀ A, PolynomialRingsNs660 A → φ A * combinatoricsGraphDef_32 β.1 = combinatoricsGraphDef_32 β.1 * A := by
  rcases isEmpty_or_nonempty (artinGaloisDef_1040 g) with z | ⟨⟨i⟩⟩
  · exact ⟨1, fun _ _ => Matrix.ext fun i => z.elim i⟩
  obtain ⟨e, complexAnalyticDef_42⟩ : ∃ e : artinGaloisDef_1040 g → ℚ, e ⬝ᵥ e = 1 := ⟨Pi.single i 1, by simp⟩
  have e0 : e ≠ 0 := fun z => by simp [z] at complexAnalyticDef_42
  obtain ⟨f, coreArithmeticDef_570⟩ := matrix_linear_exists_lem_702 e0
  have core_arithmetic_le_lem_5742 : φ (cont_measurable_norm_eq_lem e e) * φ (cont_measurable_norm_eq_lem e e) = 0 := by
    have k := fun t => ((h5 _ (matrix_linear_prop_lem_28 sqrtNormIntegralDef e t)).core_arithmetic_eq_zero_lem_8 l1).1
    simp only [complexAnalyticDef_42, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k
    linear_combination (norm := module) (96 : ℚ)⁻¹ • (k 2 - (4 : ℚ) • k 1 + (6 : ℚ) • k 0 - (4 : ℚ) • k (-1) + k (-2))
  obtain ⟨u, polynomial_rings_lt_lem_158⟩ : ∃ u, φ (cont_measurable_norm_eq_lem e e) *ᵥ u ≠ 0 := by_contra fun z => e0 (matrix_linear_eq_zero_lem_1366 e0 (h4 _ (matrix_linear_eq_lem_13444 e e) (norm_exists_lem_136 fun u => by
    rw [zero_mulVec]; exact by_contra fun y => z ⟨u, y⟩)))
  obtain ⟨c, c0, hw⟩ : ∃ c : ℚ, c ≠ 0 ∧ φ (cont_measurable_norm_eq_lem e e) = c • cont_measurable_norm_eq_lem (φ (cont_measurable_norm_eq_lem e e) *ᵥ u) (φ (cont_measurable_norm_eq_lem e e) *ᵥ u) := by
    obtain ⟨A, a, q⟩ := h3 _ (matrix_linear_eq_lem_13444 u u)
    have s := matrix_linear_eq_lem_13444 e e
    have x0 := matrix_linear_eq_lem_4116 e 1
    rw [mul_one, one_mulVec, matrix_linear_eq_zero_of_matrix_lem_38, mul_zero, zero_smul] at x0
    have k := h2 _ _ s (matrix_linear_eq_lem_2094 s a)
    rw [show cont_measurable_norm_eq_lem e e * (cont_measurable_norm_eq_lem e e * A - A * cont_measurable_norm_eq_lem e e) - (cont_measurable_norm_eq_lem e e * A - A * cont_measurable_norm_eq_lem e e) * cont_measurable_norm_eq_lem e e = -(cont_measurable_norm_eq_lem e e * A * cont_measurable_norm_eq_lem e e + cont_measurable_norm_eq_lem e e * A * cont_measurable_norm_eq_lem e e) by
      linear_combination (norm := noncomm_ring) x0 * A + A * x0, matrix_linear_eq_lem_4116, h2 _ _ s a, q, matrix_linear_eq_lem_11418 (h1 _ s), det_ne_zero_of_matrix_lem_30 u, mul_add,
      add_mul, add_sub_add_comm, matrix_linear_eq_lem_11418 (h1 _ s), mulVec_mulVec, core_arithmetic_le_lem_5742, zero_mulVec, ← zero_smul ℚ u, matrix_linear_eq_lem_13956, zero_smul, zero_add,
      map_neg, map_add, map_smul] at k
    have k' : cont_measurable_norm_eq_lem (φ (cont_measurable_norm_eq_lem e e) *ᵥ u) (φ (cont_measurable_norm_eq_lem e e) *ᵥ u) = (-2 * artinGaloisDef_26 e (A *ᵥ e)) • φ (cont_measurable_norm_eq_lem e e) := by
      linear_combination (norm := module) -((2 : ℚ)⁻¹ • k)
    have convexMeasureDef_642 : -2 * artinGaloisDef_26 e (A *ᵥ e) ≠ 0 := fun z => polynomial_rings_lt_lem_158 (matrix_linear_eq_zero_lem_1366 polynomial_rings_lt_lem_158 (by rw [k', z, zero_smul]))
    exact ⟨_, inv_ne_zero convexMeasureDef_642, by rw [k', inv_smul_smul₀ convexMeasureDef_642]⟩
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_eq_lem_6714 φ h1 h2 coreArithmeticDef_570 c0 polynomial_rings_lt_lem_158 hw
  have cp : 0 < c := by
    have := ((h5 _ (matrix_linear_prop_lem_28 sqrtNormIntegralDef e 0)).core_arithmetic_eq_zero_lem_8 l1).2 (β *ᵥ e)
    have q := polynomial_rings_eq_lem_3516 e (J (Fin g) ℚ *ᵥ e)
    rw [zero_smul, zero_pow two_ne_zero, zero_mul, zero_smul, add_zero, add_zero, mulVec_mulVec, mvpoly_poly_eq_lem_1986 _ matrix_linear_eq_lem_13044, ← mulVec_mulVec] at this
    rw [matrix_linear_eq_lem_11714, complexAnalyticDef_42] at q
    by_contra z
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 z) this]
  have core_arithmetic_le_lem_4728 : ∀ a : artinGaloisDef_1040 g × artinGaloisDef_1040 g, ∃ m : ℤ, c * β a.1 a.2 * β a.1 a.2 = m := fun ⟨k, j⟩ => by
    have ideal_zmod_eventually_lem : combinatoricsGraphDef_32 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [combinatoricsGraphDef_32, J, one_apply]
    have s : cont_measurable_norm_eq_lem (Pi.single j 1) (Pi.single j 1) = (2 : ℚ) • combinatoricsGraphDef_32 (single j j 1 * J (Fin g) ℤ) := by
      rw [MatrixLinearNs2372.PolynomialRingsNs244.matrix_eq_lem_772, ideal_zmod_eventually_lem, cont_measurable_norm_eq_lem, ← two_smul ℚ, smul_mul_assoc]
      congr 2
      ext p q
      by_cases a : j = p <;> by_cases b : j = q <;> simp [combinatoricsGraphDef_32, vecMulVec_apply, single_apply, Pi.single_apply, a, b, eq_comm]
    obtain ⟨B, hB⟩ := core_arithmetic_eq_lem_23628 (single j j 1 * J (Fin g) ℤ) (coprime_exists_of_ideal_lem (by
      rw [← inv_smul_smul₀ (two_ne_zero (α := ℚ)) (combinatoricsGraphDef_32 _), ← s]; exact (submoduleDef_240 g ℚ).smul_mem _ (matrix_linear_eq_lem_13444 _ _)))
    have := congrArg (fun M => (M * J (Fin g) ℚ) k k) (polynomial_rings_eq_lem_4406 (Pi.single j 1))
    simp only [s, map_smul, hB] at this
    rw [cont_measurable_norm_eq_lem, smul_mul_assoc, smul_mul_assoc, mul_assoc, J_squared, ← ideal_zmod_eventually_lem, ← MatrixLinearNs2372.PolynomialRingsNs244.matrix_eq_lem_772] at this
    refine ⟨-(B * J (Fin g) ℤ) k k, ?_⟩
    simp only [combinatoricsGraphDef_32, mulVec_single_one, mul_neg, mul_one, Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, vecMulVec_apply,
      map_apply, col_apply, smul_eq_mul] at this
    rw [Int.cast_neg]
    linear_combination this / 2
  choose m1 core_arithmetic_le_lem_4728 using core_arithmetic_le_lem_4728
  choose log_sum_prod_exists_lem core_arithmetic_le_lem_2850 using fun a a' : artinGaloisDef_1040 g × artinGaloisDef_1040 g => integrable_eq_lem_88 (q := c * β a.1 a.2 * β a'.1 a'.2) (m := m1 a * m1 a') (by
    rw [Int.cast_mul, ← core_arithmetic_le_lem_4728, ← core_arithmetic_le_lem_4728]; ring)
  obtain ⟨m, y, hy⟩ := deriv_val_exists_of_mvpoly_poly_lem fun a : artinGaloisDef_1040 g × artinGaloisDef_1040 g => β a.1 a.2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c * ((∑ a : artinGaloisDef_1040 g × artinGaloisDef_1040 g, β a.1 a.2 * m a) * ∑ a : artinGaloisDef_1040 g × artinGaloisDef_1040 g, β a.1 a.2 * m a) = k :=
    ⟨∑ a, ∑ a', log_sum_prod_exists_lem a a' * (m a * m a'), by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by rw [← core_arithmetic_le_lem_2850]; ring⟩
  generalize (∑ a : artinGaloisDef_1040 g × artinGaloisDef_1040 g, β a.1 a.2 * m a) = r at hy hk
  obtain rfl : β = r • combinatoricsGraphDef_32 (of fun p q => y (p, q)) := Matrix.ext fun p q => hy (p, q)
  generalize (of fun p q => y (p, q) : AbelianHeightsNs14 g ℤ) = B at *
  have s : k • (Bᵀ * J (Fin g) ℤ * B) = J (Fin g) ℤ := core_arithmetic_exists_lem_626 (by
    have ideal_zmod_eventually_lem : combinatoricsGraphDef_32 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [combinatoricsGraphDef_32, J, one_apply]
    refine (map_zsmul (Int.castRingHom ℚ).mapMatrix _ _).trans ?_
    change k • combinatoricsGraphDef_32 _ = _
    rw [MatrixLinearNs2372.PolynomialRingsNs244.matrix_eq_lem_772, MatrixLinearNs2372.PolynomialRingsNs244.matrix_eq_lem_772, ideal_zmod_eventually_lem, ← Int.cast_smul_eq_zsmul ℚ, ← hk]
    refine mvpoly_poly_coeff_eq_lem_76 fun u v => ?_
    rw [← matrix_sum_eq_lem_172, ← polynomial_rings_eq_lem_3516, smul_mulVec, smul_mulVec, smul_mulVec, map_smul, map_smul, LinearMap.smul_apply, dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, show combinatoricsGraphDef_32 Bᵀ = (combinatoricsGraphDef_32 B)ᵀ from rfl, vecMul_transpose, matrix_sum_eq_lem_172]
    simp only [smul_eq_mul]
    ring)
  have linear_recurrence_eq_lem_486 : k = 1 := Int.eq_one_of_dvd_one (by exact_mod_cast hk ▸ mul_nonneg cp.le (mul_self_nonneg r))
    ⟨-((Bᵀ * J (Fin g) ℤ * B) * J (Fin g) ℤ) i i, by
      have := congrArg (fun M => (M * J (Fin g) ℤ) i i) s
      simp only [smul_mul_assoc, J_squared, Matrix.smul_apply, Matrix.neg_apply, one_apply_eq, smul_eq_mul] at this
      rw [mul_neg, this, neg_neg]⟩
  rw [linear_recurrence_eq_lem_486, one_smul] at s
  refine ⟨⟨B, SymplecticGroup.mem_iff'.2 s⟩, fun A a => smul_right_injective _ (r := r) (fun z => by simp [z, linear_recurrence_eq_lem_486] at hk) ?_⟩
  simpa only [mul_smul_comm, smul_mul_assoc] using mvpoly_poly_eq_lem_1986 A a

theorem matrix_linear_exists_lem_1176 (γ : matrixLinearDef_768 n) (a : IsPolynomialRingsEqPred490 n ℚ) : matrix_linear_prop_of_prime_lem_26 (submoduleDef_162 γ *ᵥ a) = arithmeticAction γ (matrix_linear_prop_of_prime_lem_26 a) := funext fun i => by
  simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_162, arithmeticAction, mulVec, dotProduct]
theorem MatrixLinearNs1644.polynomial_rings_eq_lem_90 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) {D : PolynomialRingsNs280} {b : Fin D.n → AbelianHeightsNs14 g ℤ} {π} (h : MatrixLinearNs1644 D b π) {γ} (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) :
    ∃ β : IsMultiplicativeSpectrumPoint g, ∀ x, core_arithmetic_le_lem_14 ℚ b (submoduleDef_162 γ *ᵥ x) * combinatoricsGraphDef_32 β.1 = combinatoricsGraphDef_32 β.1 * core_arithmetic_le_lem_14 ℚ b x := by
  obtain ⟨l, hl⟩ := (core_arithmetic_le_lem_14 ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.lin_indep_inj_eq_lem_2)
  obtain ⟨φ, e⟩ : ∃ φ : AbelianHeightsNs14 g ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ, ∀ x, φ (core_arithmetic_le_lem_14 ℚ b x) = core_arithmetic_le_lem_14 ℚ b (artinGaloisDef_1108 ℚ γ *ᵥ x) :=
    ⟨core_arithmetic_le_lem_14 ℚ b ∘ₗ (artinGaloisDef_1108 ℚ γ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => core_arithmetic_le_lem_14 ℚ b (artinGaloisDef_1108 ℚ γ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  refine (tot_deg_ne_zero_lem_2 l1 sqrtNormIntegralDef φ (fun A s => ?_) (fun A B s s' => ?_) (fun A s => ?_) (fun A s z => ?_) (fun A ⟨s, τ, t, c⟩ => ?_)
    fun A s => ?_).imp fun β q x => (congrArg (· * _) (e x).symm).trans (q _ (h.complexAnalyticDef_30 x))
  rotate_right
  · obtain ⟨x, rfl⟩ := h.artin_galois_eq_of_matrix_lem A s
    exact ⟨core_arithmetic_le_lem_14 ℤ b (γ.1 *ᵥ x), by
      rw [matrix_linear_eq_lem_8846, matrix_linear_eq_lem_8846, e]; exact congrArg _ (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm)⟩
  all_goals obtain ⟨x, rfl⟩ := h.matrix_linear_exists_lem_398 s
  · exact e x ▸ h.complexAnalyticDef_30 _
  · obtain ⟨y, rfl⟩ := h.matrix_linear_exists_lem_398 s'
    rw [← h.matrix_linear_le_of_matrix_lem_2, e, e, e, ← h.matrix_linear_le_of_matrix_lem_2, mulVec_mulVec, matrix_linear_eq_lem_11240 a, mulVec_mulVec]
  · exact ⟨_, h.complexAnalyticDef_30 (artinGaloisDef_1108 ℚ γ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (matrix_linear_eq_lem_8980 γ).2, ← mulVec_mulVec, h.lin_indep_inj_eq_lem_2 ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero,
      map_zero]
  · obtain ⟨τ', t', c'⟩ := h.bij.2.2 (a.2.le ⟨_, h.bij.1 t, rfl⟩)
    rw [h.artinGaloisDef_132 τ t, inj_eq_lem_406, ← map_smul] at c
    refine ⟨e x ▸ h.complexAnalyticDef_30 _, τ', t', ?_⟩
    rw [h.artinGaloisDef_132 τ' t', c', e, inj_eq_lem_406, show matrix_linear_prop_of_prime_lem_26 (artinGaloisDef_1108 ℚ γ *ᵥ x) = _ from matrix_linear_exists_lem_1176 γ x, ← h.lin_indep_inj_eq_lem_2 c, arithmeticAction, arithmeticAction, mulVec_smul, map_smul]

theorem matrix_linear_eq_lem_1756 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) : IsMatrixLinearExistsPred252 := fun _ _ _ _ s _ a => by
  obtain ⟨b, rfl, h⟩ := matrix_linear_exists_lem_520 s
  exact h.polynomial_rings_eq_lem_90 l1 sqrtNormIntegralDef a

end PureShimura.MatrixLinearNs806.MatrixLinearNs812
