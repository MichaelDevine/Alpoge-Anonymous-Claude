import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEqPart6
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix220

namespace CoreArithmeticNs2522

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

private theorem core_arithmetic_eq_of_cont_lem_18 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : V → ℂ} (hc : Continuous c)
    (h0 : ∀ a, c a ≠ 0) {β β' : V → ℂ} (hβ : Continuous β) (hβ' : Continuous β') {l l' : V}
    (h : ∀ a, c (a + l) = Complex.exp (β a) * c a) (h' : ∀ a, c (a + l') = Complex.exp (β' a) * c a) :
    β l' - β 0 = β' l - β' 0 := by
  obtain ⟨φ, -, hφ⟩ := (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun a => ⟨c a, h0 a⟩, hc.subtype_mk _⟩ : C(V, {z : ℂ // z ≠ 0})) 0 _
    (Subtype.ext (Complex.exp_log (h0 0)))).exists
  have e : ∀ a, Complex.exp (φ a) = c a := fun a => congrArg Subtype.val (congrFun hφ a)
  have key : ∀ {β : V → ℂ} {l : V}, Continuous β → (∀ a, c (a + l) = Complex.exp (β a) * c a) →
      ∀ a, φ (a + l) - φ a - β a = φ (0 + l) - φ 0 - β 0 := fun {β l} hβ h a => by
    have one : ∀ a, Complex.exp (φ (a + l) - φ a - β a) = 1 := fun a => by
      rw [Complex.exp_sub, Complex.exp_sub, e, e, h, mul_div_cancel_right₀ _ (h0 a), div_self (Complex.exp_ne_zero _)]
    exact Complex.isCoveringMap_exp.const_of_comp (g := fun a => φ (a + l) - φ a - β a) (by fun_prop)
      (fun a a' => Subtype.ext ((one a).trans (one a').symm)) a 0
  have e₁ := key hβ h l'
  have e₂ := key hβ' h' l
  rw [zero_add] at e₁ e₂
  rw [add_comm] at e₂
  linear_combination e₂ - e₁

private theorem cont_prop_lem_10 {X ι : Type} [TopologicalSpace X] {f f' : X → ι → ℂ} {c : X → ℂ}
    (hf : Continuous f) (hf' : Continuous f') (h0 : ∀ a, f' a ≠ 0) (h : ∀ a, f a = c a • f' a) : Continuous c := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 a)
  have h1 : Continuous fun x => f' x i := (continuous_apply i).comp hf'
  refine (((continuous_apply i).comp hf).continuousAt.div h1.continuousAt hi).congr ?_
  filter_upwards [h1.continuousAt.eventually_ne hi] with x hx
  simp only [Pi.div_apply, Function.comp_apply, h, Pi.smul_apply, smul_eq_mul]
  exact mul_div_cancel_right₀ _ hx

open CoreArithmeticNs1168.K in
private theorem core_arithmetic_eq_of_matrix_lem_360 {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (h' : MatrixLinearNs1282 Ω') (S : V (Fin g) →L[ℝ] V (Fin g))
    (hS : ∀ l, ∃ u, S (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem u) (k : ∀ a, ∃ c : ℂ, suppCoeffDef 2 Ω a = c • suppCoeffDef 2 Ω' (S a))
    (l l' : (Fin g → ℤ) × (Fin g → ℤ)) : sym (S (polynomial_rings_ne_zero_of_matrix_abs_lem l)) (S (polynomial_rings_ne_zero_of_matrix_abs_lem l')) = sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) (polynomial_rings_ne_zero_of_matrix_abs_lem l') := by
  choose c hc using k
  have cont : ∀ {W : Matrix (Fin g) (Fin g) ℂ}, MatrixLinearNs1282 W → Continuous (suppCoeffDef 2 W) := fun hW =>
    continuous_pi fun b => (ComplexAnalyticNs154.mvpoly_poly_eq_lem_4 hW hW.artin_galois_prop_lem_1672 (IsConvexMeasureExistsPred2 b)).cont_eq_lem_16.comp (continuous_const_smul _)
  have ne := h'.abelian_heights_ne_zero_lem_360 even_two two_ne_zero
  have h0 : ∀ a, c a ≠ 0 := fun a e => h.abelian_heights_ne_zero_lem_360 even_two two_ne_zero a (by rw [hc, e, zero_smul])
  let β : (Fin g → ℤ) × (Fin g → ℤ) → V (Fin g) → ℂ := fun l a =>
    Real.pi * Complex.I * ((2 : ℕ) ^ 2 * sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l) - (2 : ℕ) ^ 2 * sym (S a) (S (polynomial_rings_ne_zero_of_matrix_abs_lem l)))
  have hβ : ∀ l, Continuous (β l) := fun l => by
    simp only [β, sym]
    fun_prop
  have mult : ∀ l a, c (a + polynomial_rings_ne_zero_of_matrix_abs_lem l) = Complex.exp (β l a) * c a := fun l a => by
    obtain ⟨u, hu⟩ := hS l
    have e := hc (a + polynomial_rings_ne_zero_of_matrix_abs_lem l)
    rw [map_add, hu, h.complex_analytic_eq_lem_546 even_two, h'.complex_analytic_eq_lem_546 even_two, hc, smul_smul, smul_smul] at e
    have e' := smul_left_injective ℂ (ne _) e
    simp only [β, hu, mul_sub, Complex.exp_sub]
    rw [div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact e'.symm
  have key := core_arithmetic_eq_of_cont_lem_18 (cont_prop_lem_10 (cont h) ((cont h').comp S.continuous) (fun a => ne _) hc) h0
    (hβ l) (hβ l') (mult l) (mult l')
  have zero : ∀ a : V (Fin g), sym 0 a = 0 := fun a => by simp [sym]
  simp only [β, map_zero, zero, matrix_linear_eq_zero_lem_1178 (polynomial_rings_ne_zero_of_matrix_abs_lem l) (polynomial_rings_ne_zero_of_matrix_abs_lem l'), matrix_linear_eq_zero_lem_1178 (S (polynomial_rings_ne_zero_of_matrix_abs_lem l)) (S (polynomial_rings_ne_zero_of_matrix_abs_lem l'))] at key
  have p : (Real.pi : ℂ) * Complex.I * 8 ≠ 0 := by simp [Real.pi_ne_zero]
  refine Complex.ofReal_injective (mul_left_cancel₀ p ?_)
  push_cast at key
  linear_combination key

open CoreArithmeticNs1168.K in
private theorem core_arithmetic_eq_of_matrix_lem_120 (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℤ) :
    matrixMatrixDef_136 Ω *ᵥ (fun i => (v i : ℂ)) = convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem (v ∘ Sum.inl, v ∘ Sum.inr)) := by
  funext i
  simp [convex_measure_exists_lem_240, polynomial_rings_ne_zero_of_matrix_abs_lem, artinGaloisDef_132, mulVec, dotProduct, one_apply]

open CoreArithmeticNs1168.K in
private theorem core_arithmetic_eq_lem_12632 (v w : Fin g ⊕ Fin g → ℤ) :
    sym (polynomial_rings_ne_zero_of_matrix_abs_lem (v ∘ Sum.inl, v ∘ Sum.inr)) (polynomial_rings_ne_zero_of_matrix_abs_lem (w ∘ Sum.inl, w ∘ Sum.inr)) = (-(v ⬝ᵥ J (Fin g) ℤ *ᵥ w) : ℤ) := by
  rw [matrix_linear_eq_lem_9828, J, fromBlocks_mulVec]
  simp [dotProduct, neg_mulVec, sub_eq_neg_add]

open CoreArithmeticNs1168.K in
theorem matrix_exists_lem_278 {M : ℕ} {L : Type} [Field L] [NumberField L] (z : WittSubspaceNs800 g M L) (M₀ : M ≠ 0)
    (hM : polynomialRingsDef_776 g ∣ M) {Ω' : Matrix (Fin g) (Fin g) ℂ} (h : CoreArithmeticNs1168.K.MatrixLinearNs1282 Ω') {c : ℂ}
    (k : matrixMatrixDef_44 M z.Ω = c • matrixMatrixDef_44 M Ω') : ∃ (T : Matrix (Fin g) (Fin g) ℂ) (U : Matrix _ _ ℤ),
      T * matrixMatrixDef_136 z.Ω = matrixMatrixDef_136 Ω' * U.map ((↑) : ℤ → ℂ) ∧ Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  obtain ⟨T, hT, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_eq_lem_7380 z M₀ hM h k
  obtain ⟨P, hP⟩ := z.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨P', hP'⟩ := h.polynomial_rings_prop_lem_1754
  let S : V (Fin g) →L[ℝ] V (Fin g) := P'.symm.toContinuousLinearMap ∘L
    (T.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘L P.toContinuousLinearMap
  have hS : ∀ a, convex_measure_exists_lem_240 Ω' (S a) = T (convex_measure_exists_lem_240 z.Ω a) := fun a => by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have image : ∀ v : Fin g ⊕ Fin g → ℤ, ∃ u : Fin g ⊕ Fin g → ℤ,
      S (polynomial_rings_ne_zero_of_matrix_abs_lem (v ∘ Sum.inl, v ∘ Sum.inr)) = polynomial_rings_ne_zero_of_matrix_abs_lem (u ∘ Sum.inl, u ∘ Sum.inr) := fun v => by
    obtain ⟨u, hu⟩ := (hT (matrixMatrixDef_136 z.Ω *ᵥ fun i => (v i : ℂ))).2 ⟨v, rfl⟩
    refine ⟨u, P'.injective ?_⟩
    rw [hP', hS, ← core_arithmetic_eq_of_matrix_lem_120, ← core_arithmetic_eq_of_matrix_lem_120]
    exact hu.symm
  have form := core_arithmetic_eq_of_matrix_lem_360 z.absDef_314 h S (fun l => (image (Sum.elim l.1 l.2)).elim fun u hu => ⟨_, hu⟩) fun a => by
    obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_15176 (convex_measure_exists_lem_240 z.Ω a)
    rw [z.absDef_314.complex_analytic_eq_lem_190, h.complex_analytic_eq_lem_190, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (matrix_linear_ne_zero_lem_362 _)]⟩
  choose u hu using fun k => image (Pi.single k 1)
  refine ⟨LinearMap.toMatrix' T.toLinearMap, of fun i k => u k i, ?_, ?_⟩
  · ext i k
    have e := hS (polynomial_rings_ne_zero_of_matrix_abs_lem (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr))
    rw [hu, ← core_arithmetic_eq_of_matrix_lem_120, ← core_arithmetic_eq_of_matrix_lem_120, ← LinearEquiv.coe_coe, ← LinearMap.toMatrix'_mulVec,
      mulVec_mulVec] at e
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using (congrFun e i).symm
  · ext k k'
    have e := form (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr) (Pi.single k' 1 ∘ Sum.inl, Pi.single k' 1 ∘ Sum.inr)
    rw [hu, hu, core_arithmetic_eq_lem_12632, core_arithmetic_eq_lem_12632, Int.cast_inj, neg_inj, mulVec_single_one,
      single_one_dotProduct] at e
    rw [Matrix.mul_assoc]
    exact e

end CoreArithmeticNs2522
