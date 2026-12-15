import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.CoreArithmetic.CoreArithmeticNs1968Lift
import Proofs.CoreArithmetic.MatrixLinearNs368MatrixLinear4
import Proofs.PolynomialRings.CoreArithmeticNs1968IdealPrimeEq

set_option autoImplicit false
namespace ProjectiveVarieties.PolynomialRingsNs790
open Filter Topology Metric MvPolynomial SmoothHypersurfaces

theorem supp_coeff_eq_lem_16 {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ} (D : Derivation k A A) (F : MvPolynomial (Fin n) A) (α) :
    (coeff_abs_eq_lem_2 D F).coeff α = D (F.coeff α) := by
  rw [coeff_abs_eq_lem_2, coeff_sum, Finset.sum_eq_single α (fun β _ h => by rw [coeff_monomial, if_neg h])
    (fun h => by rw [coeff_monomial, if_pos rfl, notMem_support_iff.1 h, map_zero]), coeff_monomial, if_pos rfl]

theorem coeff_sum_eq_lem_34 {k A J : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {N p : ℕ} (δ : Fin p → Derivation k A A)
    (G : J → CombinatoricsGraphNs8 N A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ) (j α) : (derivDef_6 δ G φ v j).coeff α = ∑ a, v a * φ (δ a ((G j).coeff α)) := by
  rw [derivDef_6, Finset.sum_apply, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, coeff_smul, complexAnalyticDef_134, coeff_map, supp_coeff_eq_lem_16, smul_eq_mul]
  rfl

theorem bound (fl : SmoothHypersurfaces.IsDerivNormExistsPred) (co : IsMonoNeZeroPred) (matrix_linear_eq_lem_2540 : ProjectiveVarieties.IsEuclidEqPred) {N n d : ℕ} {J : Type} [Fintype J] {c : ℝ} {θ : ConvexMeasureNs86 N J} {k A' A ι : Type}
    [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] [Algebra A' A] [IsScalarTower k A' A] [Finite ι]
    (y : ι → A') (e u : A') [IsLocalization.Away e A] (D' : Derivation k A' A') (D : Derivation k A A) (G : J → CombinatoricsGraphNs8 N A)
    (m : ContSuppStruct n d 0 0 c θ) (hy : Algebra.adjoin k (Set.range y) = ⊤) (he : D' e = e * u)
    (hD : ∀ x, D (algebraMap A' A x) = algebraMap A' A (D' x)) (hF : IsMatrixLinearExistsPred82 n d 0 0 G) :
    ∃ (r : ℕ) (B : ℝ), ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (algebraMap A' A (y i))‖ ≤ R) →
      ‖θ (complexAnalyticDef_134 (φ : A →+* ℂ) G) (derivDef_6 (fun _ : Fin 1 => D) G φ fun _ => 1)‖ ≤ B * R ^ r := by
  obtain ⟨r, B, constantZero, h⟩ := fl k A' ι y D' hy
  refine ⟨r, √(2 / c) * B, fun φ R ArtinGaloisNs1956 hR => ?_⟩
  obtain ⟨Φ, h0, h1⟩ := h (φ.comp (IsScalarTower.toAlgHom k A' A)) R ArtinGaloisNs1956 hR
  obtain ⟨Ψ, rfl, h2⟩ := CoreArithmeticNs1968.lift e hD φ Φ isOpen_ball (fun s hs => ⟨(h1 s hs).1, (h1 s hs).2 e u he
    ((IsLocalization.Away.algebraMap_isUnit e).map φ).ne_zero⟩) fun a => by rw [h0]; rfl
  have p : 0 < B * R ^ r := by positivity
  obtain ⟨-, lin_indep_exists_lem, abs_ne_zero_lem_124⟩ := (co 1 k A J J (ball 0 (B * R ^ r)⁻¹) (fun z => Ψ (z 0)) isOpen_ball fun x z hz =>
    AnalyticAt.comp (g := fun t => Ψ t x) (f := fun z : Fin 1 → ℂ => z 0) (DifferentiableOn.analyticOnNhd (fun t ht => (h2 t ht x).differentiableAt.differentiableWithinAt)
      isOpen_ball _ (mem_ball_zero_iff.2 ((norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.1 hz)))) ((ContinuousLinearMap.proj (R := ℂ) 0).analyticAt z)).1
    N n d 0 0 G hF
  have := matrix_linear_eq_lem_2540 N n d 0 0 _ c _ θ _ m (inv_pos.2 p) lin_indep_exists_lem
  rw [mvpolyPolyDef_720, abs_ne_zero_lem_124 1 (fun _ => D) (fun _ => 1) 0 _ fun x => by
    have := ((h2 0 (mem_ball_self (inv_pos.2 p)) x).comp_hasFDerivAt (0 : Fin 1 → ℂ) (hasFDerivAt_apply (𝕜 := ℂ) 0 0)).fderiv
    rw [Function.comp_def] at this
    simp [this], inv_pow, div_inv_eq_mul] at this
  have c0 := m.pos
  rw [mul_assoc]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' c0]
  exact this

theorem tendsto_norm_eq_lem_4 {p q : ℕ} (a : Fin p → ℕ) (B : Fin p → ℝ) (y : Fin (q + 1) → ℂ) (sumDef_200 : y 0 = 1) (b : Fin p) (v : ℝ) (v0 : 0 ≤ v)
    (core_arithmetic_eq_lem_15176 : ∀ R : ℝ, 1 ≤ R → (∀ i, ‖y i‖ ≤ R) → v ≤ B b * R ^ a b) : v ^ 2 ≤ (∑ b, |B b|) ^ 2 * ∑ i, ‖y i ^ (∑ b, a b)‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖y i‖
  have ArtinGaloisNs1956 : 1 ≤ ‖y i‖ := by simpa [sumDef_200] using hi 0
  have constantZero : 0 ≤ ∑ b, |B b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have : v ≤ (∑ b, |B b|) * ‖y i‖ ^ ∑ b, a b := (core_arithmetic_eq_lem_15176 _ ArtinGaloisNs1956 hi).trans
    (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun b => |B b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b))) (pow_le_pow_right₀ ArtinGaloisNs1956 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)))
      (by positivity) constantZero)
  refine (pow_le_pow_left₀ v0 this 2).trans ?_
  rw [mul_pow, ← norm_pow]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ‖y i ^ (∑ b, a b)‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ i)) (by positivity)

theorem cont_measurable_norm_eq_lem {k A' A : Type} [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] {p q : ℕ} (a : Fin p → ℕ)
    (B : Fin p → ℝ) (i : A' →ₐ[k] A) (φ : A →ₐ[k] ℂ) (y : Fin (q + 1) → A') (sumDef_200 : y 0 = 1) (b : Fin p) (v : ℝ)
    (core_arithmetic_eq_lem_15176 : ∀ R : ℝ, 1 ≤ R → (∀ t, ‖φ (i (y t))‖ ≤ R) → v ≤ B b * R ^ a b) (v0 : 0 ≤ v) :
    v ^ 2 ≤ (∑ b, |B b|) ^ 2 * ∑ t, ‖φ (i (y t ^ ∑ b, a b))‖ ^ 2 := by
  simp only [map_pow]
  exact tendsto_norm_eq_lem_4 a B (fun t => φ (i (y t))) (by rw [sumDef_200, map_one, map_one]) b v v0 core_arithmetic_eq_lem_15176

theorem mvpoly_poly_eq_lem_4 {k A' A J : Type} [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] {N p : ℕ} (θ : ConvexMeasureNs86 N J)
    (i : A' →ₐ[k] A) (G : J → CombinatoricsGraphNs8 N A') (F : J → CombinatoricsGraphNs8 N A) (h : ∀ j α, i ((G j).coeff α) = (F j).coeff α) (D : Derivation k A' A')
    (δ : Fin p → Derivation k A A) (v : Fin p → A) (hD : ∀ x, i (D x) = ∑ a, v a * δ a (i x)) (φ : A →ₐ[k] ℂ) :
    ‖θ (complexAnalyticDef_134 (φ.comp i : A' →+* ℂ) G) (derivDef_6 (fun _ : Fin 1 => D) G (φ.comp i) fun _ => 1)‖ =
      ‖θ (complexAnalyticDef_134 (φ : A →+* ℂ) F) (derivDef_6 δ F φ fun a => φ (v a))‖ := by
  have h1 : complexAnalyticDef_134 (φ.comp i : A' →+* ℂ) G = complexAnalyticDef_134 (φ : A →+* ℂ) F :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [complexAnalyticDef_134, complexAnalyticDef_134, coeff_map, coeff_map, ← h]
      rfl
  have h2 : (derivDef_6 (fun _ : Fin 1 => D) G (φ.comp i) fun _ => 1) = derivDef_6 δ F φ fun a => φ (v a) :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [coeff_sum_eq_lem_34, coeff_sum_eq_lem_34, Fin.sum_univ_one, one_mul, AlgHom.comp_apply, hD, h, map_sum]
      exact Finset.sum_congr rfl fun a _ => map_mul φ _ _
  rw [h1, h2]
end ProjectiveVarieties.PolynomialRingsNs790

namespace ProjectiveVarieties
open SmoothHypersurfaces.CoreArithmeticNs1968 MvPolynomial

theorem polynomial_rings_eq_lem_6490 : CoreArithmeticNs14 → IsMonoNeZeroPred → IsMatrixSumExistsPred20 := by
  intro o co N n d p J _ c θ k E _ _ _ _ G₀ hθ hF
  obtain ⟨T, fin, hT⟩ := o.val_fld_5356 N n d 0 0 E _ _ hF
  refine ⟨(⋃ j, Set.range fun α => (G₀ j).coeff α) ∪ T, (Set.finite_iUnion fun j => mvpoly_poly_supp_ne_zero_lem _).union fin, ?_⟩
  rintro A' A e D δ M F ⟨fg, eA, e0, hA, hD⟩ le hi h_mem_hyp_2840 hM
  have mem : ∀ t, e * t ∈ A' → t ∈ MatrixLinearNs368.matrixLinearDef_4 A' eA := fun t h => ⟨1, by rwa [pow_one]⟩
  choose G hG using fun j => ideal_prime_eq_zero_lem (MatrixLinearNs368.matrixLinearDef_4 A' eA) (G₀ j) fun α => mem _ (hA _ (Or.inl (Set.mem_iUnion.2 ⟨j, α, rfl⟩)))
  have cG : ∀ j α, (G₀ j).coeff α = (((G j).coeff α : MatrixLinearNs368.matrixLinearDef_4 A' eA) : E) := fun j α => by rw [← hG, coeff_map]; rfl
  have cF : ∀ j α, (G₀ j).coeff α = (((F j).coeff α : A) : E) := fun j α => by rw [← h_mem_hyp_2840, complexAnalyticDef_134, coeff_map]; rfl
  have lin_indep_exists_lem := hT (MatrixLinearNs368.matrixLinearDef_4 A' eA) (MatrixLinearNs368.matrixLinearDef_4 A' eA).val.toRingHom G Subtype.val_injective (fun t ht => ⟨⟨t, mem _ (hA _ (Or.inr ht))⟩, rfl⟩)
    (_root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [complexAnalyticDef_134, coeff_map, cG]; rfl)
  obtain ⟨q, y, sumDef_200, hy⟩ := complex_analytic_eq_lem_98 A' fg
  let _ := (Subalgebra.inclusion (MatrixLinearNs368.le A' eA)).toRingHom.toAlgebra
  have : IsScalarTower k A' (MatrixLinearNs368.matrixLinearDef_4 A' eA) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := MatrixLinearNs368.core_arithmetic_eq_lem_236 A' eA e0
  choose m B hB using fun j => PolynomialRingsNs790.bound o.flow co o.norm_le_of_diff_on_diff_lem_2 (A := MatrixLinearNs368.matrixLinearDef_4 A' eA) y ⟨e, eA⟩ ⟨_, (hD j).2⟩ (tensor_liouville_le_lem_2 A' (D j) (hD j).1)
    (tensor_liouville_le_lem_2 _ (D j) (MatrixLinearNs368.schemes_curves_eq_lem_248 A' eA e0 _ (hD j).1 (hD j).2)) G hθ hy (Subtype.ext (mul_div_cancel₀ (D j e) e0).symm) (fun _ => rfl) lin_indep_exists_lem
  refine ⟨q + 1, fun i => Subalgebra.inclusion le (y i ^ (∑ j, m j)), (∑ j, |B j|) ^ 2, fun i => (y i ^ (∑ j, m j)).2, fun φ b => ?_⟩
  have le' := MatrixLinearNs368.suppSumProdDef A' eA le e0 hi
  have h1 := PolynomialRingsNs790.mvpoly_poly_eq_lem_4 θ (Subalgebra.inclusion le') G F (fun β α => Subtype.ext ((cG β α).symm.trans (cF β α)))
    (tensor_liouville_le_lem_2 _ (D b) (MatrixLinearNs368.schemes_curves_eq_lem_248 A' eA e0 _ (hD b).1 (hD b).2)) δ (M b) (fun x => Subtype.ext (by
      refine (hM b (Subalgebra.inclusion le' x)).trans ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl)) φ
  exact PolynomialRingsNs790.cont_measurable_norm_eq_lem m B (Subalgebra.inclusion le) φ y sumDef_200 b _
    (fun R hR hy => h1.ge.trans (hB b (φ.comp (Subalgebra.inclusion le')) R hR hy)) (norm_nonneg _)

end ProjectiveVarieties
