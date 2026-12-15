import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.TensorLiouville.OptimalSubvarietiesConvexMeasureZmod

set_option autoImplicit false
noncomputable section
namespace MixedShimura.CoreArithmeticNs3696
open PureShimura CoreArithmeticNs3622 Matrix MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (AlgebraicNumbers ArtinGaloisNs4 IsMvpolyPolySubmoduleEqZeroPred)

section
variable {κ κ' ι : Type} {x y z : κ → ℂ} {x' y' : κ' → ℂ} {α : ι → κ →₀ ℕ} {N : ℕ}
theorem mvpoly_poly_iff_lem_160 (h : ConvexMeasureNs1122 x y) (c₀ c : κ) : y c / y c₀ = x c / x c₀ := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem matrix_linear_eq_lem_3008 (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 y x :=
  let ⟨s, s0, e⟩ := h
  ⟨s⁻¹, inv_ne_zero s0, by rw [e, inv_smul_smul₀ s0]⟩
theorem matrix_linear_eq_lem_12252 (h : ConvexMeasureNs1122 x y) (h' : ConvexMeasureNs1122 y z) : ConvexMeasureNs1122 x z :=
  let ⟨s, s0, e⟩ := h
  let ⟨t, t0, e'⟩ := h'
  ⟨t * s, mul_ne_zero t0 s0, by rw [e', e, smul_smul]⟩
theorem artin_galois_eq_lem_4236 (f : κ' → κ) (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 (fun i => x (f i)) fun i => y (f i) := by
  obtain ⟨s, s0, rfl⟩ := h
  exact ⟨s, s0, rfl⟩
theorem core_arithmetic_eq_lem_20128 {c : κ} (h : x c ≠ 0) : ConvexMeasureNs1122 (fun k => x k / x c) x := ⟨x c, h, funext fun _ => (mul_div_cancel₀ _ h).symm⟩
def mkPlacedTensor (x : κ → ℂ) (x' : κ' → ℂ) (i : κ × κ') : ℂ := x i.1 * x' i.2
theorem core_arithmetic_ne_zero_lem_66 (n : x ≠ 0) (n' : x' ≠ 0) : mkPlacedTensor x x' ≠ 0 :=
  let ⟨c, h⟩ := Function.ne_iff.1 n
  let ⟨c', h'⟩ := Function.ne_iff.1 n'
  Function.ne_iff.2 ⟨(c, c'), mul_ne_zero h h'⟩
theorem artin_galois_eq_lem_1594 (i j : κ × κ') : mkPlacedTensor x x' i / mkPlacedTensor x x' j = x i.1 / x j.1 * (x' i.2 / x' j.2) := mul_div_mul_comm _ _ _ _
theorem artin_galois_eq_lem_9848 (h : ConvexMeasureNs1122 x y) (h' : ConvexMeasureNs1122 x' y') : ConvexMeasureNs1122 (mkPlacedTensor x x') (mkPlacedTensor y y') := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem matrix_linear_ne_zero_lem_464 (n : y ≠ 0) (n' : y' ≠ 0) (h : ConvexMeasureNs1122 (mkPlacedTensor x x') (mkPlacedTensor y y')) : ConvexMeasureNs1122 x y ∧ ConvexMeasureNs1122 x' y' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨c', hc'⟩ := Function.ne_iff.1 n'
  replace hc : y c ≠ 0 := hc
  replace hc' : y' c' ≠ 0 := hc'
  replace e : ∀ i j, y i * y' j = s * (x i * x' j) := fun i j => congrFun e (i, j)
  have n0 := right_ne_zero_of_mul ((e c c').symm.trans_ne (mul_ne_zero hc hc'))
  refine ⟨⟨s * x' c' / y' c', div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hc', funext fun i => ?_⟩,
    s * x c / y c, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hc, funext fun j => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc', e]; ring
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc, mul_comm, e]; ring
theorem deg_eq_lem_28 (α : ι → κ →₀ ℕ) (x : κ → ℂ) (i : ι) : OptimalSubvarieties.prod_eq_lem_2 α x i = eval x (monomial (α i) 1) := by
  rw [eval_monomial, one_mul]; rfl
theorem matrix_linear_prop_of_deg_lem (h : ∀ i, (α i).degree = N) (p : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 (OptimalSubvarieties.prod_eq_lem_2 α x) (OptimalSubvarieties.prod_eq_lem_2 α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => by
    rw [Pi.smul_apply, deg_eq_lem_28, deg_eq_lem_28, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (isHomogeneous_monomial _ (h i))]; rfl⟩
theorem artin_galois_mem_of_deg_lem (h : ∀ i, (α i).degree = N) {K : Subfield ℂ} (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) :
    OptimalSubvarieties.prod_eq_lem_2 α x i / OptimalSubvarieties.prod_eq_lem_2 α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [mvpoly_poly_iff_lem_160 (matrix_linear_prop_of_deg_lem h (core_arithmetic_eq_lem_20128 hc))]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
end

theorem tensor_liouville_prop_of_cont_abs_lem (linear_recurrence_eq_lem_320 : MatrixLinearNs2372.F.PolynomialRingsNs1298) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ AlgebraicNumbers}) : IsMvpolyPolySubmoduleEqZeroPred θ AlgebraicNumbers W :=
  (linear_recurrence_eq_lem_320 _ _ W θ).2 AlgebraicNumbers W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ AlgebraicNumbers} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))

theorem deriv_val_exists_of_mvpoly_poly_lem {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    ∃ c, IsAlgebraic ℚ c ∧ ∀ σ : ℂ ≃+* ℂ, σ c = c → σ a = a ∧ σ b = b := by
  have := IntermediateField.finiteDimensional_adjoin_pair ha.isIntegral hb.isIntegral
  obtain ⟨c, hc⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ {a, b})
  refine ⟨c, (IsAlgebraic.of_finite ℚ c).algebraMap, fun σ s => ?_⟩
  have f : ∀ t ∈ IntermediateField.adjoin ℚ {c}, σ t = t := fun t h => by
    induction h using IntermediateField.adjoin_induction with
    | mem t h => exact h ▸ s
    | algebraMap q => simp
    | add _ _ _ _ u v => simp [u, v]
    | inv _ _ u => simp [u]
    | mul _ _ _ _ u v => simp [u, v]
  exact ⟨f ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial),
    f ⟨b, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial)⟩

variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {B : CoreArithmeticNs3622 g} {σ : ℂ ≃+* ℂ}
theorem deg_abs_exists_lem (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) : ∃ N, ∀ i, (D.α i).degree = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
theorem artin_galois_prop_lem_1574 (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) {κ : Type} {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {p p' : B.P r}
    (h : ArtinGaloisNs4 (OptimalSubvarieties.absDef_574 g r) (OptimalSubvarieties.co M) σ p.1 p'.1) (h' : ArtinGaloisNs4 B.D.X θ σ p.2 p'.2) : ArtinGaloisNs4 (B.X r) (artin_galois_exists_lem_240 D.θ θ) σ p p' := by
  obtain ⟨N, hN⟩ := deg_abs_exists_lem D
  refine ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, ?_⟩
  rw [show (fun i => σ (artin_galois_exists_lem_240 D.θ θ p i)) = mkPlacedTensor (OptimalSubvarieties.prod_eq_lem_2 D.α fun i => σ (OptimalSubvarieties.co M p.1 i)) fun i => σ (θ p.2 i) from
    funext fun i => by simp only [artin_galois_exists_lem_240, mkPlacedTensor, OptimalSubvarieties.TensorLiouvilleNs16.θ, OptimalSubvarieties.prod_eq_lem_2, map_mul, map_finsuppProd, map_pow]]
  exact artin_galois_eq_lem_9848 (matrix_linear_prop_of_deg_lem hN h.2.2) h'.2.2
theorem matrix_linear_mem_lem_328 {p : B.P r} (h : p ∈ B.X r) : B.IsMatrixLinearLePred p ∈ B.E.X := (B.card_prod_le_lem_40.2.1 _ _).2 ⟨B.sum_prod_eq_lem_184.2.2.2.2.1.1 h.1.2, h.2⟩

theorem matrix_linear_eq_lem_9136 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) : IsComplexAnalyticLtPred4 := fun D C M p m0 abelian_heights_eq_lem_2914 h i j => by
  refine OptimalSubvarieties.artin_galois_mem_lem_1392 ((a.G.f.val_fld_6430 AlgebraicNumbers inferInstance).2.1 _ (((x.abs_subset_lem D).1.image fun z => C.θ M z i / C.θ M z j).mono ?_))
  rintro _ ⟨σ, s, rfl⟩
  have e := C.ex M σ m0 abelian_heights_eq_lem_2914 (s _ (OptimalSubvarieties.artin_galois_iff_lem_484.2 (C.base M m0 abelian_heights_eq_lem_2914).2))
  obtain ⟨p', u, m, c⟩ := e.1 p h.1
  exact ⟨p', (y.matrix_linear_eq_lem_12148 D C σ p p' u m h).1, (mvpoly_poly_iff_lem_160 (e.2 p p' u m c).2.2 j i).trans (map_div₀ σ _ _).symm⟩
end MixedShimura.CoreArithmeticNs3696
