import Proofs.PolynomialRings.PAbsEqZero
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinear1608

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.P
open Matrix Complex MvPolynomial MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.H
open PureShimura.MatrixLinearNs806 (deriv_dvd_lem SL IsMatrixLinearLtPred46 IsMatrixLinearExistsPred20 core_arithmetic_dvd_lem_168 matrix_eq_lem_450 artin_galois_eq_lem_6518 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (idealSubmoduleDef matrix_linear_mem_of_coeff_lem witt_subspace_eq_lem_746)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open MatrixLinearNs2372.F (AlgebraicNumbers linear_recurrence_le_lem)
open scoped IntermediateField

theorem artin_galois_iff_lem_484 {x : ℂ} : x ∈ AlgebraicNumbers ↔ PolynomialRingsNs410 x := mem_algebraicClosure_iff
theorem artin_galois_eq_lem_7014 : Countable AlgebraicNumbers := ((Algebraic.countable ℚ ℂ).mono fun _ => artin_galois_iff_lem_484.1).to_subtype
theorem matrix_linear_prop_lem_1530 {F E : Type} [Field F] [Field E] [Algebra F E] {x : E} (h : IsAlgebraic (algebraicClosure F E) x) :
    IsAlgebraic F x := h.restrictScalars F
theorem ideal_mem_lem_20 {x : ℂ} (h : IsAlgebraic AlgebraicNumbers x) : PolynomialRingsNs410 x := matrix_linear_prop_lem_1530 h
theorem polynomial_rings_exists_lem_56 {ζ a : ℂ} (h : a ∈ ℚ⟮ζ⟯) {σ : ℂ ≃+* ℂ} (e : σ ζ = ζ) : σ a = a :=
  (IntermediateField.adjoin_simple_le_iff (K := (σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q =>
    map_ratCast σ q)).2 e h
theorem deriv_val_exists_of_mvpoly_poly_lem {S : Set ℂ} (f : S.Finite) (h : ∀ a ∈ S, PolynomialRingsNs410 a) : ∃ ζ, IsIntegral ℤ ζ ∧ ∀ a ∈ S, a ∈ ℚ⟮ζ⟯ := by
  haveI := f.to_subtype
  haveI := IntermediateField.finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ S)
  obtain ⟨N, MatrixLinearNs996, hN⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algebraMap (A := ℂ))).exists_integral_multiple
  refine ⟨N • (t : ℂ), hN, fun a m => (?_ : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin _ _ m)⟩
  refine (IntermediateField.lift_top ℚ _).ge.trans ?_
  rw [← ht, IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
  have := div_mem (IntermediateField.mem_adjoin_simple_self ℚ (N • (t : ℂ))) (intCast_mem _ N)
  rwa [show N • (t : ℂ) / N = t from by rw [zsmul_eq_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 MatrixLinearNs996)]] at this
theorem artin_galois_eq_of_norm_lem_18 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) {z : ℂ} {B : ℝ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a, PolynomialRingsNs410 a → σ a = a) → ‖σ z‖ ≤ B) : PolynomialRingsNs410 z := by
  by_contra t
  obtain ⟨n, hn⟩ := exists_nat_gt (B + ‖z‖)
  obtain ⟨σ, a, b⟩ := (a2 AlgebraicNumbers artin_galois_eq_lem_7014).1 1 ![z] ![n - z] (algebraicIndependent_iff_transcendental.2 fun q => t (ideal_mem_lem_20 q))
    (algebraicIndependent_iff_transcendental.2 fun q => t (by simpa using (isAlgebraic_nat n).sub (ideal_mem_lem_20 q)))
  have := h σ fun x m => a x (artin_galois_iff_lem_484.2 m)
  have e := norm_sub_norm_le (n : ℂ) z
  rw [show σ z = n - z from b 0] at this
  rw [Complex.norm_natCast] at e
  linarith

theorem tensor_liouville_prop_lem_2 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) {P : Type} (T : Subalgebra ℂ (P → ℂ)) (nz : ∀ f ∈ T, ∀ g ∈ T, f * g = 0 → f = 0 ∨ g = 0)
    (ρ : (ℂ ≃+* ℂ) → P → P → Prop) (artin_galois_eq_of_matrix_lem : ∀ σ, (∀ a, PolynomialRingsNs410 a → σ a = a) → ∀ x', ∃ x, ρ σ x x') {R R' : P → ℂ} {𝓔 : Set (P → ℂ)}
    (hE : ∀ f ∈ 𝓔, f ∈ T ∧ ∀ σ x x', ρ σ x x' → f x' = σ (f x)) (m : R ∈ Algebra.adjoin ℂ 𝓔) (m' : R' ∈ Algebra.adjoin ℂ 𝓔)
    (e : R * R' ∈ Submonoid.closure 𝓔) (ne : R * R' ≠ 0) : ∃ z : ℂ, z ≠ 0 ∧ ∃ S : Set ℂ, S.Finite ∧ (∀ a ∈ S, PolynomialRingsNs410 a) ∧
      ∀ σ, (∀ a ∈ S, σ a = a) → ∀ x x', ρ σ x x' → z * R x' = σ (z * R x) := by
  classical
  have cl : ∀ f ∈ Submonoid.closure 𝓔, f ∈ T ∧ ∀ σ x x', ρ σ x x' → f x' = σ (f x) := fun f h =>
    Submonoid.closure_induction hE ⟨one_mem _, fun σ _ _ _ => (map_one σ).symm⟩ (fun f g _ _ a b => ⟨mul_mem a.1 b.1,
      fun σ x x' r => by rw [Pi.mul_apply, Pi.mul_apply, a.2 σ x x' r, b.2 σ x x' r, map_mul]⟩) h
  obtain ⟨t, t1, t2⟩ := Submodule.mem_span_finite_of_mem_span ((Algebra.adjoin_eq_span ℂ 𝓔).le m)
  obtain ⟨t', h_eq_hyp_3670, h_eq_hyp_7284⟩ := Submodule.mem_span_finite_of_mem_span ((Algebra.adjoin_eq_span ℂ 𝓔).le m')
  obtain ⟨κ, i, hi, sp, li⟩ := exists_linearIndependent' ℂ (Subtype.val : ↥(t ∪ t') → P → ℂ)
  haveI := Fintype.ofInjective i hi
  have ce : ∀ j, (Subtype.val ∘ i) j ∈ Submonoid.closure 𝓔 := fun j => (Finset.mem_union.1 (i j).2).elim (@t1 _) (@h_eq_hyp_3670 _)
  generalize Subtype.val ∘ i = b at sp li ce
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (Submodule.span_mono
    (fun f h => Set.mem_range.2 ⟨⟨f, Finset.mem_union_left _ h⟩, rfl⟩) t2))
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (Submodule.span_mono
    (fun f h => Set.mem_range.2 ⟨⟨f, Finset.mem_union_right _ h⟩, rfl⟩) h_eq_hyp_7284))
  let L := Fintype.linearCombination ℂ b
  have MatrixLinearNs618 : ∀ a x, L a x = ∑ j, a j * b j x := fun a x => Finset.sum_apply _ _ _
  have h_step_hyp_30596 : ∀ σ x x', ρ σ x x' → ∀ a, L (σ ∘ a) x' = σ (L a x) := fun σ x x' h a => by
    simp only [MatrixLinearNs618, map_sum, map_mul, (cl _ (ce _)).2 σ x x' h, Function.comp]
  have LT : ∀ a, L a ∈ T := fun a => sum_mem fun j _ => T.smul_mem (cl _ (ce j)).1 _
  have h_eq_hyp_7516 : ∀ a ∈ Metric.sphere (0 : κ → ℂ) 1, L a ≠ 0 := fun a h z => by
    rw [show a = 0 from funext (Fintype.linearIndependent_iff.1 li a z)] at h
    simp at h
  change L r * L s ∈ _ at e
  change L r * L s ≠ 0 at ne
  generalize hE : L r * L s = E at e ne
  obtain ⟨n, hn⟩ := ((isCompact_sphere (0 : κ → ℂ) 1).prod (isCompact_sphere (0 : κ → ℂ) 1)).elim_directed_cover
    (fun n : ℕ => ⋃ x, {p | ‖E x‖ < n * ‖L p.1 x * L p.2 x‖}) (fun n => isOpen_iUnion fun x => isOpen_lt continuous_const (by
      simp only [MatrixLinearNs618]; fun_prop)) (fun p h => by
      obtain ⟨x, hx⟩ := Function.ne_iff.1 fun z => (nz _ (LT p.1) _ (LT p.2) z).elim (h_eq_hyp_7516 _ h.1) (h_eq_hyp_7516 _ h.2)
      obtain ⟨n, hn⟩ := exists_nat_gt (‖E x‖ / ‖L p.1 x * L p.2 x‖)
      exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨x, (div_lt_iff₀ (norm_pos_iff.2 hx)).1 hn⟩⟩)
    (directed_of_isDirected_le fun n n' h => Set.iUnion_mono fun x p q => 
      lt_of_lt_of_le q (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (norm_nonneg _)))
  have IsMvpolyPolyCardExistsPred10 : ∀ a a', L a * L a' = E → ‖a‖ * ‖a'‖ ≤ n := fun a a' h => by
    have a0 : ‖a‖ ≠ 0 := fun z => ne (by rw [← h, norm_eq_zero.1 z, map_zero, zero_mul])
    have a1 : ‖a'‖ ≠ 0 := fun z => ne (by rw [← h, norm_eq_zero.1 z, map_zero, mul_zero])
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (@hn ((‖a‖ : ℂ)⁻¹ • a, (‖a'‖ : ℂ)⁻¹ • a') ⟨by simp [norm_smul, a0], by simp [norm_smul, a1]⟩)
    replace hx : ‖E x‖ < n * ‖L ((‖a‖ : ℂ)⁻¹ • a) x * L ((‖a'‖ : ℂ)⁻¹ • a') x‖ := hx
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_mul_smul_comm, show L a x * L a' x = E x from congrFun h x,
      norm_smul, ← mul_inv, norm_inv, norm_mul, norm_real, norm_real, norm_norm, norm_norm, ← mul_assoc] at hx
    have := lt_of_mul_lt_mul_right ((one_mul _).trans_lt hx) (norm_nonneg _)
    exact ((lt_mul_inv_iff₀ (by positivity)).1 this).le.trans' (one_mul _).ge
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (show s ≠ 0 from fun z => ne (by rw [← hE, z, map_zero, mul_zero]))
  refine ⟨s j, hj, _, Set.finite_range (s j • r), Set.forall_mem_range.2 fun l => artin_galois_eq_of_norm_lem_18 a2 (B := n) fun σ h => ?_,
    fun σ h x x' q => ?_⟩
  · refine le_trans ?_ (IsMvpolyPolyCardExistsPred10 (σ ∘ r) (σ ∘ s) (funext fun x' => ?_))
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, mul_comm]
      exact mul_le_mul (norm_le_pi_norm (σ ∘ r) l) (norm_le_pi_norm (σ ∘ s) j) (norm_nonneg _) (norm_nonneg _)
    · obtain ⟨x, q⟩ := artin_galois_eq_of_matrix_lem σ h x'
      rw [Pi.mul_apply, h_step_hyp_30596 σ x x' q, h_step_hyp_30596 σ x x' q, ← map_mul, (cl _ e).2 σ x x' q, ← hE]; rfl
  · have := h_step_hyp_30596 σ x x' q (s j • r)
    rwa [show σ ∘ (s j • r) = s j • r from funext fun l => h _ ⟨l, rfl⟩, map_smul] at this

theorem matrix_linear_exists_lem_692 {ι : Type} {σ : ℂ ≃+* ℂ} {a b : ι → ℂ} (h : ∀ I J, σ (a I) * b J = σ (a J) * b I) {I : ι} (z : a I ≠ 0) {r : ℂ}
    (e : b I = r * σ (a I)) (J : ι) : b J = r * σ (a J) :=
  mul_left_cancel₀ ((map_ne_zero σ).2 z) (by rw [h, e]; ring)

variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (c : ComplexAnalyticNs30 D) {k M : ℕ}
def polynomial_rings_eq_lem_48 (M : ℕ) (i : Fin (C.r M)) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := C.θ M x i
def Sc (M : ℕ) (σ : ℂ ≃+* ℂ) (x x' : IsPolynomialRingsEqPred490 D.n ℝ) (s r : ℂ) : Prop := s ≠ 0 ∧ r ≠ 0 ∧ (∀ i, polynomial_rings_eq_lem_48 C M i x' = s * σ (polynomial_rings_eq_lem_48 C M i x)) ∧
  ∀ I, deriv_dvd_lem c (polynomial_rings_eq_lem_48 C M ∘ I) x' = r * σ (deriv_dvd_lem c (polynomial_rings_eq_lem_48 C M ∘ I) x)
theorem complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) : ∀ f ∈ CoreArithmeticNs3660 D, ∀ f' ∈ CoreArithmeticNs3660 D, (∀ x ∈ D.X, f x * f' x = 0) → (∀ x ∈ D.X, f x = 0) ∨ ∀ x ∈ D.X, f' x = 0 := by
  have ir := (core_arithmetic_le_lem_6338 D ⊤ _ CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.matrix_linear_prop_lem_2132).2.2.2.2.2.2.2.1
  rw [show D.submoduleAbsDef ⊤ D.y₀ = D.X from Set.ext fun y => and_iff_left (CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.matrix_linear_mem_lem_2534.ge trivial)] at ir
  exact fun f a f' b => ir f f' a.1 b.1
theorem abs_le_of_sum_lem (p : 0 < M) (d : 3 ∣ M) {σ : ℂ ≃+* ℂ} (e : σ (C.ζ M) = C.ζ M) : ∀ x' ∈ D.X, ∃ x, C.IsMatrixLinearExistsPred124 σ 1 M x x' := fun x' h => by
  obtain ⟨x, u', a, b⟩ := (C.ex M σ.symm p d (σ.symm_apply_eq.2 e.symm)).1 x' h
  obtain ⟨u, a', b'⟩ := C.inv _ _ _ _ a
  have := matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := u M)) b
  rw [mul_one] at this
  exact ⟨x, u, a', core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 this) (b' M p)⟩
theorem matrix_linear_eq_of_mvpoly_poly_lem_4 (wz : IsMatrixLinearExistsPred20) (sum_eq_lem_1946 : IsMatrixLinearLtPred46) (p : 0 < M) (d : 3 ∣ M) (w : AbelianHeightsNs16.ConvexMeasureNs1494 D M (C.θ M) k) {σ : ℂ ≃+* ℂ} (e : σ (C.ζ M) = C.ζ M)
    {x x' : IsPolynomialRingsEqPred490 D.n ℝ} (h : C.IsMatrixLinearExistsPred124 σ 1 M x x') : ∃ s r, Sc C c M σ x x' s r := by
  obtain ⟨u, m, g⟩ := h
  obtain ⟨hx, hx', s, s0, hs⟩ := (C.ex M σ p d e).2 x x' u m g
  have J := sum_eq_lem_1946 D C c σ x x' u M k _ (polynomial_rings_eq_lem_48 C M) (polynomial_rings_eq_lem_48 C M) p d m (fun i => ⟨mvpoly_poly_eq_lem_2286 w i, mvpoly_poly_eq_lem_2286 w i⟩) fun y y' ⟨v, a, b⟩ =>
    ((C.ex M σ p d e).2 y y' v a (core_arithmetic_dvd_lem_168 b g)).2.2
  obtain ⟨I, hI⟩ := (wz D M _ _ _ p d (C.base M p d).1 c x hx).2
  obtain ⟨I', hI'⟩ := (wz D M _ _ _ p d (C.base M p d).1 c x' hx').2
  have := matrix_linear_exists_lem_692 J hI (div_mul_cancel₀ _ ((map_ne_zero σ).2 hI)).symm
  exact ⟨s, _, s0, left_ne_zero_of_mul ((this I').symm.trans_ne hI'), congrFun hs, this⟩

theorem coreArithmeticDef_12 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (wz : IsMatrixLinearExistsPred20) (sum_eq_lem_1946 : IsMatrixLinearLtPred46) (p : 0 < M) (d : 3 ∣ M) (w : AbelianHeightsNs16.ConvexMeasureNs1494 D M (C.θ M) k) :
    ∃ ζ z : ℂ, IsIntegral ℤ ζ ∧ C.ζ M ∈ ℚ⟮ζ⟯ ∧ z ≠ 0 ∧ ∀ σ x x', σ ζ = ζ → C.IsMatrixLinearExistsPred124 σ 1 M x x' →
      ∃ s r, Sc C c M σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1) := by
  obtain ⟨B, al⟩ := C.base M p d
  have S := @matrix_linear_eq_of_mvpoly_poly_lem_4 D C c k M wz sum_eq_lem_1946 p d w
  have IsProdLePred14 := fun I => polynomial_rings_ne_zero_lem_96 c wo (F := polynomial_rings_eq_lem_48 C M ∘ I) fun _ => mvpoly_poly_eq_lem_2286 w _
  choose R r1 r2 using fun I => (w.2 _ _).1 (polynomial_rings_eq_lem_1772 (IsProdLePred14 I) k)
  replace r2 : ∀ I, ∀ x ∈ D.X, eval (C.θ M x) (R I) = deriv_dvd_lem c (polynomial_rings_eq_lem_48 C M ∘ I) x ^ k := fun I x h => (r2 I x h).symm
  replace IsProdLePred14 : ∀ I, deriv_dvd_lem c (polynomial_rings_eq_lem_48 C M ∘ I) ∈ CoreArithmeticNs3660 D := fun I => (IsProdLePred14 I).1
  replace wz : ∀ x ∈ D.X, ∃ I, deriv_dvd_lem c (polynomial_rings_eq_lem_48 C M ∘ I) x ≠ 0 := fun x h => (wz D M _ _ _ p d B c x h).2
  have scheme_eq_lem_284 : ∀ i, polynomial_rings_eq_lem_48 C M i ∈ CoreArithmeticNs3660 D := B.artin_galois_prop_lem_1672
  generalize (c.N + 1) * k + 1 = j at r1 ⊢
  obtain ⟨i₀, h0⟩ : ∃ i, polynomial_rings_eq_lem_48 C M i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ mvpoly_poly_coeff_le_lem_62)
  obtain ⟨T, hT, h1⟩ := B.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ mvpoly_poly_coeff_le_lem_62
  obtain ⟨I₀, h2⟩ := wz _ mvpoly_poly_coeff_le_lem_62
  obtain ⟨m, hm⟩ : X i₀ * ∏ i ∈ T, X i ∈ (Ideal.span ({P : MvPolynomial _ ℂ | ∃ e, P.IsHomogeneous e ∧
      ∀ x ∈ D.X, eval (C.θ M x) P = 0} ∪ Set.range R)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), zeroLocus_span]
    intro v core_arithmetic_eq_lem_15176
    by_contra q
    simp only [map_mul, map_prod, aeval_X] at q
    obtain ⟨x, hx, s, s0, rfl⟩ := B.model.image v (fun z => q (by rw [z]; simp)) ⟨T, hT, right_ne_zero_of_mul q⟩
      fun e P a b => core_arithmetic_eq_lem_15176 P (.inl ⟨e, a, b⟩)
    obtain ⟨I, hI⟩ := wz x hx
    have : eval (s • C.θ M x) (R I) = 0 := core_arithmetic_eq_lem_15176 _ (.inr ⟨I, rfl⟩)
    rw [MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (r1 I), r2 I x hx] at this
    exact mul_ne_zero (pow_ne_zero _ s0) (pow_ne_zero _ hI) this
  let P := {x // x ∈ D.X ∧ polynomial_rings_eq_lem_48 C M i₀ x ≠ 0 ∧ deriv_dvd_lem c (polynomial_rings_eq_lem_48 C M ∘ I₀) x ≠ 0}
  let u : Fin (C.r M) → P → ℂ := fun i x => polynomial_rings_eq_lem_48 C M i x / polynomial_rings_eq_lem_48 C M i₀ x
  let ρ : _ → P → ℂ := fun I x => deriv_dvd_lem c (polynomial_rings_eq_lem_48 C M ∘ I) x / deriv_dvd_lem c (polynomial_rings_eq_lem_48 C M ∘ I₀) x
  let 𝓣 : Subalgebra ℂ (P → ℂ) :=
    { carrier := {φ | ∃ g ∈ CoreArithmeticNs3660 D, ∃ h ∈ CoreArithmeticNs3660 D, ∀ x : P, g x ≠ 0 ∧ φ x = h x / g x}
      mul_mem' := fun ⟨_, a, _, b, e⟩ ⟨_, a', _, b', e'⟩ => ⟨_, mul_mem a a', _, mul_mem b b', fun x =>
        ⟨mul_ne_zero (e x).1 (e' x).1, by rw [Pi.mul_apply, (e x).2, (e' x).2, div_mul_div_comm]; rfl⟩⟩
      add_mem' := fun ⟨_, a, _, b, e⟩ ⟨_, a', _, b', e'⟩ => ⟨_, mul_mem a a', _, add_mem (mul_mem b a') (mul_mem a b'), fun x =>
        ⟨mul_ne_zero (e x).1 (e' x).1, by rw [Pi.add_apply, (e x).2, (e' x).2, div_add_div _ _ (e x).1 (e' x).1]; rfl⟩⟩
      algebraMap_mem' := fun r => ⟨1, one_mem _, _, (CoreArithmeticNs3660 D).algebraMap_mem r, fun x => ⟨one_ne_zero, (div_one _).symm⟩⟩ }
  have kill : ∀ f ∈ CoreArithmeticNs3660 D, (∀ x : P, f x = 0) → ∀ x ∈ D.X, f x = 0 := fun f a b =>
    (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 f a _ (mul_mem (scheme_eq_lem_284 i₀) (IsProdLePred14 I₀)) fun x hx => mul_eq_zero.2 (or_iff_not_imp_right.2 fun q =>
      b ⟨x, hx, mul_ne_zero_iff.1 q⟩)).resolve_right fun q => mul_ne_zero h0 h2 (q _ mvpoly_poly_coeff_le_lem_62)
  have val_exists_lem_42 : ∀ (x : P) e (Q : MvPolynomial _ ℂ), Q.IsHomogeneous e →
      eval (fun i => u i x) Q = eval (C.θ M x) Q / polynomial_rings_eq_lem_48 C M i₀ x ^ e := fun x e Q h => by
    rw [show (fun i => u i x) = (polynomial_rings_eq_lem_48 C M i₀ x)⁻¹ • C.θ M x from funext fun _ => div_eq_inv_mul _ _, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 h, inv_pow,
      div_eq_inv_mul]
  have galois_mem_lem := fun (x : P) I => (val_exists_lem_42 x j _ (r1 I)).trans (congrArg (· / _) (r2 I x x.2.1))
  have ev : ∀ Q, (fun x : P => eval (fun i => u i x) Q) ∈ Algebra.adjoin ℂ (Set.range u ∪ Set.range ρ) :=
    matrix_linear_mem_of_coeff_lem fun i => Algebra.subset_adjoin (.inl ⟨i, rfl⟩)
  have val_iff_lem_160 : (fun x : P => eval (fun i => u i x) ((X i₀ * ∏ i ∈ T, X i) ^ m) / eval (fun i => u i x) (R I₀)) ∈
      Algebra.adjoin ℂ (Set.range u ∪ Set.range ρ) := by
    generalize (X i₀ * ∏ i ∈ T, X i : MvPolynomial _ ℂ) ^ m = Q at hm
    induction hm using Submodule.span_induction with
    | mem Q h =>
      rcases h with ⟨e, a, b⟩ | ⟨I, rfl⟩
      · simp only [val_exists_lem_42 _ e Q a, fun x : P => b x x.2.1, zero_div]; exact zero_mem _
      · simp only [galois_mem_lem, fun x : P => div_div_div_cancel_right₀ (pow_ne_zero j x.2.2.1), ← div_pow]
        exact _root_.pow_mem (Algebra.subset_adjoin (.inr ⟨I, rfl⟩)) k
    | zero => simp only [map_zero, zero_div]; exact zero_mem _
    | add Q Q' _ _ a b => simp only [map_add, add_div]; exact add_mem a b
    | smul a Q _ b => simp only [smul_eq_mul, map_mul, mul_div_assoc]; exact mul_mem (ev a) b
  have pr : ((fun x : P => eval (fun i => u i x) (R I₀)) * fun x : P => eval (fun i => u i x) ((X i₀ * ∏ i ∈ T, X i) ^ m) /
      eval (fun i => u i x) (R I₀)) = (u i₀ * ∏ i ∈ T, u i) ^ m := funext fun x => by
    rw [Pi.mul_apply, mul_div_cancel₀ _ ((galois_mem_lem x I₀).trans_ne (div_ne_zero (pow_ne_zero _ x.2.2.2) (pow_ne_zero _ x.2.2.1)))]
    simp only [map_pow, map_mul, map_prod, eval_X, Pi.pow_apply, Pi.mul_apply, Finset.prod_apply]
  have matrixLinearDef_962 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ x' : P, ∃ x : P, σ (C.ζ M) = C.ζ M ∧ C.IsMatrixLinearExistsPred124 σ 1 M x x' := fun σ e x' => by
    obtain ⟨x, h⟩ := abs_le_of_sum_lem C p d e _ x'.2.1
    obtain ⟨s, r, -, -, a, b⟩ := S e h
    exact ⟨⟨x, (C.wf _ _ _ _ h.choose_spec.1).1, (map_ne_zero σ).1 (right_ne_zero_of_mul ((a _).symm.trans_ne x'.2.2.1)),
      (map_ne_zero σ).1 (right_ne_zero_of_mul ((b _).symm.trans_ne x'.2.2.2))⟩, e, h⟩
  obtain ⟨z, z0, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := tensor_liouville_prop_lem_2 a2 𝓣 (fun f ⟨g, _, h, b, e⟩ f' ⟨g', _, h', b', e'⟩ q => (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 h b h' b'
      (kill _ (mul_mem b b') fun x => by
        have := congrFun q x
        rw [Pi.mul_apply, (e x).2, (e' x).2, div_mul_div_comm] at this
        exact (div_eq_zero_iff.1 this).resolve_right (mul_ne_zero (e x).1 (e' x).1))).imp
      (fun q => funext fun x => by rw [(e x).2, q _ x.2.1, zero_div]; rfl) fun q => funext fun x => by
        rw [(e' x).2, q _ x.2.1, zero_div]; rfl) _ (fun σ h => matrixLinearDef_962 σ (h _ al)) (by
      rintro _ (⟨i, rfl⟩ | ⟨I, rfl⟩)
      · refine ⟨⟨_, scheme_eq_lem_284 i₀, _, scheme_eq_lem_284 i, fun x => ⟨x.2.2.1, rfl⟩⟩, fun σ x x' h => ?_⟩
        obtain ⟨s, r, s0, -, a, -⟩ := S h.1 h.2
        simp only [u, a, map_div₀, mul_div_mul_left _ _ s0]
      · refine ⟨⟨_, IsProdLePred14 I₀, _, IsProdLePred14 I, fun x => ⟨x.2.2.2, rfl⟩⟩, fun σ x x' h => ?_⟩
        obtain ⟨s, r, -, abelianHeightsDef_526, -, a⟩ := S h.1 h.2
        simp only [ρ, a, map_div₀, mul_div_mul_left _ _ abelianHeightsDef_526]) (ev (R I₀)) val_iff_lem_160
    (pr ▸ _root_.pow_mem (mul_mem (Submonoid.subset_closure (.inl ⟨_, rfl⟩)) (prod_mem fun i _ =>
      Submonoid.subset_closure (.inl ⟨_, rfl⟩))) m) (pr ▸ Function.ne_iff.2 ⟨⟨_, mvpoly_poly_coeff_le_lem_62, h0, h2⟩, pow_ne_zero m
        (mul_ne_zero (div_ne_zero h0 h0) ((Finset.prod_apply _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i hi =>
          div_ne_zero (Finset.prod_ne_zero_iff.1 h1 i hi) h0)))⟩)
  obtain ⟨ζ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := deriv_val_exists_of_mvpoly_poly_lem (matrix_linear_mem_lem_1776.insert (C.ζ M)) (Set.forall_mem_insert.2 ⟨al, matrix_linear_ne_zero_lem_38⟩)
  refine ⟨ζ, z, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850 _ (.inl rfl), z0, fun σ x x' e h => ?_⟩
  have e' := polynomial_rings_exists_lem_56 (core_arithmetic_le_lem_2850 _ (.inl rfl)) e
  have key : ∀ y y' s r, C.IsMatrixLinearExistsPred124 σ 1 M y y' → Sc C c M σ y y' s r → ∀ I, z * eval (C.θ M y') (R I) - σ z * eval (C.θ M y')
      (map (σ : ℂ →+* ℂ) (R I)) = (z * r ^ k - σ z * s ^ j) * σ (deriv_dvd_lem c (polynomial_rings_eq_lem_48 C M ∘ I) y) ^ k := fun y y' s r ⟨_, h, _⟩ a I => by
    rw [r2 I _ (C.wf _ _ _ _ h).2.1, a.2.2.2, show C.θ M y' = s • fun i => σ (C.θ M y i) from funext a.2.2.1,
      MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 ((r1 I).map _), ← witt_subspace_eq_lem_746, r2 I _ (C.wf _ _ _ _ h).1, map_pow]
    ring
  obtain ⟨s, r, a⟩ := S e' h
  obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ h.choose_spec.1
  obtain ⟨I, hI⟩ := wz x hx
  refine ⟨s, r, a, sub_eq_zero.1 ((mul_eq_zero.1 ((key x x' s r h a I).symm.trans (kill _ (sub_mem ((CoreArithmeticNs3660 D).smul_mem
    (matrix_linear_mem_of_coeff_lem scheme_eq_lem_284 (R I)) z) ((CoreArithmeticNs3660 D).smul_mem (matrix_linear_mem_of_coeff_lem scheme_eq_lem_284 (map (σ : ℂ →+* ℂ) (R I))) (σ z))) (fun y' => ?_) x' hx'))).resolve_right
      (pow_ne_zero _ ((map_ne_zero σ).2 hI)))⟩
  obtain ⟨y, h⟩ := matrixLinearDef_962 σ e' y'
  obtain ⟨s, r, a⟩ := S e' h.2
  have := matrix_linear_mem_lem_616 σ (fun a m => polynomial_rings_exists_lem_56 (core_arithmetic_le_lem_2850 a (.inr m)) e) y y' h
  have n1 := (map_ne_zero σ).2 y.2.2.1
  have polynomial_rings_not_lem_24 := (map_ne_zero σ).2 y.2.2.2
  have convexMeasureDef_106 := a.1
  simp only [galois_mem_lem, a.2.2.1, a.2.2.2, map_mul, map_div₀, map_pow, mul_pow] at this
  refine (key y y' s r h.2 a I).trans (mul_eq_zero_of_left (sub_eq_zero.2 ?_) _)
  field_simp at this
  linear_combination this

theorem zeta_lseries_eq_lem_74 {n k : ℕ} {s s' r r' A B t z z' : ℂ} (s0 : s ≠ 0) (s1 : s' ≠ 0) (a0 : A ≠ 0) (matrix_linear_eq_lem_4104 : B ≠ 0) (z0 : z' ≠ 0)
    (a : z * r ^ k = z' * s ^ (n * k + 1)) (b : z * r' ^ k = z' * s' ^ (n * k + 1)) (e : t = s' * A ^ k / B ^ k)
    (h : s ^ n * (r' / B ^ (n * k + 1)) = t ^ n * r / A ^ (n * k + 1)) : t = s := by
  have h1 : s ^ n * r' * A = s' ^ n * r * B := by
    rw [e, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k, pow_succ, pow_succ] at h
    field_simp at h
    linear_combination h
  have h2 := congrArg (z * · ^ k) h1
  simp only [mul_pow, ← pow_mul] at h2
  rw [e, div_eq_iff (pow_ne_zero _ matrix_linear_eq_lem_4104)]
  refine mul_left_cancel₀ (mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (n * k) s0) (pow_ne_zero (n * k) s1))) ?_
  linear_combination h2 - s ^ (n * k) * A ^ k * b + s' ^ (n * k) * B ^ k * a

omit C c in
theorem convexMeasureDef_860 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : IsDiffAbsExistsPred) (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (wz : IsMatrixLinearExistsPred20) (sum_eq_lem_1946 : IsMatrixLinearLtPred46)
    (sl : SL) : IsPolynomialRingsExistsPred296 := fun D C c k w => by
  obtain ⟨ζ, z, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, z0, H⟩ := coreArithmeticDef_12 C c a2 core_arithmetic_le_lem_6338 wo wz sum_eq_lem_1946 three_pos dvd_rfl w
  refine ⟨ζ, z, ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩, z0, fun σ u α β M e a b p U => ?_⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  replace H := fun x x' v (m : C.SchemesCurvesNs244 σ x x' v) => H σ x x' e ⟨v, m, (C.wf _ _ _ _ m).2.2.1⟩
  replace wz : ∀ x ∈ D.X, ∃ I, deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ I) x ≠ 0 := fun x h => (wz D 3 _ _ _ three_pos dvd_rfl B c x h).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := polynomial_rings_exists_lem_414 c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := polynomial_rings_exists_lem_414 c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * M := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * M := (d₁.mul_right _).mul_right _
  have f₀ : ∀ i, D.ArtinGaloisNs1316 (M₁ * M₂ * M) k (mvpolyPolyDef_720 C i) := fun i => polynomial_rings_eq_lem_7414 lv d₃ (mvpoly_poly_eq_lem_2286 w i)
  replace f₁ := fun i => polynomial_rings_eq_lem_7414 lv ((dvd_mul_right M₁ M₂).mul_right M) (f₁ i)
  replace f₂ := fun i => polynomial_rings_eq_lem_7414 lv ((dvd_mul_left M₂ M₁).mul_right M) (f₂ i)
  have J : ∀ x x', C.IsMatrixLinearExistsPred124 σ u M x x' → ∀ w (ι : Type) (F F' : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), 
      (∀ i, D.ArtinGaloisNs1316 (M₁ * M₂ * M) w (F i) ∧ D.ArtinGaloisNs1316 (M₁ * M₂ * M) w (F' i)) →
      (∀ x x', C.IsMatrixLinearExistsPred124 σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, F' i x' = s * σ (F i x)) → ∀ I J : Fin (c.N + 1) → ι,
        σ (deriv_dvd_lem c (F ∘ I) x) * deriv_dvd_lem c (F' ∘ J) x' = σ (deriv_dvd_lem c (F ∘ J) x) * deriv_dvd_lem c (F' ∘ I) x' := fun x x' ⟨v, m, g⟩ w ι F F' f q =>
    sum_eq_lem_1946 D C c σ x x' v _ w ι F F' p₃ d₃ m f fun y y' r =>
      let ⟨v', m', g'⟩ := ((MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 C) σ x x' v m).2.2.2 _ y y' p₃ d₃ r).1 M (dvd_mul_left _ _)
      let ⟨s, s0, h⟩ := q y y' ⟨v', m', core_arithmetic_dvd_lem_168 g' g⟩
      ⟨s, s0, funext h⟩
  have n := fun x (h : x ∈ D.X) => (map_ne_zero σ).2 (matrixLinearDef_888 cn a h)
  have T : ∀ x ∈ D.X, ∀ x' s r, Sc C c 3 σ (matrix_linear_eq_lem_120 D α x) (matrix_linear_eq_lem_120 D β x') s r → ∀ i, cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C i) x' =
      s * σ (D.detDef_26 (coeff_deg_sum_mem_lem α) x) ^ k / D.detDef_26 (coeff_deg_sum_mem_lem β) x' ^ k * σ (cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i) x) := fun x h x' s r q i => by
    have := n x h
    rw [cont_measurable_norm_eq_lem, cont_measurable_norm_eq_lem, show mvpolyPolyDef_720 C i (matrix_linear_eq_lem_120 D β x') = s * σ (mvpolyPolyDef_720 C i (matrix_linear_eq_lem_120 D α x)) from q.2.2.1 i, map_div₀, map_pow]
    field_simp
  have WittSubspaceWeightNs10 : ∀ x x', C.IsMatrixLinearExistsPred124 σ u M x x' → ∃ s r, (Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1)) ∧
      ∀ i, cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C i) x' = s * σ (cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i) x) := fun x x' m => by
    obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ m.choose_spec.1
    obtain ⟨s, r, q, q'⟩ := H _ _ _ m.choose_spec.1
    obtain ⟨s₁, r₁, q₁, q₁'⟩ := H _ _ _ (U x x' m).choose_spec
    obtain ⟨i, hi⟩ : ∃ i, mvpolyPolyDef_720 C i x ≠ 0 := Function.ne_iff.1 (B.model.ne x hx)
    obtain ⟨j, hj⟩ : ∃ i, mvpolyPolyDef_720 C i (matrix_linear_eq_lem_120 D α x) ≠ 0 := Function.ne_iff.1 (B.model.ne _ (convexMeasureDef_598 a hx))
    obtain ⟨I, hI⟩ := wz _ (convexMeasureDef_598 a hx)
    obtain ⟨I', hI'⟩ := wz x hx
    have E := J x x' m (k + k) _ (fun (p : _ × _) x => mvpolyPolyDef_720 C p.1 x * cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C p.2) x)
      (fun p x => mvpolyPolyDef_720 C p.1 x * cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C p.2) x) (fun p => ⟨witt_subspace_eq_lem_688 (f₀ _) (f₁ _), witt_subspace_eq_lem_688 (f₀ _) (f₂ _)⟩) (fun y y' m => by
        obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m.choose_spec.1
        obtain ⟨s, r, q, -⟩ := H _ _ _ m.choose_spec.1
        obtain ⟨s₁, r₁, q₁, -⟩ := H _ _ _ (U y y' m).choose_spec
        exact ⟨_, mul_ne_zero q.1 (div_ne_zero (mul_ne_zero q₁.1 (pow_ne_zero k (n y hy))) (pow_ne_zero k (matrixLinearDef_888 cn b hy'))),
          fun p => by rw [T y hy y' _ _ q₁, show mvpolyPolyDef_720 C p.1 y' = s * σ (mvpolyPolyDef_720 C p.1 y) from q.2.2.1 _, map_mul, mul_mul_mul_comm]⟩)
      (fun l => (I' l, j)) fun l => (i, I l)
    have abelianHeightsDef_260 : ∀ γ, (∀ i, D.ComplexAnalyticNs154 (cont_measurable_norm_eq_lem γ k (mvpolyPolyDef_720 C i))) → D.MatrixLinearNs62 D γ → ∀ y ∈ D.X,
        deriv_dvd_lem c ((fun (p : _ × _) x => mvpolyPolyDef_720 C p.1 x * cont_measurable_norm_eq_lem γ k (mvpolyPolyDef_720 C p.2) x) ∘ fun l => (I' l, j)) y =
          cont_measurable_norm_eq_lem γ k (mvpolyPolyDef_720 C j) y ^ (c.N + 1) * deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I') y ∧
        deriv_dvd_lem c ((fun (p : _ × _) x => mvpolyPolyDef_720 C p.1 x * cont_measurable_norm_eq_lem γ k (mvpolyPolyDef_720 C p.2) x) ∘ fun l => (i, I l)) y = polynomial_rings_eq_lem_48 C 3 i y ^ (c.N + 1) *
          (deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I) (matrix_linear_eq_lem_120 D γ y) / D.detDef_26 (coeff_deg_sum_mem_lem γ) y ^ ((c.N + 1) * k + 1)) := fun γ o g y h =>
      ⟨(det_eq_lem_24 c (fun _ _ _ => mul_comm _ _) h).trans (matrix_det_card_eq_lem_2 c hc ce cn (F := mvpolyPolyDef_720 C ∘ I') h (o j) fun _ => (f₀ _).1.1),
        (matrix_det_card_eq_lem_2 c hc ce cn (F := fun l => cont_measurable_norm_eq_lem γ k (mvpolyPolyDef_720 C (I l))) h (f₀ i).1.1 fun _ => o _).trans
          (congrArg _ (polynomial_rings_eq_lem_1120 c hc ce cn (F := mvpolyPolyDef_720 C ∘ I) g h fun _ => (f₀ _).1.1))⟩
    obtain ⟨e1, e2⟩ := abelianHeightsDef_260 α (fun i => (f₁ i).1.1) a x hx
    obtain ⟨matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := abelianHeightsDef_260 β (fun i => (f₂ i).1.1) b x' hx'
    rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, T x hx x' _ _ q₁, q.2.2.1, q.2.2.2, q₁.2.2.2] at E
    refine ⟨s, r, ⟨q, q'⟩, fun l => (T x hx x' _ _ q₁ l).trans (congrArg (· * _) (zeta_lseries_eq_lem_74 q.1 q₁.1 (n x hx) (matrixLinearDef_888 cn b hx')
      ((map_ne_zero σ).2 z0) q' q₁' rfl (mul_left_cancel₀ ((map_ne_zero σ).2 (mul_ne_zero (mul_ne_zero hI hI') (pow_ne_zero
        (c.N + 1) (mul_ne_zero hi (div_ne_zero hj (pow_ne_zero k (matrixLinearDef_888 cn a hx))))))) ?_)))⟩
    generalize s₁ * σ (D.detDef_26 (coeff_deg_sum_mem_lem α) x) ^ k / D.detDef_26 (coeff_deg_sum_mem_lem β) x' ^ k = t at E ⊢
    change σ (deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I) (matrix_linear_eq_lem_120 D α x) * deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I') x * (polynomial_rings_eq_lem_48 C 3 i x * cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C j) x) ^ (c.N + 1)) * _ =
      σ (deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I) (matrix_linear_eq_lem_120 D α x) * deriv_dvd_lem c (polynomial_rings_eq_lem_48 C 3 ∘ I') x * (polynomial_rings_eq_lem_48 C 3 i x * cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C j) x) ^ (c.N + 1)) * _
    simp only [map_mul, map_pow, map_div₀, mul_pow] at E ⊢
    linear_combination E
  intro x x' m
  obtain ⟨s, r, ⟨q, q'⟩, t⟩ := WittSubspaceWeightNs10 x x' m
  obtain ⟨I, hI⟩ := wz x (C.wf _ _ _ _ m.choose_spec.1).1
  have E := matrix_linear_exists_lem_692 (J x x' m k _ (Sum.elim (mvpolyPolyDef_720 C) fun i => cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i)) (Sum.elim (mvpolyPolyDef_720 C) fun i => cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C i))
    (Sum.rec (fun i => ⟨f₀ i, f₀ i⟩) fun i => ⟨f₁ i, f₂ i⟩) fun y y' m =>
      let ⟨s, _, q, t⟩ := WittSubspaceWeightNs10 y y' m; ⟨s, q.1.1, Sum.rec q.1.2.2.1 t⟩) (I := .inl ∘ I) hI (q.2.2.2 I)
  refine ⟨s, q.1, fun i => ⟨q.2.2.1 i, t i⟩, fun a => ?_⟩
  have e1 := E (Function.update (.inl ∘ a.1) a.2.1 (.inr a.2.2))
  simp only [Function.comp_update] at e1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w.1.ne'
  rw [matrix_det_ne_zero_of_lin_indep_lem_4, matrix_det_ne_zero_of_lin_indep_lem_4, show deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ a.1) x' = r * σ (deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ a.1) x) from q.2.2.2 _, show deriv_dvd_lem c (Function.update (mvpolyPolyDef_720 C ∘ a.1) a.2.1
    (cont_measurable_norm_eq_lem β (k + 1) (mvpolyPolyDef_720 C a.2.2))) x' = r * σ (deriv_dvd_lem c (Function.update (mvpolyPolyDef_720 C ∘ a.1) a.2.1 (cont_measurable_norm_eq_lem α (k + 1) (mvpolyPolyDef_720 C a.2.2))) x) from e1,
    map_mul, map_mul, map_pow, ← mul_assoc (s ^ _), mul_comm (s ^ _), ← q', Nat.add_sub_cancel]
  ring

omit C c in
theorem norm_integral_eq_of_measurable_lem (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (wz : IsMatrixLinearExistsPred20) (pc : MatrixLinearNs806.TensorLiouvilleNs122) (hk : MatrixLinearNs806.IsMatrixLinearExistsPred430) (g : IsPolynomialRingsExistsPred296) : MatrixLinearNs2598 :=
    fun D C k matrix_linear_le_lem_842 => by
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k₀, w⟩ : ∃ k, AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k := B.full
  obtain ⟨ζ, z, core_arithmetic_le_lem_4728, -, H⟩ := g D C c k₀ w
  have IsCoreArithmeticLePred110 : ∀ γ x, D.detDef_26 γ x ^ k = D.detDef_26 γ x ^ k₀ := by
    rcases eq_or_ne k k₀ with rfl | ne
    · exact fun _ _ => rfl
    obtain ⟨d, hd⟩ : ∃ d, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x ∈ D.X, D.detDef_26 (IsAbsPropPred2 D γ) x ^ (d + 1) = 1 := by
      have e : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x ∈ D.X, D.detDef_26 (IsAbsPropPred2 D γ) x ^ k = D.detDef_26 (IsAbsPropPred2 D γ) x ^ k₀ := fun γ a x b =>
        let ⟨i, hi⟩ := Function.ne_iff.1 (B.model.ne x b)
        mul_right_cancel₀ hi (((matrix_linear_le_lem_842 i).2 γ a x b).symm.trans ((mvpoly_poly_eq_lem_2286 w i).2 γ a x b))
      rcases ne.lt_or_gt with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h <;> refine ⟨d, fun γ a x b => ?_⟩ <;>
        have := e γ a x b <;> rw [add_assoc, pow_add] at this
      · exact (mul_eq_left₀ (pow_ne_zero _ (schemesCurvesDef_654 cn (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 a) b).1)).1 this.symm
      · exact (mul_eq_left₀ (pow_ne_zero _ (schemesCurvesDef_654 cn (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 a) b).1)).1 this
    obtain ⟨i₀, h0⟩ : ∃ i, mvpolyPolyDef_720 C i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ mvpoly_poly_coeff_le_lem_62)
    obtain ⟨I, hI⟩ : ∃ I, deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ I) D.y₀ ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl B c _ mvpoly_poly_coeff_le_lem_62).2
    have cs : ∀ i, ∃ a, ∀ x ∈ D.X, mvpolyPolyDef_720 C i₀ x ^ d * mvpolyPolyDef_720 C i x = a := fun i => by
      have f := witt_subspace_eq_lem_688 (polynomial_rings_eq_lem_1772 (mvpoly_poly_eq_lem_2286 w i₀) d) (mvpoly_poly_eq_lem_2286 w i)
      obtain ⟨P, a, b⟩ := (w.2 0 _).1 ⟨f.1, fun γ a x b => (f.2 γ a x b).trans (by
        rw [← add_one_mul, pow_mul, ← IsAbsPropPred2, hd γ a x b, one_pow, mul_zero, pow_zero])⟩
      refine ⟨eval 0 P, fun x h => (b x h).trans ?_⟩
      rw [← zero_smul ℂ (C.θ 3 x), MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 a, pow_zero, one_mul]
    choose a ha using cs
    haveI : IsEmpty (Fin c.N) := ⟨fun p => mul_ne_zero (pow_ne_zero _ (pow_ne_zero d h0)) hI ((matrix_det_card_eq_lem_2 c hc ce cn (F := mvpolyPolyDef_720 C ∘ I) mvpoly_poly_coeff_le_lem_62
      (polynomial_rings_eq_lem_1772 (mvpoly_poly_eq_lem_2286 w i₀) d).1.1 fun _ => (mvpoly_poly_eq_lem_2286 w _).1.1).symm.trans ((det_eq_lem_24 c (F' := fun l _ => a (I l)) (fun l => ha _)
        mvpoly_poly_coeff_le_lem_62).trans (det_eq_zero_of_column_eq_zero p.succ fun l => by simp)))⟩
    obtain ⟨G, -, e⟩ := matrix_linear_exists_lem c hc ce mvpoly_poly_coeff_le_lem_62
    have e1 : D.pm D.y₀ = 0 := e.symm.trans (Matrix.ext fun i j => by simp [mul_apply])
    have e2 : (D.mvpoly_poly_coeff_ne_zero_lem D.y₀)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * 1 = 0 := mvpoly_poly_coeff_eq_lem_76 fun u v => by
      rw [← ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_162, ← ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_216, e1]; simp
    rw [mul_one, ((isUnit_iff_isUnit_det _).2 (det_eq_lem_170 (D := D))).mul_left_eq_zero, transpose_eq_zero] at e2
    simp [PolynomialRingsNs280.detDef_26, e2]
  refine ⟨ζ, core_arithmetic_le_lem_4728.1.isAlgebraic.extendScalars Int.cast_injective, fun σ x x' x'' u v α β e a b m m' l i j => ?_⟩
  obtain ⟨β', -, l', -, U⟩ := hk D D (MatrixLinearNs806.matrixLinearDef_1564 C) (MatrixLinearNs806.matrixLinearDef_1564 C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨u', m₁, core_arithmetic_iff_lem_206⟩ := C.inv _ _ _ _ m
  have c1 : MatrixLinearNs806.CoreArithmeticNs3900 u := (C.wf _ _ _ _ m).2.2.2.1
  have c2 : MatrixLinearNs806.CoreArithmeticNs3900 v := (C.wf _ _ _ _ m').2.2.2.1
  have := MatrixLinearNs806.matrix_inj_eq_lem_12 (v := fun _ => 1) fun N p => MatrixLinearNs806.matrix_eq_lem_2002 (core_arithmetic_iff_lem_206 N p)
  rw [MatrixLinearNs806.matrix_eq_lem_62, MatrixLinearNs806.core_arithmetic_eq_lem_19852] at this
  obtain rfl : β = β' := MatrixLinearNs806.inj_tot_deg_eq_lem (by
    rw [← mul_one (MatrixLinearNs806.injDef_100 β), ← this, ← mul_assoc, ← (MatrixLinearNs806.matrix_iff_lem_62 c1 c2).1 l, (MatrixLinearNs806.matrix_iff_lem_62 c1 c2).1 l', mul_assoc, this, mul_one])
  obtain ⟨M, p, U⟩ := U 3 three_pos
  obtain ⟨s, s0, t, -⟩ := H σ u α β M e a b p (fun y y' r => (U y y' r).imp fun _ => And.left) x x' ⟨u, m, artin_galois_eq_lem_6518⟩
  rw [IsCoreArithmeticLePred110, IsCoreArithmeticLePred110, ← div_div, ← div_div, map_div₀]
  exact ((congrArg₂ (· / ·) (t i).2 (t j).1).trans (mul_div_mul_left _ _ s0)).symm

end PureShimura.ArtinGaloisNs2080.P
