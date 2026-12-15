import Proofs.TensorLiouville.MatrixLinearNs466WittSubspaceEq
import Proofs.ArtinGalois.MatrixLinearNs466ArtinGaloisEq
import Proofs.ArtinGalois.ConvexMeasureSitesNsMatrixLinearNs332

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.MatrixLinearNs466
open Matrix MvPolynomial Filter Topology PureShimura.H
open MatrixLinearNs2372.F (AlgebraicNumbers linear_recurrence_le_lem)
open OptimalSubvarieties (ArtinGaloisNs3122)
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 discrFinrankLogDef_6)
open Module (finrank)
variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {𝒰 : Ultrafilter ℕ} {y : ℕ → IsPolynomialRingsEqPred490 D.n ℝ} {c₁ : Fin (C.r 3)}

theorem tensor_liouville_exists_lem_88 (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) (hy : ∀ m, y m ∈ D.X) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {ξ : Fin (C.r 3) → ℂ}
    (h : ArtinGaloisNs3122 AlgebraicNumbers 𝒰 (fun m => linear_recurrence_le_lem (C.θ 3) c₁ (y m)) ξ) : ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ linear_recurrence_le_lem (C.θ 3) c₁ p = ξ := by
  have B := (C.base 3 three_pos dvd_rfl).1.model
  have one : ξ c₁ = 1 := (mvpoly_poly_iff_lem_86 h c₁).2 (n.mono fun m a => div_self a)
  have ch : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ T, T ∈ C.𝒯 3 ∧ ∏ i ∈ T, C.θ 3 (y m) i ≠ 0 := .of_forall fun m => B.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (hy m)
  obtain ⟨T, hT⟩ := Ultrafilter.eventually_exists_iff.1 ch
  have t : ∏ i ∈ T, ξ i ≠ 0 := (prod_le_of_card_lem_2 h T id).2 ((hT.and n).mono fun m a => Finset.prod_ne_zero_iff.2 fun i hi =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 a.1.2 i hi) a.2)
  have polynomial_rings_prop_lem_664 := dq _ _ D.X (C.θ 3) AlgebraicNumbers artin_galois_eq_lem_7014 fun σ u p v => by
    obtain ⟨e1, e2⟩ := C.ex 3 σ three_pos dvd_rfl (u _ (ConvexMeasureSitesNs.artin_galois_iff_lem_346 C three_pos dvd_rfl))
    obtain ⟨p', w, a, b⟩ := e1 p v
    exact ⟨p', e2 _ _ _ a b⟩
  obtain ⟨p, a, s, -, e⟩ := B.image ξ (fun z => one_ne_zero (one.symm.trans (congrFun z c₁))) ⟨T, hT.exists.elim fun _ a => a.1, t⟩
    fun k P hP v => by
      refine (Submodule.span_le (p := (RingHom.ker (eval ξ)).restrictScalars ℂ)).2 ?_ (polynomial_rings_prop_lem_664 k P hP v)
      rintro Q ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩
      refine (h Q core_arithmetic_exists_lem_182).2 (.of_forall fun m => ?_)
      show eval (linear_recurrence_le_lem (C.θ 3) c₁ (y m)) Q = 0
      rw [ConvexMeasureSitesNs.matrix_linear_eq_lem_7162, ConvexMeasureSitesNs.polynomial_rings_eq_of_mvpoly_poly_lem_856 witt_subspace_eq_lem_336, matrix_linear_ne_zero_lem_334 _ (hy m), mul_zero]
  have e1 : s * C.θ 3 p c₁ = 1 := (congrFun e c₁).symm.trans one
  exact ⟨p, a, right_ne_zero_of_mul_eq_one e1, by rw [ConvexMeasureSitesNs.matrix_linear_eq_lem_7162, e, eq_inv_of_mul_eq_one_left e1]⟩

theorem logSqrtDef_10 {M a : ℕ} {𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ} (PolynomialRingsNs498 : 𝒜 0 = 1) (c₀ : Fin (C.r M)) (x : IsPolynomialRingsEqPred490 D.n ℝ) (i : Fin (C.r 3)) :
    IsConvexMeasureLePred C M 𝒜 c₀ x (.inr (0, c₁, i)) = linear_recurrence_le_lem (C.θ 3) c₁ x i := by
  show linear_recurrence_le_lem (C.θ 3) c₁ (submoduleMatrixMatrixDef_2 (𝒜 0) *ᵥ x) i = _
  rw [PolynomialRingsNs498, L.matrix_eq_lem_870, one_mulVec]

theorem lift (lim : OptimalSubvarieties.CombinatoricsGraphNs804) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {p : IsPolynomialRingsEqPred490 D.n ℝ} (hp : p ∈ D.X)
    (p1 : C.θ 3 p c₁ ≠ 0) (h : ArtinGaloisNs3122 AlgebraicNumbers 𝒰 (fun m => linear_recurrence_le_lem (C.θ 3) c₁ (y m)) (linear_recurrence_le_lem (C.θ 3) c₁ p)) {M a : ℕ} {𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ}
    (PolynomialRingsNs498 : 𝒜 0 = 1) (lv : ConvexMeasureCellNs8 M 𝒜) {c₀ : Fin (C.r M)} (p0 : C.θ M p c₀ ≠ 0) : ∃ x : ℕ → IsPolynomialRingsEqPred490 D.n ℝ,
      ArtinGaloisNs3122 AlgebraicNumbers 𝒰 (fun m => IsConvexMeasureLePred C M 𝒜 c₀ (x m)) (IsConvexMeasureLePred C M 𝒜 c₀ p) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), x m ∈ D.X ∧
        linear_recurrence_le_lem (C.θ 3) c₁ (x m) = linear_recurrence_le_lem (C.θ 3) c₁ (y m) ∧ MatrixLinearNs2372.ConvexMeasureNs1122 (C.θ 3 (y m)) (C.θ 3 (x m)) := by
  obtain ⟨l1, sqrtNormIntegralDef⟩ := core_arithmetic_eq_of_matrix_lem_476 D C M _ 𝒜 c₀ lv p hp p0
  obtain ⟨z, hz⟩ := ((lim _ AlgebraicNumbers 𝒰 _ artin_galois_eq_lem_7014).2 _ h).2 _ (IsConvexMeasureLePred C M 𝒜 c₀ p) fun j =>
    artin_galois_prop_lem_86 (fun t ht => (le_sup_right : _ ≤ AlgebraicNumbers ⊔ _) (Subfield.subset_closure ht)) (sqrtNormIntegralDef c₁ j p1)
  have h2 : ArtinGaloisNs3122 AlgebraicNumbers 𝒰 z (IsConvexMeasureLePred C M 𝒜 c₀ p) := tensor_liouville_iff_lem_30 hz .inr
  obtain ⟨q, witt_subspace_eq_lem_336, -⟩ := lv.2.1
  obtain ⟨T, T1, MatrixLinearNs352⟩ := (C.base M lv.1 ((dvd_mul_right 3 _).trans witt_subspace_eq_lem_336)).1.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 p hp
  have e1 := (prod_le_of_card_lem_2 h2 T .inl).1 (Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 MatrixLinearNs352 i hi) p0)
  have e2 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, z m (.inr (0, c₁, i)) = linear_recurrence_le_lem (C.θ 3) c₁ (y m) i := eventually_all.2 fun i =>
    (mvpoly_poly_iff_lem_172 hz (.inr (.inr (0, c₁, i))) (.inl i)).1 (logSqrtDef_10 C PolynomialRingsNs498 c₀ p i)
  have matrix_linear_eq_lem_9940 : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ IsConvexMeasureLePred C M 𝒜 c₀ x = z m := by
    filter_upwards [((lim _ AlgebraicNumbers 𝒰 _ artin_galois_eq_lem_7014).2 _ h2).1, e1] with m mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    exact l1 _ (mvpoly_poly_eq_zero_lem_256.2 fun Q e => (witt_subspace_eq_lem_746 _ Q).symm.trans (mvpoly_poly_eq_lem_1986 _ (OptimalSubvarieties.MatrixLinearNs2724.schemes_curves_iff_lem.2 ⟨Q, rfl⟩) ((witt_subspace_eq_lem_746 _ Q).trans e))) ⟨T, T1, polynomial_rings_eq_lem_4406⟩
  obtain ⟨x, hx⟩ := matrix_linear_eq_lem_9940.choice
  refine ⟨x, tensor_liouville_eq_lem_224 h2 (hx.mono fun m b => b.2.2.symm), ?_⟩
  filter_upwards [hx, e2, n] with m mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  have r : ∀ i, C.θ 3 (x m) i / C.θ 3 (x m) c₁ = C.θ 3 (y m) i / C.θ 3 (y m) c₁ := fun i =>
    (logSqrtDef_10 C PolynomialRingsNs498 c₀ (x m) i).symm.trans ((congrFun mvpoly_poly_eq_lem_1986.2.2 _).trans (polynomial_rings_eq_lem_4406 i))
  have n' : C.θ 3 (x m) c₁ ≠ 0 := fun z => div_ne_zero polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_3516 ((r c₁).symm.trans (by rw [z, zero_div]))
  exact ⟨mvpoly_poly_eq_lem_1986.1, funext r, C.θ 3 (x m) c₁ / C.θ 3 (y m) c₁, div_ne_zero n' polynomial_rings_eq_lem_3516, funext fun i =>
    ((div_eq_iff n').1 (r i)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩

end PureShimura.Z.MatrixLinearNs466
