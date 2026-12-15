import Proofs.PolynomialRings.PolynomialRingsNs1318PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
open PureShimura Matrix MvPolynomial Filter Topology PolynomialRingsNs1568.K
open W (deriv_eq_zero_lem coreArithmeticDef_224 matrix_eq_lem_36)
open MatrixLinearNs826 (IsMatrixLinearEventuallyPred26)
variable {D : PolynomialRingsNs280} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
  {u : IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ} {η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
theorem abs_le_lem_1984 (h : CombinatoricsGraphNs1064.AbelianHeightsNs314 D j f) (t : ℂ) (e : ∀ y ∈ D.X, g y = t * f y ^ w) : CombinatoricsGraphNs1064.AbelianHeightsNs314 D (w * j) g :=
  let ⟨C, c⟩ := h; ⟨‖t‖ ^ 2 * C ^ w, fun y m => by
    have : 0 ≤ CombinatoricsGraphNs1064.matrixMatrixDef_4 D y := norm_nonneg _
    rw [e y m, norm_mul, norm_pow, mul_pow, pow_right_comm, mul_comm w, pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (c y m) w) (by positivity)⟩
theorem polynomial_rings_prop_lem_1058 (IsCoreArithmeticEqPred2272 : IsArtinGaloisExistsPred474) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (h : SchemesCurvesStruct258 D M w η) {p : Fin r → Prop} (b : ∀ i, p i → CombinatoricsGraphNs1064.AbelianHeightsNs314 D w (η · i))
    (n : ∀ y ∈ D.X, ∃ i, p i ∧ η y i ≠ 0) : MatrixLinearNs826.ComplexAnalyticNs18 M w η := by
  obtain ⟨T, e⟩ : ∃ T : Finset (Fin r), ∀ i, i ∈ T ↔ p i := by classical exact ⟨Finset.univ.filter p, Finset.mem_filter_univ⟩
  refine ⟨⟨_, IsCoreArithmeticEqPred2272 D M w r η T M0 LinearRecurrenceNs110 h (fun i x => b i ((e i).1 x)) fun y x => (n y x).imp fun i v => ⟨(e i).2 v.1, v.2⟩, fun S x => ?_⟩,
    h.2.1, polynomial_rings_le_lem_340 h.2, h.1, fun j f => (h.2.2 j f).1⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 x
  exact Finset.card_singleton i
theorem card_norm_exists_of_mvpoly_poly_lem [Fintype κ] (IsCoreArithmeticEqPred2272 : IsArtinGaloisExistsPred474) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (W : AbelianHeightsNs16.ConvexMeasureNs1494 D M η w) (ideal_zmod_eventually_lem : 0 < j) {Q : κ → MvPolynomial (Fin r) ℂ}
    (q : ∀ i, (Q i).IsHomogeneous j ∧ ∀ t, CombinatoricsGraphNs1064.AbelianHeightsNs314 D (w * j) fun y => t * eval (η y) (Q i)) (n : ∀ y ∈ D.X, ∃ i, eval (η y) (Q i) ≠ 0) :
    ∃ m ≤ Fintype.card κ + r ^ j, ∃ (e : Fin m → κ ⊕ (Fin j → Fin r)) (t : ℂ) (θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ), t ≠ 0 ∧
      (MatrixLinearNs826.ComplexAnalyticNs18 M (w * j) θ ∧ ‖θ D.y₀‖ = 1) ∧ ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := by
  obtain ⟨m, l, e, t, t0, h⟩ := matrix_linear_ne_zero_lem_22 j (fun y : D.X => η y) Q ⟨_, mem_connectedComponentIn D.mem⟩ fun y => n y y.2
  obtain ⟨θ, hθ⟩ : ∃ θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ, ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := h (fun y => θ y) fun y => hθ y
  have hm : ∀ a : κ ⊕ (Fin j → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous j := Sum.rec (fun i => (q i).1) mvpoly_poly_submodule_eq_zero_lem_4
  have polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 M (w * j) (θ · i) := fun i => witt_subspace_eq_lem_792 (sum_mem_lem_1720 t (polynomial_rings_eq_of_mvpoly_poly_lem_42 (polynomial_rings_le_lem_340 W) (hm (e i)))) fun y _ => hθ y i
  refine ⟨m, l, e, t, θ, t0, ⟨polynomial_rings_prop_lem_1058 IsCoreArithmeticEqPred2272 M0 LinearRecurrenceNs110 ⟨h1, mul_pos W.1 ideal_zmod_eventually_lem, fun i f => ⟨fun a => ?_, fun ⟨P, a, b⟩ => witt_subspace_eq_lem_792 (polynomial_rings_eq_of_mvpoly_poly_lem_42 polynomial_rings_iff_lem_218 a) b⟩⟩
    (p := fun i => ∃ b, e i = .inl b) (fun i ⟨b, x⟩ => ?_) fun y x => h3 ⟨y, x⟩, h2⟩, hθ⟩
  · obtain ⟨P, p1, p2⟩ := (W.2 (j * i) f).1 (by rwa [← mul_assoc])
    obtain ⟨P', core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := h4 i P p1
    exact ⟨P', core_arithmetic_ne_zero_lem_70, fun y x => (p2 y x).trans (matrix_linear_le_lem_512 ⟨y, x⟩)⟩
  · rw [show (θ · i) = fun y => t * eval (η y) (Q b) from funext fun y => by rw [hθ, x]; rfl]
    exact (q b).2 t
end PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
