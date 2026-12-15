import Proofs.ArtinGalois.CoreArithmeticNs3718PolynomialRingsNs852
import Proofs.ArtinGalois.CoreArithmeticNs16MatrixEq668
import Proofs.ComplexAnalytic.MatrixLinearRingNs4Lt92
import Proofs.ComplexAnalytic.ComplexAnalyticNs70ComplexAnalyticEq
import Proofs.ConvexMeasure.ConvexMeasureNs1412CombinatoricsGraphEq
import Proofs.ComplexAnalytic.MatrixLinearNs248MvpolyPolyAbs
import Proofs.PolynomialRings.KCoreArithmeticExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3718.ComplexAnalyticNs76
open PureShimura MvPolynomial TensorLiouvilleNs194 TensorLiouvilleNs194.MatrixLinearRingNs4 PolynomialRingsNs2102 U.CoreArithmeticNs16 PureShimuraBounds.K
open MatrixLinearNs2372 (ConvexMeasureNs1122)

theorem complex_analytic_exists_of_mvpoly_poly_lem_4 {D : PolynomialRingsNs280} {κ μ : Type} [Fintype κ] [Fintype μ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω)
    (li : sum_eq_lem_420 c.Ω fun v => θ (c.pt v)) (IsHasSumEqPred : IsAnalyticExistsPred c.Ω fun v => θ (c.pt v)) {k R : ℕ} {a₀ : μ → MvPolynomial κ ℂ} (linear_recurrence_eq_lem_476 : 0 < k)
    (h : ∀ m, (a₀ m).IsHomogeneous k) (core_arithmetic_iff_lem_206 : MatrixLinearNs92 D.X θ fun y => MatrixLinearNs98 a₀ (θ y)) (b : ContainsSpecialLinear R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R)
    (l : k ≤ R) (y : IsArtinGaloisEqPred1512 R (· ∈ ArtinGaloisNs2926 D.X θ)) (y' : IsArtinGaloisEqPred1512 R (· ∈ ArtinGaloisNs2926 D.X fun y => MatrixLinearNs98 a₀ (θ y))) : ∃ a : μ → MvPolynomial κ ℂ,
      (∀ m, (a m).IsHomogeneous k ∧ PolynomialRingsNs8 (A 90 R) (a m)) ∧ ∀ y ∈ D.X, ConvexMeasureNs1122 (MatrixLinearNs98 a₀ (θ y)) (MatrixLinearNs98 a (θ y)) := by
  classical
  have convexMeasureDef_82 : MatrixLinearNs92 c.Ω (fun v => θ (c.pt v)) fun v => MatrixLinearNs98 a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_iff_lem_206 _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => core_arithmetic_ne_zero_lem_70 _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := ComplexAnalyticNs70.complex_analytic_eq_lem_336 _ κ μ c.Ω _ k a₀ c.op.1 matrix_linear_eq_lem_6810 li linear_recurrence_eq_lem_476 h convexMeasureDef_82
  rw [diff_on_diff_eq_lem c θ] at y
  rw [diff_on_diff_eq_lem c fun y => MatrixLinearNs98 a₀ (θ y)] at y'
  have z : 0 ∉ ArtinGaloisNs2926 c.Ω fun v => MatrixLinearNs98 a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (convexMeasureDef_82 v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small MatrixLinearNs248.polynomial_rings_mem_lem_436 MatrixLinearNs248.core_arithmetic_eq_lem_9302 b n n' l y y' z g₀ fun γ d g x m =>
    matrix_linear_prop_of_matrix_lem ConvexMeasureNs1412.cont_mem_lem_26 ConvexMeasureNs1412.convex_measure_eq_lem_4656 c.op.1 c.op.2.2.1 matrix_linear_eq_lem_6810.differentiableOn IsHasSumEqPred linear_recurrence_eq_lem_476 z d g (L _ (g 0 (Metric.mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((diff_on_diff_eq_lem c θ).le (val_lt_lem_92 θ m))⟩
theorem matrix_linear_iff_of_submodule_lem_24 {B κ ι : Type} [Fintype κ] [Fintype ι] {X : Set B} {η : B → κ → ℂ} {Z : B → ι → ℂ} {R : ℕ} (b : ContainsSpecialLinear R) (n : Fintype.card κ ≤ R)
    (n' : Fintype.card ι ≤ R) (h : IsArtinGaloisEqPred1512 R (IsPolynomialRingsExistsPred280 X η Z)) : IsArtinGaloisEqPred1512 (A 1 R) (· ∈ ArtinGaloisNs2926 X η) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ) 0 := ⟨n⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) R 0 := ⟨le_rfl⟩
  have h1 := CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 b) h
  have h2 := (CoreArithmeticNs2824.ex (T := artinGaloisDef_1422) (S := fun _ x z => IsPolynomialRingsExistsPred280 X η Z (x, z)) (h := h1)).polynomial_rings_eq_lem_78 (S' := fun _ x => x ∈ ArtinGaloisNs2926 X η) fun _ x =>
    ⟨fun ⟨y, m, s, s0, e⟩ => ⟨(1 : ℂ) • Z y, y, m, s, 1, s0, one_ne_zero, Prod.ext e rfl⟩,
      fun ⟨_, y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩
  exact polynomial_rings_prop_of_abs_lem_6 b (h := h2)
section
variable {n r M R R' : ℕ} {L : MatrixMatrixSumStruct n} {J J' : Fin n → ℝ} {θ : Fin r → MatrixLinearNs718 L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem card_iff_lem_48 : MvpolyPolyStruct254 L J θ Λ R ζ ↔ IsArtinGaloisPropPred66 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (matrixLinearDef_510 L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (artin_galois_iff_lem_622 L).1 (c i), fun j f hf => e j f ((artin_galois_iff_lem_622 L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (artin_galois_iff_lem_622 L).2 (e i), fun j f hf => g j f ((artin_galois_iff_lem_622 L).1 hf)⟩, p, q, s, t⟩⟩
theorem complex_analytic_iff_lem_44 : MvpolyPolyStruct254 L J θ (core_arithmetic_eq_of_matrix_lem_476 L J M) R ζ ↔ ArtinGaloisNs80 L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem mvpoly_poly_eq_lem_212 (h : MvpolyPolyStruct254 L J θ Λ R ζ) (l : R ≤ R') : MvpolyPolyStruct254 L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, MatrixLinearNs466 R P → MatrixLinearNs466 R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem complex_analytic_exists_lem_58 (m : J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (h : MvpolyPolyStruct254 L J θ Λ R ζ) : ∃ θ', MvpolyPolyStruct254 L J' θ' Λ R ζ ∧ cone_2 L J' θ' = cone_2 L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', IsArtinGaloisPropPred66 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') (fun _ => Λ) θ' 0 R ζ ∧
      artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') θ' = artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (matrixLinearDef_510 L J) θ := by
    rw [← artin_galois_mem_lem_216 L m, ← artin_galois_eq_lem_982 L m]
    exact ⟨θ, card_iff_lem_48.1 h, rfl⟩
  exact ⟨θ', card_iff_lem_48.2 p, q⟩
end
theorem IsArtinGaloisLtPred2 {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ) (a := q.out) (b := q'.out)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩
theorem matrix_linear_eq_lem_120 {n r : ℕ} {L : MatrixMatrixSumStruct n} {J J' : Fin n → ℝ} (m : J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (Θ : Fin r → MatrixLinearNs718 L J → ℂ) : ∃ witt_fld : Fin r → MatrixLinearNs718 L J' → ℂ,
    (∀ Λ R ζ, MvpolyPolyStruct254 L J' witt_fld Λ R ζ ↔ MvpolyPolyStruct254 L J Θ Λ R ζ) ∧ ∀ Λ M R, CoreArithmeticNs6 L J' witt_fld Λ M R → CoreArithmeticNs6 L J Θ Λ M R := by
  obtain ⟨witt_fld, p, q⟩ : ∃ witt_fld, artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') witt_fld = artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (matrixLinearDef_510 L J) Θ ∧ ∀ Λ R ζ,
      IsArtinGaloisPropPred66 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') (fun _ => Λ) witt_fld 0 R ζ ↔ IsArtinGaloisPropPred66 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (matrixLinearDef_510 L J) (fun _ => Λ) Θ 0 R ζ := by
    rw [artin_galois_mem_lem_216 L m, artin_galois_eq_lem_982 L m]
    exact ⟨Θ, rfl, fun _ _ _ => .rfl⟩
  replace p : cone_2 L J' witt_fld = cone_2 L J Θ := p
  have k := fun Λ R ζ => card_iff_lem_48.trans ((q Λ R ζ).trans card_iff_lem_48.symm)
  refine ⟨witt_fld, k, fun Λ M R ⟨r, θ, ξ, 𝒬, a, b, c, d⟩ => ?_⟩
  obtain ⟨θ', c1, c2⟩ := complex_analytic_exists_lem_58 m (complex_analytic_iff_lem_44.2 b)
  rw [artin_galois_eq_lem_1026 (artin_galois_mem_lem_216 L m)] at c1
  exact ⟨r, θ', ξ, 𝒬, (k ..).1 a, complex_analytic_iff_lem_44.1 c1, c, fun y u => by rw [← p, c2]; exact d y ((artin_galois_mem_lem_216 L m).ge u)⟩

end PureShimuraBounds.CoreArithmeticNs3718.ComplexAnalyticNs76
