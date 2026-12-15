import Proofs.PolynomialRings.PolynomialRingsNs1828MatrixLinear1292

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1828
open MvPolynomial hiding funext
open Matrix Complex PureShimura.Z.ConvexMeasureSitesNs PureShimura.MatrixLinearNs826.K
open PureShimura.MatrixLinearNs806 (core_arithmetic_le_lem_6248 matrix_linear_eq_lem_4446 matrix_norm_iff_of_prime_lem)
open PureShimura.CombinatoricsGraphNs1064 (IsDiffAbsExistsPred)
open PureShimura.CombinatoricsGraphNs1064.P (core_arithmetic_eq_lem_24950 core_arithmetic_eq_lem_248)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.MatrixLinearNs826 (idealIdealDef)
open PureShimura.W (CoreArithmeticNs40)
open PureShimura.H (matrix_linear_eq_lem_120)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {M N w r Δ s : ℕ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ}

theorem finrank_submodule_le_lem_26 : D.finrankDef_12 U x ≤ D.n :=
  (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem matrix_linear_exists_lem_906 (dg : IsArtinGaloisExistsPred578) (ind : ComplexAnalyticStruct) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (E : CoreArithmeticNs40 D 3 w z Δ) (L : ConvexMeasureCellNs8 D Γ M) (h : D.ArtinGaloisNs1668 U x) {δ₀ C₀ : ℕ}
    (b : ∀ k, finrank_card_le_of_norm_lem (norm_ne_zero_of_deriv_inj_lem D Γ k) (D.submoduleAbsDef U x) (δ₀ * (k + C₀) ^ D.finrankDef_12 U x)) : ∃ δ C, δ ≤ (Δ + D.n) ^ (2 * D.n) * δ₀ ∧ abelianHeightsDef_396 D Γ U x δ ∧
    (∀ k, IsSumExistsPred28 (norm_ne_zero_of_deriv_inj_lem D Γ (w * (k + C))) (D.submoduleAbsDef U x) (δ * (k + D.finrankDef_12 U x).choose (D.finrankDef_12 U x))) ∧
    ∀ k j (g : Fin (δ * (k + 1) ^ D.finrankDef_12 U x + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), ∀ h ∈ norm_ne_zero_of_deriv_inj_lem D Γ j, (∃ y ∈ D.submoduleAbsDef U x, h y ≠ 0) →
      (∀ i, g i ∈ norm_ne_zero_of_deriv_inj_lem D Γ (j + w * k) ∧ ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ y ∈ D.submoduleAbsDef U x, ∀ t : ℂ, h y ≠ 0 →
        P.eval₂ (eval (t • z y)) (t ^ k * g i y / h y) = 0) → ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.submoduleAbsDef U x, ∑ i, a i * g i y = 0 := by
  obtain ⟨-, -, -, polynomial_rings_lt_lem_158, wd⟩ := E.pos
  obtain ⟨δ, C, -, a, c⟩ := dg _ _ (norm_ne_zero_of_deriv_inj_lem D Γ) _ z w _ δ₀ C₀ (matrixLinearDef_1292 D Γ) (matrix_linear_exists_lem_1158 (core_arithmetic_le_lem_6338 D U x h).2.2.2.2.2.2.2.1 ⟨x, polynomial_rings_eq_zero_lem_156 h.1⟩) polynomial_rings_lt_lem_158
    (fun i => polynomial_rings_exists_lem_530 L.2.2.2 (E.polynomial_rings_iff_lem_218 i)) (fun k f a => (E.int M k f L.1 (polynomial_rings_exists_lem_530 L.2.2.1 a)).imp fun P p =>
      ⟨p.1, fun m => (p.2.1 m).1, fun y m => p.2.2 y m.1⟩) (ind D 3 w r z Δ U x E h) b
  have k : ∀ t ≤ Δ + D.n, t ^ D.finrankDef_12 U x ≤ (Δ + D.n) ^ D.n := fun t a =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) finrank_submodule_le_lem_26)
  exact ⟨δ, C, a.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (k _ (finrank_submodule_le_lem_26.trans
    (Nat.le_add_left _ _)))) (k w (by omega))).trans_eq (by rw [two_mul, pow_add]))), c⟩

theorem artin_galois_prop_lem_1510 (ub : IsFinrankLePred84) (dg : IsArtinGaloisExistsPred578) (ind : ComplexAnalyticStruct) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (al : ArtinGaloisStruct436) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (polynomial_rings_eq_lem_4466 : F.IsLinearRecurrenceExistsPred8) : IsCardExistsPred118 := by
  intro D w r z Δ Γ M U x d s E L h dl polynomial_rings_iff_lem_290
  classical
  obtain ⟨y₀, -, sumDef_200, gen⟩ := polynomial_rings_eq_lem_4466 D U x _ h isOpen_univ ⟨x, trivial, polynomial_rings_eq_zero_lem_156 h.1⟩
  obtain ⟨M0, LinearRecurrenceNs110, l1, sqrtNormIntegralDef⟩ := id L
  obtain ⟨Q, _, ρ, r1, r2, -⟩ := artin_galois_prop_lem_1718 M0 le_rfl (le_refl (D.core_arithmetic_eq_of_matrix_lem_476 3))
  obtain ⟨P, hP⟩ : ∃ P : matrixLinearDef_768 D.n → Prop, ∀ γ, P γ ↔ ∃ g ∈ Γ, arithmeticAction (g * γ) '' D.submoduleAbsDef U x = D.submoduleAbsDef U x := ⟨_, fun _ => Iff.rfl⟩
  have p1 : ∀ g ∈ Γ, ∀ γ, P (g * γ) → P γ := fun g a γ p =>
    let ⟨g', b, e⟩ := (hP _).1 p; (hP _).2 ⟨g' * g, mul_mem b a, by rwa [mul_assoc]⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Set (IsPolynomialRingsEqPred490 D.n ℝ), ∀ y, y ∈ Z ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ¬ P γ ∧ y ∈ arithmeticAction γ '' D.submoduleAbsDef U x :=
    ⟨{y | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ¬ P γ ∧ y ∈ arithmeticAction γ '' D.submoduleAbsDef U x}, fun _ => Iff.rfl⟩
  have matrix_linear_mem_lem_1776 : ∀ g ∈ Γ, ∀ y ∈ Z, arithmeticAction g y ∈ Z := fun g a y m => by
    obtain ⟨γ, b, n, y', m', rfl⟩ := (IsConvexMeasureExistsPred82 _).1 m
    exact (IsConvexMeasureExistsPred82 _).2 ⟨g * γ, mul_mem (sqrtNormIntegralDef a) b, mt (p1 g a γ) n, y', m', core_arithmetic_eq_lem_24950 _ _ _⟩
  have matrix_linear_ne_zero_lem_38 : ∀ Λ ≤ Γ, abelian_heights_le_lem_94 Λ Z = Z := fun Λ l => Set.Subset.antisymm (by rintro _ ⟨g, a, y, m, rfl⟩; exact matrix_linear_mem_lem_1776 g (l a) y m)
    fun _ => artin_galois_mem_lem_1248
  have matrix_linear_mem_lem_616 : ∀ a ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, P a → arithmeticAction a y₀ ∉ Z := fun a b p m => by
    obtain ⟨γ, c, n, y, m, e⟩ := (IsConvexMeasureExistsPred82 _).1 m
    obtain ⟨g, u, v⟩ := (hP _).1 p
    refine n ((hP _).2 ⟨g, u, Eq.trans ?_ v⟩)
    rw [show g * a = g * γ * (γ⁻¹ * a) by group, PureShimura.L.core_arithmetic_eq_lem_24950 (g * γ),
      gen (γ⁻¹ * a) (mul_mem (inv_mem c) b) (by rwa [core_arithmetic_eq_lem_24950, ← e, matrix_linear_eq_lem_4446])]
  obtain ⟨C, hC⟩ := ub D Γ (D.core_arithmetic_eq_of_matrix_lem_476 3) M _ Z y₀ (s.filter fun a => a ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ P a) L ⟨M0, LinearRecurrenceNs110, l1.trans sqrtNormIntegralDef, le_rfl⟩ sqrtNormIntegralDef
    (fun _ a => a.1) (matrix_linear_exists_lem_1158 (core_arithmetic_le_lem_6338 D U x h).2.2.2.2.2.2.2.1 ⟨_, sumDef_200⟩) sumDef_200 ⟨closed_iff_lem.2 ⟨fun y m => by
      obtain ⟨γ, b, -, y', m', rfl⟩ := (IsConvexMeasureExistsPred82 _).1 m
      exact polynomial_rings_mem_lem_224 b m'.1, fun y m n => by
      obtain ⟨j, f, a, b, c⟩ := artin_galois_exists_lem_6 (matrixLinearDef_1292 D (D.core_arithmetic_eq_of_matrix_lem_476 M)) (y := y) ((Set.toFinite {q | ¬ P (ρ q)}).image fun q =>
        abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (arithmeticAction (ρ q) '' D.submoduleAbsDef U x)) (by
          rintro _ ⟨q, v, rfl⟩
          obtain ⟨U', a, b⟩ := absDef_436 (r1 q) h
          beta_reduce
          rw [b]
          refine polynomial_rings_exists_lem_822 poly_prop_of_coeff_lem_4 al M0 LinearRecurrenceNs110 a m ?_
          rintro ⟨g, u, y', m', rfl⟩
          exact n (matrix_linear_mem_lem_1776 g (l1 u) y' ((IsConvexMeasureExistsPred82 _).2 ⟨_, r1 q, v, b.ge m'⟩)))
      refine ⟨f, a.1, fun y m => b y ?_, c⟩
      obtain ⟨γ, u, n, y', m', rfl⟩ := (IsConvexMeasureExistsPred82 _).1 m
      obtain ⟨q, v⟩ := r2 γ u
      exact ⟨_, ⟨q, fun p => n (p1 _ (inv_mem (l1 v)) γ (by rwa [show (γ * (ρ q)⁻¹)⁻¹ * γ = ρ q by group])), rfl⟩, _, v, _,
        ⟨y', m', rfl⟩, by rw [← core_arithmetic_eq_lem_24950, inv_mul_cancel_right]⟩⟩, matrix_linear_ne_zero_lem_38 _ l1⟩ (matrix_linear_ne_zero_lem_38 _ le_rfl)
    (fun a m => let ⟨u, v⟩ := (Finset.mem_filter.1 m).2; ⟨u, matrix_linear_mem_lem_616 a u v⟩)
    (fun m => matrix_linear_mem_lem_616 1 (one_mem _) ((hP _).2 ⟨1, one_mem _, by rw [one_mul, PureShimura.L.core_arithmetic_eq_lem_248]⟩) (by rwa [core_arithmetic_eq_lem_248]))
    fun γ u => (em (P γ)).symm.imp (fun n y m => (IsConvexMeasureExistsPred82 _).2 ⟨γ, u, n, m⟩) fun p => by
      obtain ⟨g, a, e⟩ := (hP _).1 p
      obtain ⟨t, t1, t2⟩ := polynomial_rings_iff_lem_290 _ (mul_mem (sqrtNormIntegralDef a) u) e
      exact ⟨t, Finset.mem_filter.2 ⟨t1, inv_mem_iff.1 ((mul_mem_cancel_left (mul_mem (sqrtNormIntegralDef a) u)).1 (sqrtNormIntegralDef t2)),
        (hP _).2 ⟨_, t2, by rwa [inv_mul_cancel_right]⟩⟩, (mul_mem_cancel_left a).1 (by rwa [← mul_assoc])⟩
  obtain ⟨δ, -, a, b, -⟩ := matrix_linear_exists_lem_906 dg ind core_arithmetic_le_lem_6338 E L h (δ₀ := s.card * d) (C₀ := C + 1) fun k => matrix_linear_le_lem_828 (hC k _ (dl _))
    subset_rfl subset_rfl ((Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)).trans_eq (mul_assoc _ _ _).symm)
  exact fun k => matrix_linear_le_lem_828 (b k) subset_rfl subset_rfl (Nat.mul_le_mul_right _ (a.trans_eq (mul_assoc _ _ _).symm))

theorem card_le_of_mvpoly_poly_lem_20 (linear_recurrence_eq_lem_320 : MatrixLinearNs2372.F.PolynomialRingsNs1298) (p2 : MatrixLinearNs2372.F.BinaryPolynomial) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (h : MatrixLinearNs2372.F.ArtinGaloisNs80 X θ 𝒯)
    (s : MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) W) {𝒞 : Set (Set A)} (c : 𝒞.Countable) (cl : ∀ Y ∈ 𝒞, MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) Y) (le : W ⊆ ⋃₀ 𝒞) :
    ∃ Y ∈ 𝒞, W ⊆ Y := by
  choose! t ht using fun Y m => ((linear_recurrence_eq_lem_320 A κ X θ).1 Y (cl Y m)).1
  obtain ⟨p, m, e⟩ := (p2 A κ X θ 𝒯 h).1 W _ s (c.biUnion fun Y _ => show (Subfield.closure (t Y : Set ℂ) : Set ℂ).Countable from
    Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨Y, a, b⟩ := le m
  refine ⟨Y, a, fun y n => by_contra fun u => ?_⟩
  obtain ⟨_, ⟨k, P, p1, p2, rfl⟩, v, v'⟩ := (closed_iff_lem.1 (ht Y a)).2 y (e n).1 u
  exact v' ((e n).2 _ ⟨k, P, p1, fun m => Set.mem_biUnion a (p2 m), rfl⟩ (v p b))

section
variable {δ δ' : Fin s → CoreArithmeticNs1920 D.n ℚ}
theorem convex_measure_iff_lem_118 {v : IsPolynomialRingsEqPred490 D.n ℚ} : v ∈ polynomialRingsDef_842 δ ↔ ∀ j, δ j *ᵥ v = v := by
  simp only [polynomialRingsDef_842, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem matrix_linear_iff_lem_556 : y ∈ matrixLinearDef_666 (polynomialRingsDef_842 δ) ↔ ∀ j, matrix_linear_eq_lem_120 D (δ j) y = y :=
  ⟨fun h j => (L.submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 (δ j)).mulVecLin .id)).2 (fun v a => (L.matrix_eq_lem_1592 _ v).trans
    (congrArg matrix_linear_prop_of_prime_lem_26 (convex_measure_iff_lem_118.1 a j))) h, fun h => L.matrix_linear_iff_lem_1258.2 fun φ => convex_measure_iff_lem_118.2 fun j =>
      (L.matrix_iff_lem_134 φ _ y).symm.trans (congrArg (φ ∘ ·) (h j))⟩
theorem matrix_linear_iff_lem_670 (i : ∀ j, D.MatrixLinearNs62 D (δ j)) (m : x ∈ D.X) (h : ∀ j, matrix_linear_eq_lem_120 D (δ j) x = x) : D.ConvexMeasureNs1540 (polynomialRingsDef_842 δ) x :=
  ⟨m, fun v a v' a' => convex_measure_iff_lem_118.2 fun j => (L.MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (i j).2.2.1 v v').trans (by rw [convex_measure_iff_lem_118.1 a j, convex_measure_iff_lem_118.1 a' j]), matrix_linear_iff_lem_556.2 h⟩
theorem submodule_iff_lem_142 (h : ∀ j, matrix_linear_eq_lem_120 D (δ j) x = x) : y ∈ D.submoduleAbsDef (polynomialRingsDef_842 δ) x ↔ y ∈ D.X ∧ ∀ j, matrix_linear_eq_lem_120 D (δ j) y = y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (matrix_linear_iff_lem_556.2 h)).trans matrix_linear_iff_lem_556
def PolynomialRingsNs988 (δ : Fin s → CoreArithmeticNs1920 D.n ℚ) : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {y ∈ D.X | ∀ j, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, matrix_linear_eq_lem_120 D (δ j) y = arithmeticAction γ y}
theorem ideal_subset_lem_2 (h : ∀ j, ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, δ' j = submoduleDef_162 β * δ j) : PolynomialRingsNs988 δ ⊆ PolynomialRingsNs988 δ' := fun y m => ⟨m.1, fun j =>
  let ⟨β, b, e⟩ := h j; let ⟨γ, c, e'⟩ := m.2 j; ⟨β * γ, mul_mem b c, by rw [e, submodule_eq_lem_418, e', core_arithmetic_mem_lem_614, core_arithmetic_eq_lem_24950]⟩⟩
variable (i : ∀ j, D.MatrixLinearNs62 D (δ j)) (l : ∀ j, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, δ j * submoduleDef_162 γ = submoduleDef_162 β * δ j)
include i l
theorem abs_exists_lem_494 (cn : IsDiffAbsExistsPred) (c : ComplexAnalyticNs30 D) (E : CoreArithmeticNs40 D 3 w z Δ) (LinearRecurrenceNs110 : 3 ∣ M) : ∃ T ⊆ norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M) (w + w),
    {y ∈ D.X | ∀ f ∈ T, f y = 0} = PolynomialRingsNs988 δ := by
  have f := fun j a b => mul (matrixLinearDef_1292 D (D.core_arithmetic_eq_of_matrix_lem_476 M)) (polynomial_rings_exists_lem_530 (core_arithmetic_le_lem_6248 LinearRecurrenceNs110) (E.polynomial_rings_iff_lem_218 a)) (core_arithmetic_exists_lem_526 cn c (i j) (l j) (E.polynomial_rings_iff_lem_218 b)) rfl
  have n : ∀ y ∈ D.X, z y ≠ 0 := fun y m e => (E.core_arithmetic_eq_zero_lem_48 y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
  refine ⟨Set.range fun p : Fin s × Fin r × Fin r => (fun y => z y p.2.1 * idealIdealDef D (submoduleMatrixMatrixDef_2 (δ p.1)) w (z · p.2.2) y) -
    fun y => z y p.2.2 * idealIdealDef D (submoduleMatrixMatrixDef_2 (δ p.1)) w (z · p.2.1) y, Set.range_subset_iff.2 fun p =>
      (core_arithmetic_prop_lem_12 (matrixLinearDef_1292 D (D.core_arithmetic_eq_of_matrix_lem_476 M)) _).sub_mem (f _ _ _) (f _ _ _), Set.ext fun y => and_congr_right fun m => ?_⟩
  simp only [Set.forall_mem_range, Prod.forall, Pi.sub_apply, sub_eq_zero, idealIdealDef, mul_div_assoc']
  refine forall_congr' fun j => ?_
  simp only [div_left_inj' (pow_ne_zero w (IsAbsPropPred42 cn (matrix_linear_mem_lem_54 (i j)) m).1)]
  refine ⟨fun h => E.sep _ m _ (core_arithmetic_mem_lem_602 (i j) m) ?_, fun ⟨γ, g, e⟩ a b => ?_⟩
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 (n y m)
    have a1 : z (matrix_linear_eq_lem_120 D (δ j) y) a ≠ 0 := fun e => n _ (core_arithmetic_mem_lem_602 (i j) m) (funext fun b =>
      (mul_eq_zero.1 ((h a b).trans (mul_eq_zero_of_right _ e))).resolve_left a0)
    exact matrix_linear_prop_lem_1048 a0 a1 fun b => (div_eq_div_iff a1 a0).2 ((mul_comm _ _).trans (h a b))
  · rw [show submoduleMatrixMatrixDef_2 (δ j) *ᵥ y = _ from e, show z (arithmeticAction γ y) a = _ from (E.polynomial_rings_iff_lem_218 a).2 γ g y m,
      show z (arithmeticAction γ y) b = _ from (E.polynomial_rings_iff_lem_218 b).2 γ g y m]
    ring
theorem matrix_linear_subset_lem_58 (al : ArtinGaloisStruct436) (linear_recurrence_eq_lem_320 : MatrixLinearNs2372.F.PolynomialRingsNs1298) (p2 : MatrixLinearNs2372.F.BinaryPolynomial) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) {κ : Type} [Fintype κ]
    {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) (m : x ∈ D.X) (h : ∀ j, matrix_linear_eq_lem_120 D (δ j) x = x) :
    Maximal (fun W => MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 θ) W ∧ W ⊆ PolynomialRingsNs988 δ) (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef (polynomialRingsDef_842 δ) x)) := by
  have A := al D M _ θ 𝒯 M0 LinearRecurrenceNs110 b
  have matrix_linear_exists_of_finrank_matrix_lem : ∀ j β γ y, δ j * submoduleDef_162 β = submoduleDef_162 γ * δ j → matrix_linear_eq_lem_120 D (δ j) (arithmeticAction β y) = arithmeticAction γ (matrix_linear_eq_lem_120 D (δ j) y) := fun j β γ y e => by
    rw [← core_arithmetic_mem_lem_614, ← core_arithmetic_mem_lem_614, ← submodule_eq_lem_418, e, submodule_eq_lem_418]
  refine ⟨⟨(A _ _ (L.abelian_heights_eq_lem_404 (matrix_linear_iff_lem_670 i m h))).1, ?_⟩, fun W ⟨core_arithmetic_mem_lem_1062, le⟩ ge => ?_⟩
  · rintro _ ⟨β, u, y, n, rfl⟩
    refine ⟨polynomial_rings_mem_lem_224 u n.1, fun j => ?_⟩
    obtain ⟨γ, g, e⟩ := l j β u
    exact ⟨γ * β⁻¹, mul_mem g (inv_mem (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 u)), by rw [matrix_linear_exists_of_finrank_matrix_lem j β γ y e, ((submodule_iff_lem_142 h).1 n).2, core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_4446]⟩
  haveI : Countable (CoreArithmeticNs1920 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  haveI : Countable (matrixLinearDef_768 D.n) := Units.val_injective.countable
  obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := card_le_of_mvpoly_poly_lem_20 linear_recurrence_eq_lem_320 p2 b.model core_arithmetic_mem_lem_1062 ((Set.to_countable {γ : Fin s → matrixLinearDef_768 D.n | (∀ j, γ j ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) ∧
      ∃ y ∈ D.X, ∀ j, matrix_linear_eq_lem_120 D (submoduleDef_162 (γ j) * δ j) y = y}).image fun γ => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {y ∈ D.X | ∀ j, matrix_linear_eq_lem_120 D (submoduleDef_162 (γ j) * δ j) y = y}) (by
    rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
    beta_reduce
    rw [← show D.submoduleAbsDef (polynomialRingsDef_842 fun j => submoduleDef_162 (γ j) * δ j) y = _ from Set.ext fun _ => submodule_iff_lem_142 e]
    exact (A _ _ (L.abelian_heights_eq_lem_404 (matrix_linear_iff_lem_670 (fun j => det_eq_lem_328 (core_arithmetic_mem_lem_410 (g j)) (i j)) n e))).1.1) fun y n => by
    choose γ g e using (le n).2
    have : ∀ j, matrix_linear_eq_lem_120 D (submoduleDef_162 (γ j)⁻¹ * δ j) y = y := fun j => by rw [submodule_eq_lem_418, e, core_arithmetic_mem_lem_614, matrix_linear_eq_lem_4446]
    exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, (le n).1, this⟩, rfl⟩, artin_galois_mem_lem_1248 ⟨(le n).1, this⟩⟩
  obtain ⟨β, u, x, n, rfl⟩ := sub (ge (artin_galois_mem_lem_1248 (polynomial_rings_eq_zero_lem_156 m)))
  refine sub.trans ?_
  rintro _ ⟨β', u', y, n', rfl⟩
  refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, (submodule_iff_lem_142 h).2 ⟨polynomial_rings_mem_lem_224 u n'.1, fun j => ?_⟩, by rw [core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_4446]⟩
  obtain ⟨ε, v, e⟩ := l j β u
  have k : ∀ y, matrix_linear_eq_lem_120 D (submoduleDef_162 (γ j) * δ j) y = y → arithmeticAction (β * γ j) (matrix_linear_eq_lem_120 D (δ j) y) = arithmeticAction β y := fun y a => by
    rw [core_arithmetic_eq_lem_24950, ← core_arithmetic_mem_lem_614 (γ j), ← submodule_eq_lem_418, a]
  rw [matrix_linear_exists_of_finrank_matrix_lem j β ε y e, polynomial_rings_exists_lem_340 v (mul_mem (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 u) (g j)) (core_arithmetic_mem_lem_602 (i j) n.1)
    ((matrix_linear_exists_of_finrank_matrix_lem j β ε x e).symm.trans ((h j).trans (k x (n.2 j)).symm)), k y (n'.2 j)]
end

theorem combinatorics_graph_eq_lem_20 (ad : IsSumExistsPred106) {A κ ι : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯 𝓕 k₀} (G : MvpolyPolyStruct204 X θ 𝒯 𝓕 k₀) (S : Finset ι)
    {W : ι → Set A} {d C : ι → ℕ} {e δ₀ : ℕ} (h : ∀ i ∈ S, MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) (W i) ∧ W i ⊆ Y ∧ (∀ j ∈ S, W i ⊆ W j → i = j) ∧
      ∀ k, IsSumExistsPred28 (𝓕 (w * (k + C i))) (W i) (d i * (k + e).choose e)) (u : PolynomialRingsNs64 𝓕 Y e δ₀) :
    ∑ i ∈ S, d i ≤ e.factorial * (2 * w + 1) ^ e * δ₀ := by
  obtain ⟨C₁, a⟩ := ad A κ X θ 𝒯 𝓕 k₀ G _ (fun t => W (S.equivFin.symm t)) (fun t => (h _ (Subtype.mem _)).1) fun t t' b =>
    S.equivFin.symm.injective (Subtype.ext ((h _ (Subtype.mem _)).2.2.1 _ (Subtype.mem _) b))
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ : ∃ K, C₁ ≤ K ∧ ∀ i ∈ S, C i ≤ K := ⟨C₁ + S.sup C, Nat.le_add_right _ _, fun i m =>
    (Finset.le_sup m).trans (Nat.le_add_left _ _)⟩
  have b := matrix_linear_le_lem_1134 (a (w * (2 * K)) (fun t => d (S.equivFin.symm t) * (2 * K - C (S.equivFin.symm t) + e).choose e) fun t => by
    have := (h _ (S.equivFin.symm t).2).2.2.2 (2 * K - C (S.equivFin.symm t))
    rwa [Nat.sub_add_cancel ((linear_recurrence_eq_lem_500 _ (Subtype.mem _)).trans (by omega))] at this)
    (matrix_linear_le_lem_828 (u _) subset_rfl (Set.iUnion_subset fun t => (h _ (Subtype.mem _)).2.1) le_rfl)
  rw [S.equivFin.symm.sum_comp fun i : S => d i * (2 * K - C i + e).choose e,
    Finset.sum_coe_sort S fun i => d i * (2 * K - C i + e).choose e] at b
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos K.succ_pos e)
  calc _ ≤ e.factorial * ∑ i ∈ S, d i * (2 * K - C i + e).choose e := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun i m => ?_
        rw [mul_left_comm, ← Nat.ascFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by have := linear_recurrence_eq_lem_500 i m; omega) _).trans (Nat.pow_succ_le_ascFactorial _ _))
    _ ≤ e.factorial * (δ₀ * ((2 * w + 1) * (K + 1)) ^ e) := Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by nlinarith) _)))
    _ = _ := by rw [mul_pow, Nat.succ_eq_add_one]; ring

theorem submodule_eq_lem_444 (cn : IsDiffAbsExistsPred) (ch : ComplexAnalyticNs6.IsDiffExistsPred10) (combinatoricsGraphDef_40 : NcardStruct4) (ad : IsSumExistsPred106) (dg : IsArtinGaloisExistsPred578) (ind : ComplexAnalyticStruct) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (al : ArtinGaloisStruct436) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992)
    (linear_recurrence_eq_lem_320 : MatrixLinearNs2372.F.PolynomialRingsNs1298) (p2 : MatrixLinearNs2372.F.BinaryPolynomial) : IsInjSumExistsPred10 := by
  refine fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), fun D w r z Δ N M m x δ nn E M0 val_iff_lem_160 h inj => ?_⟩
  classical
  obtain ⟨c, -⟩ := ch D
  have LinearRecurrenceNs110 := (dvd_mul_right 3 _).trans val_iff_lem_160
  obtain ⟨-, -, -, polynomial_rings_lt_lem_158, wd⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := poly_prop_of_coeff_lem_4 D M M0 LinearRecurrenceNs110
  obtain ⟨K, G⟩ := polynomial_rings_exists_lem_170 b
  have I := fun i j => det_card_eq_lem_12 ((h i).2 j).2.1.2.1.isUnit ((h i).2 j).1.1 ((h i).2 j).1.2
  choose A A' a1 a2 using fun i j => ((h i).2 j).2.1.2.2
  replace a1 : ∀ i j, matrixMatrixDef_208 _ (A i j) = N • δ i j := fun i j => (a1 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)
  replace a2 : ∀ i j, N • (δ i j)⁻¹ ∈ MatrixLinearNs2774 D.n := fun i j => ⟨_, (a2 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
  have l : ∀ i j, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, δ i j * submoduleDef_162 γ = submoduleDef_162 β * δ i j := fun i j γ g => by
    obtain ⟨S, s1, s2⟩ := val_exists_lem_92 (I i j) ⟨_, a1 i j⟩ (a2 i j) val_iff_lem_160 (core_arithmetic_mem_lem_1012 g)
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_le_lem_2804 (det_eq_lem_328 (det_eq_lem_328 (I i j) (core_arithmetic_mem_lem_410 g)) (det_eq_lem_346 (I i j))) s1 s2
    exact ⟨β, mvpoly_poly_eq_lem_1986, by rw [polynomial_rings_eq_lem_4406, nonsing_inv_mul_cancel_right _ _ (det_mem_lem_28 (I i j))]⟩
  have am := fun i => matrix_linear_iff_lem_670 (I i) (h i).1 fun j => ((h i).2 j).2.2
  have IsMatrixLinearLePred76 := fun i => matrix_linear_subset_lem_58 (I i) (l i) al linear_recurrence_eq_lem_320 p2 M0 LinearRecurrenceNs110 b (h i).1 fun j => ((h i).2 j).2.2
  have matrixLinearDef_510 := fun i => (al D M _ θ 𝒯 M0 LinearRecurrenceNs110 b _ _ (L.abelian_heights_eq_lem_404 (am i))).2
  obtain ⟨t1, t2⟩ := al D M _ θ 𝒯 M0 LinearRecurrenceNs110 b ⊤ D.y₀ ⟨CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩
  rw [show abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact polynomial_rings_mem_lem_224 g n.1)
    fun y n => artin_galois_mem_lem_1248 ⟨n, L.matrix_linear_mem_lem_2534⟩] at t1 t2
  have de : D.finrankDef_12 ⊤ D.y₀ = W.deriv_eq_zero_lem D := by rw [PolynomialRingsNs280.finrankDef_12, inf_eq_right.2 fun _ _ => L.matrix_linear_mem_lem_2534]; rfl
  have ncard_eq_lem_16 : ∀ i e, PolynomialRingsNs64 (norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M)) (⋃₀ {W | MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) W = e ∧ Maximal (fun W => MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 θ) W ∧ W ⊆ PolynomialRingsNs988 (δ i)) W})
      e (Δ * M ^ D.n ^ 2 * ((w + w) * w + 1) ^ D.finrankDef_12 ⊤ D.y₀ ^ 2) := fun i e => by
    obtain ⟨T, u, v⟩ := abs_exists_lem_494 (I i) (l i) cn c E LinearRecurrenceNs110
    rw [← v, ← t2]
    refine combinatoricsGraphDef_40 _ _ _ θ 𝒯 _ K G _ T _ w _ e t1 (fun k f a => by_contra fun n => ?_) u (by omega) polynomial_rings_lt_lem_158 fun y n => ?_
    · refine (E.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
      rw [t2, de]
      exact Nat.lt_succ_self _
    · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z y = 0 => (E.core_arithmetic_eq_zero_lem_48 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
      exact ⟨_, polynomial_rings_exists_lem_530 (core_arithmetic_le_lem_6248 LinearRecurrenceNs110) (E.polynomial_rings_iff_lem_218 a), a0⟩
  choose d C _ d1 d2 _ using fun i => matrix_linear_exists_lem_906 dg ind core_arithmetic_le_lem_6338 E ⟨M0, LinearRecurrenceNs110, le_rfl, core_arithmetic_le_lem_6248 LinearRecurrenceNs110⟩ (L.abelian_heights_eq_lem_404 (am i)) fun k =>
    matrix_linear_le_lem_828 (ncard_eq_lem_16 i _ k) subset_rfl (fun y n => ⟨_, ⟨matrixLinearDef_510 i, IsMatrixLinearLePred76 i⟩, artin_galois_mem_lem_1248 n⟩) le_rfl
  refine ⟨d, ?_, fun i => ⟨am i, d1 i⟩⟩
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + M + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : ∀ t, t < Y ^ t := fun t => Nat.lt_pow_self (by omega)
  have core_arithmetic_ne_zero_lem_70 : ∀ e e', e ≤ e' → M ^ e ≤ Y ^ e' := fun e e' v => (p1 M 1 e e' (by rw [pow_one]; omega) v).trans_eq (by rw [one_mul])
  rw [← hY, ← Finset.sum_fiberwise Finset.univ fun i => ((fun j a b => (A i j a b : ZMod M), ⟨D.finrankDef_12 (polynomialRingsDef_842 (δ i)) (x i),
    Nat.lt_succ_of_le (finrank_submodule_le_lem_26.trans nn)⟩) : (Fin s → Fin D.n → Fin D.n → ZMod M) × Fin (n + 1)), pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
  swap
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, pow_add]
    exact Nat.mul_le_mul (core_arithmetic_ne_zero_lem_70 _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul nn nn))) (p2 n)
  refine (Finset.eq_empty_or_nonempty _).elim (fun e => (congrArg (∑ i ∈ ·, d i) e).trans_le (Nat.zero_le _)) fun ⟨i₀, m₀⟩ => ?_
  obtain rfl := (Finset.mem_filter.1 m₀).2
  have matrixLinearDef_1552 : ∀ i i', (fun j a b => (A i j a b : ZMod M)) = (fun j a b => (A i' j a b : ZMod M)) → PolynomialRingsNs988 (δ i') ⊆ PolynomialRingsNs988 (δ i) :=
    fun i i' e => ideal_subset_lem_2 fun j => by
      obtain ⟨S, s1, s2⟩ := core_arithmetic_iff_lem_728.1 (MatrixLinearNs806.core_arithmetic_eq_lem_21510 val_iff_lem_160 (matrix_norm_iff_of_prime_lem.2 (congrFun e j)))
      have c' : δ i j = δ i' j + (3 * N) • S := matrix_linear_eq_lem_11028 ((h i).2 j).2.1.1 (by
        rw [← a1, s2, a1, smul_add, smul_smul]; congr 2; ring)
      obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_le_lem_2804 (M := 3) (det_eq_lem_328 (I i j) (det_eq_lem_346 (I i' j))) (mul_mem s1 (a2 i' j)) (by
        rw [c', add_mul, mul_nonsing_inv _ (det_mem_lem_28 (I i' j)), smul_mul_assoc, mul_smul_comm, smul_smul])
      exact ⟨β, mvpoly_poly_eq_lem_1986, by rw [polynomial_rings_eq_lem_4406, nonsing_inv_mul_cancel_right _ _ (det_mem_lem_28 (I i' j))]⟩
  have k : ∀ i, _ → D.finrankDef_12 (polynomialRingsDef_842 (δ i)) (x i) = D.finrankDef_12 (polynomialRingsDef_842 (δ i₀)) (x i₀) ∧ PolynomialRingsNs988 (δ i) = PolynomialRingsNs988 (δ i₀) := fun i (u : _ = _ ∧ _) =>
    ⟨u.2, (matrixLinearDef_1552 _ _ u.1.symm).antisymm (matrixLinearDef_1552 _ _ u.1)⟩
  refine (combinatorics_graph_eq_lem_20 (w := w) (C := C) ad G _ (fun i u => ?_) (ncard_eq_lem_16 i₀ (D.finrankDef_12 (polynomialRingsDef_842 (δ i₀)) (x i₀)))
    (W := fun i => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef (polynomialRingsDef_842 (δ i)) (x i)))).trans ?_
  · obtain ⟨e1, e2⟩ := k i ((Prod.ext_iff.1 (Finset.mem_filter.1 u).2).imp_right (congrArg Fin.val))
    refine ⟨(IsMatrixLinearLePred76 i).1.1, Set.subset_sUnion_of_mem ⟨(matrixLinearDef_510 i).trans e1, e2 ▸ IsMatrixLinearLePred76 i⟩, fun j v le => inj (le.antisymm ((IsMatrixLinearLePred76 i).2
      ⟨(IsMatrixLinearLePred76 j).1.1, (IsMatrixLinearLePred76 j).1.2.trans ((k j ((Prod.ext_iff.1 (Finset.mem_filter.1 v).2).imp_right
        (congrArg Fin.val))).2.trans e2.symm).le⟩ le)), fun t => ?_⟩
    rw [← e1]
    exact (d2 i t).imp fun f a => ⟨a.1, fun t b => a.2 t fun y n => b y (artin_galois_mem_lem_1248 n)⟩
  · have h_step_hyp_28614 : w + 2 ≤ Y := by omega
    have q := fun t => Nat.pow_le_pow_left h_step_hyp_28614 t
    rw [pow_add, pow_add, pow_add,  pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.factorial_le (finrank_submodule_le_lem_26.trans nn)).trans (p2 _).le)
      (p1 _ 2 _ _ (le_trans (by     nlinarith) (q 2)) (finrank_submodule_le_lem_26.trans nn))) (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (core_arithmetic_ne_zero_lem_70 _ _ (Nat.pow_le_pow_left nn 2))) (p1 _ 3 _ _ (le_trans (by nlinarith [Nat.zero_le (w ^ 3)]) (q 3))
          (Nat.pow_le_pow_left      (finrank_submodule_le_lem_26.trans nn) 2)))

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1828
