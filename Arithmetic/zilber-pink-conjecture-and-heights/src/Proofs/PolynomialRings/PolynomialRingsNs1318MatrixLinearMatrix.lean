import Proofs.PolynomialRings.PolynomialRingsNs1318LinearRecurrenceLe
import Proofs.PolynomialRings.PolynomialRingsNs1318ArtinGaloisNs3002

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
open PureShimura PureShimuraBounds.K Matrix MvPolynomial Filter Topology PolynomialRingsNs1568.K
open W (deriv_eq_zero_lem coreArithmeticDef_224)
open PolynomialRingsNs882 (hom)
variable {D : PolynomialRingsNs280} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ} {y₀ : IsPolynomialRingsEqPred490 D.n ℝ}
  {η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {𝒞 : IsPolynomialRingsEqPred490 D.n ℝ → Prop}
theorem matrix_linear_prop_of_matrix_lem (c : MatrixLinearNs1998 D β cd) (it : MatrixLinearNs826.IsDiffAnalyticSubmoduleNeZeroPred) (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (z : ContainsSpecialLinear Z) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (ConvexMeasureNs1494 : AbelianHeightsNs16.ConvexMeasureNs1494 D M η w) {α q δ} {k : ℂ} {j : ℕ}
    (h : ArtinGaloisNs3002 β α q δ) (q0 : 0 < q) (linear_recurrence_eq_lem_476 : k ≠ 0) (c₀ : 𝒞 y₀) (fx : coreArithmeticDef_224 α y₀ = y₀) (li : ∀ u a, MatrixLinearNs826.IsMatrixLinearEventuallyPred26 D u y₀ → u y₀ ≠ 0 →
      (∀ᶠ x in 𝓝[D.X] y₀, u (coreArithmeticDef_224 α x) = a * u x) → ∀ᶠ x in 𝓝[D.X] y₀, u x = u y₀) (I₀ : Fin (deriv_eq_zero_lem D + 1) → Fin r)
    (n₀ : W.deriv_dvd_lem D β (fun x => η x ∘ I₀) y₀ ≠ 0) (hd : d₀ = (deriv_eq_zero_lem D + 1) * (Δ * (w * (deriv_eq_zero_lem D + 1) + 1) ^ deriv_eq_zero_lem D + 1)) (hj : j = w * (deriv_eq_zero_lem D + 1) + 1)
    (l : deriv_eq_zero_lem D + 1 + 1 ≤ Z ∧ d₀ ≤ Z ∧ w ≤ Z) (l' : r ≤ Z ∧ j ≤ Z ∧ r ^ (deriv_eq_zero_lem D + 1) ≤ Z)
    (dim : ∀ k n (f : _ → Fin n → ℂ), (∀ i, D.ArtinGaloisNs1316 (M * q) k (f · i)) → MatrixLinearNs1928 D f → n ≤ Δ * (k + 1) ^ deriv_eq_zero_lem D)
    (s : ∀ k ≤ (r + r) * (w * d₀) + (w * j + w * j), ∀ u, D.ArtinGaloisNs1316 (M * q) k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ (∀ i, PolynomialRingsNs410 Z (t * η y i)) ∧ ∀ i, PolynomialRingsNs410 Z (t * (k * (δ y ^ w * η (coreArithmeticDef_224 α y) i)))) :
    CoreArithmeticNs1462 D (PolynomialRingsNs410 (A 11 Z)) j η fun y I => W.deriv_dvd_lem D β (fun x => η x ∘ I) y ^ w := by
  obtain ⟨η', e'⟩ : ∃ η' : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ, ∀ y, η' y = fun i => k * δ y ^ w * η (coreArithmeticDef_224 α y) i := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (Fin (deriv_eq_zero_lem D + 1) → Fin r) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, ∀ I y, N I y = W.deriv_dvd_lem D β (fun x => η x ∘ I) y ^ w := ⟨_, fun _ _ => rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ, ∀ y, N' y = W.deriv_dvd_lem D β (fun x => η' x ∘ I₀) y ^ w := ⟨_, fun _ => rfl⟩
  have linear_recurrence_eq_lem_96 := polynomial_rings_le_lem_340 ConvexMeasureNs1494
  have f1 : ∀ i, D.ArtinGaloisNs1316 (M * q) w (η · i) := fun i => witt_subspace_eq_lem_1516 (linear_recurrence_eq_lem_96 i) (dvd_mul_right M q)
  have f2 : ∀ i, D.ArtinGaloisNs1316 (M * q) w (η' · i) := fun i => witt_subspace_eq_lem_792 (sum_mem_lem_1720 k (h.polynomial_rings_iff_lem_218 M w _ (linear_recurrence_eq_lem_96 i))) fun y _ => (congrFun (e' y) i).trans (mul_assoc _ _ _)
  have linear_recurrence_eq_lem_228 : ∀ I, D.ArtinGaloisNs1316 M (w * j) (N I) := fun I => witt_subspace_eq_lem_792 (hj ▸ mvpoly_poly_weighted_homog_eq_lem_16 (pr D M w r η β I M0 LinearRecurrenceNs110 linear_recurrence_eq_lem_96 c.bs).1 w) fun y _ => hN I y
  have linear_recurrence_eq_lem_836 : D.ArtinGaloisNs1316 (M * q) (w * j) N' :=
    witt_subspace_eq_lem_792 (hj ▸ mvpoly_poly_weighted_homog_eq_lem_16 (pr D _ w r η' β I₀ (mul_pos M0 q0) (LinearRecurrenceNs110.mul_right q) f2 c.bs).1 w) fun y _ => hN' y
  have linear_recurrence_eq_lem_360 := fun I => witt_subspace_eq_lem_1516 (linear_recurrence_eq_lem_228 I) (dvd_mul_right M q)
  have n1 : N I₀ y₀ ≠ 0 := (hN _ _).trans_ne (pow_ne_zero w n₀)
  have m₀ := (v _ c₀).1
  have law : ∀ y ∈ D.X, k * N' y = (k * δ y ^ w) ^ j * N I₀ (coreArithmeticDef_224 α y) := fun y m => by
    have := c.matrix_det_card_eq_lem_2 (g := fun x => k * δ x ^ w) (s := fun x => η (coreArithmeticDef_224 α x) ∘ I₀) (fun i => h.ne.2.2 _ (linear_recurrence_eq_lem_96 _).1.1)
      ((submoduleMatrixDef D).smul_mem (pow_mem h.ne.2.1 w) k) m
    rw [h.wr (fun x => η x ∘ I₀) (fun i => (linear_recurrence_eq_lem_96 _).1.1) y m] at this
    rw [hN, hN', show (fun x => η' x ∘ I₀) = fun x i => k * δ x ^ w * (η (coreArithmeticDef_224 α x) ∘ I₀) i from funext fun x => by rw [e']; rfl, this, hj]
    ring
  have e1 : ∀ {P : MvPolynomial (Fin r) ℂ}, P.IsHomogeneous j → ∀ y, eval (η' y) P = (k * δ y ^ w) ^ j * eval (η (coreArithmeticDef_224 α y)) P :=
    fun p y => by rw [e', hom p]
  choose! t t0 t1 t2 using fun y h => (v y h).2
  replace t2 : ∀ y, 𝒞 y → ∀ i, PolynomialRingsNs410 Z (t y * η' y i) := fun y h i => by
    rw [show η' y i = _ from (congrFun (e' y) i).trans (mul_assoc _ _ _)]; exact t2 y h i
  obtain ⟨g, matrixLinearDef_936, G, g1, ⟨x₁, x1, core_arithmetic_le_lem_5742⟩, g2⟩ := linear_recurrence_le_lem c z (V := fun x => Sum.elim (η x) (η' x)) (Sum.rec f1 f2) (.inl ∘ I₀) m₀ n₀ hd l dim
    (fun k a => s k ((a.trans (Nat.le_mul_of_pos_left _ (Nat.add_pos_left (I₀ 0).pos r))).trans (Nat.le_add_right _ _)))
    fun y h => ⟨(v y h).1, t y, t0 y h, Sum.rec (t1 y h) (t2 y h)⟩
  rw [Fintype.card_sum, Fintype.card_fin] at matrixLinearDef_936
  have kl : ∀ H, D.ArtinGaloisNs1316 (M * q) (w * j + w * j) H → (∀ y, 𝒞 y → G y ≠ 0 → H y = 0) → ∀ y ∈ D.X, H y = 0 := fun H a b =>
    (c.schemes_curves_eq_zero_of_diff_on_diff_lem g1.1.1 a.1.1 (s _ (Nat.add_le_add_right matrixLinearDef_936 _) _ (witt_subspace_eq_lem_688 g1 a) fun y m =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 (b y m)))).resolve_left fun u => core_arithmetic_le_lem_5742 (u x₁ x1)
  obtain ⟨a, b, a1, a2, a3, polynomial_rings_le_lem_1128⟩ : ∃ a b : {y // 𝒞 y} → Option (Fin (deriv_eq_zero_lem D + 1) → Fin r) → ℂ, (∀ y o, PolynomialRingsNs410 (A 7 Z) (a y o) ∧ PolynomialRingsNs410 (A 7 Z) (b y o)) ∧
      (∀ y I, b y (some I) * N I y = a y (some I) * N I₀ y) ∧ (∀ y, b y none * N' y = a y none * N I₀ y) ∧ ∀ y o, G y.1 ≠ 0 → b y o ≠ 0 := by
    choose a b a1 a2 a3 using fun (y : {y // 𝒞 y}) (o : Option (Fin (deriv_eq_zero_lem D + 1) → Fin r)) => g2 y y.2 (o.elim (.inr ∘ I₀) (.inl ∘ ·))
    exact ⟨a, b, a1, fun y I => by rw [hN, hN]; exact a2 y (some I), fun y => by rw [hN, hN']; exact a2 y none, a3⟩
  choose P p1 p2 using fun I => (ConvexMeasureNs1494.2 j _).1 (linear_recurrence_eq_lem_228 I)
  have core_arithmetic_le_lem_1406 := PolynomialRingsNs1402.matrix_linear_le_lem_576 7 Z
  obtain ⟨Q, ρ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_458 (Z := A 7 Z) ((coreArithmeticDef_2880 z).abs_lt_lem_418 7) ⟨(Fintype.card_fin r).trans_le (l'.1.trans core_arithmetic_le_lem_1406), l'.2.1.trans core_arithmetic_le_lem_1406,
    by simpa using l'.2.2.trans core_arithmetic_le_lem_1406⟩ (x := fun (y : {y // 𝒞 y}) i => t y * η y i) (x' := fun y i => t y * η' y i) (a := a) (b := b)
    (fun y => ⟨fun i => ⟨matrix_linear_le_lem_554 (t1 y y.2 i) core_arithmetic_le_lem_1406, matrix_linear_le_lem_554 (t2 y y.2 i) core_arithmetic_le_lem_1406⟩, a1 y⟩) ⟨y₀, c₀⟩ I₀ (fun _ _ => Iff.rfl) p1 (ρ := k) ⟨fun y I => by
      rw [hom (p1 _), hom (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ y (v y y.2).1]
      linear_combination t y ^ j * a2 y I, fun y => by
      rw [hom (p1 _), hom (p1 _), e1 (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ _ (h.ne.1 y (v y y.2).1).2, ← law y (v y y.2).1]
      linear_combination t y ^ j * k * a3 y, by
      rw [hom (p1 _), ← p2 _ y₀ m₀]
      exact mul_ne_zero (pow_ne_zero _ (t0 _ c₀)) n1⟩
  simp only [hom (witt_subspace_eq_lem_336 _).1] at core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208
  have linear_recurrence_iff_lem_14 := fun I => polynomial_rings_eq_of_mvpoly_poly_lem_42 f1 (witt_subspace_eq_lem_336 I).1
  have core_arithmetic_le_lem_4728 := fun I => kl _ (core_arithmetic_le_lem_4718 (witt_subspace_eq_lem_688 (linear_recurrence_iff_lem_14 I) (linear_recurrence_eq_lem_360 I₀)) (witt_subspace_eq_lem_688 (linear_recurrence_eq_lem_360 I) (linear_recurrence_iff_lem_14 I₀))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (polynomial_rings_le_lem_1128 ⟨y, m⟩ (some I) u)) (by
      linear_combination N I₀ y * core_arithmetic_exists_lem_182 ⟨y, m⟩ I - t y ^ j * eval (η y) (Q I₀) * a2 ⟨y, m⟩ I)
  have core_arithmetic_le_lem_2850 := kl _ (core_arithmetic_le_lem_4718 (witt_subspace_eq_lem_688 (polynomial_rings_eq_of_mvpoly_poly_lem_42 f2 (witt_subspace_eq_lem_336 I₀).1) (linear_recurrence_eq_lem_360 I₀)) (sum_mem_lem_1720 ρ (witt_subspace_eq_lem_688 linear_recurrence_eq_lem_836 (linear_recurrence_iff_lem_14 I₀)))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (polynomial_rings_le_lem_1128 ⟨y, m⟩ none u)) (by
      linear_combination N I₀ y * matrix_linear_ne_zero_lem_334 ⟨y, m⟩ - ρ * t y ^ j * eval (η y) (Q I₀) * a3 ⟨y, m⟩)
  have polynomial_rings_not_lem_24 := right_ne_zero_of_mul core_arithmetic_exists_lem_1208
  have core_arithmetic_le_lem_3670 := convex_measure_eq_lem_4656 c it h m₀ fx li (linear_recurrence_iff_lem_14 I₀).1.1 (linear_recurrence_eq_lem_228 I₀).1.1 polynomial_rings_not_lem_24 n1 (ρ := ρ * k⁻¹) fun y m =>
    mul_left_cancel₀ (pow_ne_zero j (mul_ne_zero linear_recurrence_eq_lem_476 (pow_ne_zero w (h.ne.1 y m).1))) (by
      have := core_arithmetic_le_lem_2850 y m
      simp only [e1 (witt_subspace_eq_lem_336 _).1] at this
      linear_combination this + ρ * k⁻¹ * eval (η y) (Q I₀) * law y m - ρ * N' y * eval (η y) (Q I₀) * inv_mul_cancel₀ linear_recurrence_eq_lem_476)
  have convexMeasureDef_106 := div_ne_zero polynomial_rings_not_lem_24 n1
  refine ⟨_, Q, inv_ne_zero convexMeasureDef_106, fun I => ⟨(witt_subspace_eq_lem_336 I).1, mono_eq_lem_66 4 7 Z ▸ (witt_subspace_eq_lem_336 I).2.2, fun y m => (hN I y).symm.trans ((eq_inv_mul_iff_mul_eq₀ convexMeasureDef_106).2
    (sub_eq_zero.1 ((c.schemes_curves_eq_zero_of_diff_on_diff_lem (linear_recurrence_eq_lem_228 I₀).1.1 (core_arithmetic_le_lem_4718 (sum_mem_lem_1720 _ (linear_recurrence_eq_lem_360 I)) (linear_recurrence_iff_lem_14 I)).1.1 fun x m => ?_).resolve_left (fun u => n1 (u _ m₀)) y m)))⟩⟩
  linear_combination -core_arithmetic_le_lem_4728 I x m - N I x * core_arithmetic_le_lem_3670 x m
end PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
