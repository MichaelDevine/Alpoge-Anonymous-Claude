import Proofs.CoreArithmetic.MatrixLinearNs2372AbsLtPred14
import Proofs.ComplexAnalytic.ComplexAnalyticAnalysisNAnalysisComplexAnalyticEq
import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.SchemeSetting
open Arithmetic2.AbelianHeights Matrix Complex MvPolynomial

variable {g : ℕ}

theorem artin_galois_eq_lem_10166 (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, mul_add, exp_add]; rfl

theorem artin_galois_ne_zero_lem_124 (n : ℤ) : ex n = 1 := by rw [ex, exp_eq_one_iff]; exact ⟨n, by ring⟩

theorem torus_fourier_ne_zero_lem_4 (a : ℂ) : ex a ≠ 0 := exp_ne_zero _

theorem polynomial_rings_eq_lem_1718 (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← exp_int_mul]; congr 1; ring

theorem sum_eq_lem_1106 {M : ℕ} (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℚ) (c : CoreArithmeticNs3768 g M) (p q : Fin g → ℤ)
    (ha : ∀ j, -(y (.inr j) : ℂ) = ((c.1 j : ℕ) : ℂ) / M + p j)
    (hb : ∀ j, (y (.inl j) : ℂ) = ((c.2 j : ℕ) : ℂ) / M + q j) :
    mvpolyPolyDef_720 τ y = ex (∑ j, ((y (.inr j) : ℂ) * (y (.inl j) : ℂ) / 2 + ((c.1 j : ℕ) : ℂ) / M * q j)) *
      matrixDef_668 M τ c := by
  rw [mvpolyPolyDef_720, matrixDef_668, matrixDef_362, ← tsum_mul_left, ← (Equiv.addRight p).tsum_eq
    (fun n : Fin g → ℤ => ex _ * _)]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) =
      fun j => (((Equiv.addRight p n) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    ext j
    rw [ha j]; simp only [Equiv.coe_addRight, Pi.add_apply]; push_cast; ring
  simp only []
  rw [← hu, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (n j + p j) * q j, ?_⟩
  have e1 : ((fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ fun j => (y (.inl j) : ℂ)) -
      ((fun j => -(y (.inr j) : ℂ)) ⬝ᵥ fun j => (y (.inl j) : ℂ)) / 2 =
      ∑ j, ((y (.inr j) : ℂ) * (y (.inl j) : ℂ) / 2 + ((c.1 j : ℕ) : ℂ) / M * q j) +
      ((fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) +
      ∑ j, ((n j : ℂ) + p j) * q j := by
    simp only [dotProduct, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Pi.zero_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination ((n j : ℂ) - (y (.inr j) : ℂ)) * hb j + (q j : ℂ) * ha j
  push_cast
  linear_combination (2 * Real.pi * I) * e1

section Level
variable {M : ℕ} [NeZero M]

def complex_analytic_eq_lem_4 : MatrixLinearNs1568 g M ≃ CoreArithmeticNs3768 g M where
  toFun c := (fun j => -c (.inr j), fun j => c (.inl j))
  invFun c := Sum.elim c.2 fun j => -c.1 j
  left_inv c := by ext (j | j) <;> simp
  right_inv c := by ext j <;> simp

def artinGaloisDef_26 (c : MatrixLinearNs1568 g M) : ℂ := ex ((∑ j, (c (.inr j) : ℕ) * (c (.inl j) : ℕ) : ℕ) / (2 * M ^ 2))

omit [NeZero M] in
theorem artin_galois_ne_zero_lem_426 (c : MatrixLinearNs1568 g M) : artinGaloisDef_26 c ≠ 0 := torus_fourier_ne_zero_lem_4 _

theorem polynomial_rings_ne_zero_lem_82 (c : MatrixLinearNs1568 g M) : artinGaloisDef_26 c ^ (8 * M ^ 2) = 1 := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [artinGaloisDef_26, ← zpow_natCast, ← polynomial_rings_eq_lem_1718, ← artin_galois_ne_zero_lem_124 (4 * (∑ j, (c (.inr j) : ℕ) * (c (.inl j) : ℕ) : ℕ))]
  congr 1
  generalize (∑ j, (c (.inr j) : ℕ) * (c (.inl j) : ℕ) : ℕ) = S
  push_cast; field_simp; ring

theorem norm_eq_lem_322 (c : MatrixLinearNs1568 g M) : ‖artinGaloisDef_26 c‖ = 1 :=
  norm_eq_one_of_pow_eq_one (polynomial_rings_ne_zero_lem_82 c) (by have := NeZero.ne M; positivity)

theorem polynomial_rings_eq_zero_lem_484 (a : Fin M) : ((a : ℕ) = 0 ∧ ((-a : Fin M) : ℕ) = 0) ∨ ((-a : Fin M) : ℕ) + a = M := by
  have h : ((-a : Fin M) : ℕ) = (M - a) % M := Fin.val_neg' a
  have := a.2
  rcases Nat.eq_zero_or_pos (a : ℕ) with h0 | h0
  · left; rw [h, h0]; simp
  · right; rw [h, Nat.mod_eq_of_lt (by omega)]; omega

theorem core_arithmetic_eq_lem_6676 (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = artinGaloisDef_26 c * matrixDef_668 M τ (complex_analytic_eq_lem_4 c) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [matrix_linear_eq_zero_of_mvpoly_poly_lem_124, sum_eq_lem_1106 τ _ (complex_analytic_eq_lem_4 c) (fun j => if (c (.inr j) : ℕ) = 0 then 0 else -1) 0]
  · congr 2
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
    field_simp
  · intro j
    show _ = (((-c (.inr j) : Fin M) : ℕ) : ℂ) / M + _
    rcases polynomial_rings_eq_zero_lem_484 (c (.inr j)) with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · have h0 : (c (.inr j) : ℕ) ≠ 0 := fun h0 => by have := (-c (.inr j)).2; omega
      have h' : (((-c (.inr j) : Fin M) : ℕ) : ℂ) + (c (.inr j) : ℕ) = M := by exact_mod_cast h
      rw [if_neg h0]
      push_cast; field_simp
      linear_combination -h'
  · intro j
    show _ = ((c (.inl j) : ℕ) : ℂ) / M + _
    simp

theorem polynomial_rings_dvd_lem_16 (a : Fin M) (h : M ∣ 4 * (a : ℕ)) :
    M ∣ 4 * ((-a : Fin M) : ℕ) ∧ 4 * ((-a : Fin M) : ℕ) / M % 2 = 4 * (a : ℕ) / M % 2 := by
  have hM := Nat.pos_of_ne_zero (NeZero.ne M)
  rcases polynomial_rings_eq_zero_lem_484 a with ⟨h1, h2⟩ | h1
  · simp [h1, h2]
  · obtain ⟨t, ht⟩ := h
    have matrix_linear_prop_lem_1010 : t < 4 := by
      have := a.2
      by_contra hc
      have : M * 4 ≤ M * t := Nat.mul_le_mul_left _ (by omega)
      omega
    have e : 4 * ((-a : Fin M) : ℕ) = M * (4 - t) := by
      rw [Nat.mul_sub]; omega
    rw [e, ht, Nat.mul_div_cancel_left _ hM, Nat.mul_div_cancel_left _ hM]
    exact ⟨⟨_, rfl⟩, by omega⟩

theorem polynomial_rings_iff_lem_462 {α α' β β' : Type} (e : α ≃ α') (w : β ≃ β') {f : α → β} {f' : α' → β'} {T : Set α}
    {S : Set β} {S' : Set β'} (h : ∀ c ∈ T, f' (e c) = w (f c)) (hS : ∀ x, w x ∈ S' ↔ x ∈ S) :
    Set.BijOn f T S ↔ Set.BijOn f' (e '' T) S' := by
  constructor
  · rintro ⟨m, i, s⟩
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      rw [h c hc, hS]; exact m hc
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hcd
      rw [h c hc, h d hd] at hcd
      rw [i hc hd (w.injective hcd)]
    · obtain ⟨c, hc, e1⟩ := s ((hS (w.symm y)).1 (by simpa using hy))
      exact ⟨e c, ⟨c, hc, rfl⟩, by rw [h c hc, e1, w.apply_symm_apply]⟩
  · rintro ⟨m, i, s⟩
    refine ⟨fun c hc => ?_, fun c hc d hd hcd => ?_, fun y hy => ?_⟩
    · rw [← hS, ← h c hc]; exact m ⟨c, hc, rfl⟩
    · exact e.injective (i ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩ (by rw [h c hc, h d hd, hcd]))
    · obtain ⟨_, ⟨c, hc, rfl⟩, e1⟩ := s ((hS y).2 hy)
      exact ⟨c, hc, w.injective (by rw [← h c hc, e1])⟩

theorem polynomial_rings_iff_lem_240 (T : Finset (MatrixLinearNs1568 g M)) : IsAbsLtPred14 T ↔ IsMvpolyPolyAbsLtPred M (T.map complex_analytic_eq_lem_4.toEmbedding) := by
  have hq : (∀ c ∈ T, ∀ i, M ∣ 4 * (c i : ℕ)) ↔ ∀ c ∈ T.map complex_analytic_eq_lem_4.toEmbedding, IsPolynomialRingsDvdPred2 M c := by
    rw [Finset.forall_mem_map]
    refine forall₂_congr fun c _ => ⟨fun h j => ⟨(polynomial_rings_dvd_lem_16 _ (h _)).1, h _⟩, fun h i => ?_⟩
    rcases i with j | j
    · exact (h j).2
    · have := (polynomial_rings_dvd_lem_16 _ (h j).1).1
      rwa [show -(complex_analytic_eq_lem_4.toEmbedding c).1 j = c (.inr j) from neg_neg _] at this
  rw [IsAbsLtPred14, IsMvpolyPolyAbsLtPred, ← hq]
  refine and_congr_right fun h => ?_
  rw [Finset.coe_map]
  refine polynomial_rings_iff_lem_462 complex_analytic_eq_lem_4 ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodComm _ _)) (fun c hc => ?_)
    fun x => ⟨fun hx i => ?_, fun hx j => ⟨hx (.inr j), hx (.inl j)⟩⟩
  · exact Prod.ext (funext fun j => (polynomial_rings_dvd_lem_16 _ (h c hc (.inr j))).2) rfl
  · rcases i with j | j
    · exact (hx j).2
    · exact (hx j).1

theorem polynomial_rings_eq_lem_4738 (T : Finset (CoreArithmeticNs3768 g M)) (h : IsMvpolyPolyAbsLtPred M T) :
    IsAbsLtPred14 (T.map complex_analytic_eq_lem_4.symm.toEmbedding) ∧ (T.map complex_analytic_eq_lem_4.symm.toEmbedding).map complex_analytic_eq_lem_4.toEmbedding = T := by
  have e : (T.map (complex_analytic_eq_lem_4 (g := g)).symm.toEmbedding).map complex_analytic_eq_lem_4.toEmbedding = T := by ext c; simp
  exact ⟨(polynomial_rings_iff_lem_240 _).2 (by rwa [e]), e⟩

omit [NeZero M] in
theorem card_eq_lem_270 {T : Finset (MatrixLinearNs1568 g M)} (h : IsAbsLtPred14 T) : T.card = 4 ^ g := by
  have h2 := h.2
  have e : {e : artinGaloisDef_1040 g → ℕ | ∀ i, e i < 2} = ↑(Fintype.piFinset fun _ : artinGaloisDef_1040 g => Finset.range 2) := by
    ext x; simp
  rw [e] at h2
  rw [Finset.card_nbij _ h2.1 h2.2.1 h2.2.2, Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  rw [pow_add, ← mul_pow]; rfl

def toCoreArithmeticNs812 : (MatrixLinearNs1568 g M → ℂ) →ₗ[ℂ] CoreArithmeticNs3768 g M → ℂ :=
  LinearMap.pi fun c => (artinGaloisDef_26 (complex_analytic_eq_lem_4.symm c))⁻¹ • LinearMap.proj (complex_analytic_eq_lem_4.symm c)

theorem polynomial_rings_eq_lem_3766 (x : MatrixLinearNs1568 g M → ℂ) (i : MatrixLinearNs1568 g M) : artinGaloisDef_26 i * toCoreArithmeticNs812 x (complex_analytic_eq_lem_4 i) = x i := by
  simp [toCoreArithmeticNs812, artin_galois_ne_zero_lem_426]

theorem polynomial_rings_eq_lem_3780 (τ : ArtinGaloisNs1088 g) : toCoreArithmeticNs812 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) = matrixDef_668 M τ := by
  ext c
  obtain ⟨i, rfl⟩ := complex_analytic_eq_lem_4.surjective c
  exact mul_left_cancel₀ (artin_galois_ne_zero_lem_426 i) (by rw [polynomial_rings_eq_lem_3766, core_arithmetic_eq_lem_6676])

theorem inj_prod_mem_lem : Function.Injective (toCoreArithmeticNs812 : (MatrixLinearNs1568 g M → ℂ) → _) := fun x y h =>
  funext fun i => by rw [← polynomial_rings_eq_lem_3766 x, ← polynomial_rings_eq_lem_3766 y, h]

theorem prod_eq (x : MatrixLinearNs1568 g M → ℂ) (T : Finset (MatrixLinearNs1568 g M)) :
    ∏ i ∈ T, x i = (∏ i ∈ T, artinGaloisDef_26 i) * eval (toCoreArithmeticNs812 x) (mvpolyPolyProdDef_52 (T.map complex_analytic_eq_lem_4.toEmbedding)) := by
  rw [mvpolyPolyProdDef_52, map_prod, Finset.prod_map, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [eval_X]; exact (polynomial_rings_eq_lem_3766 x i).symm

theorem polynomial_rings_ne_zero_lem_164 (τ τ' : ArtinGaloisNs1088 g) : ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ') ↔
    ∃ κ : ℂ, κ ≠ 0 ∧ matrixDef_668 M τ' = κ • matrixDef_668 M τ := by
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [← polynomial_rings_eq_lem_3780, ← polynomial_rings_eq_lem_3780, ← map_smul, inj_prod_mem_lem.eq_iff]

end Level

theorem coeff_eq_of_mvpoly_poly_lem_320 {ι : Type} (P : MvPolynomial ι ℂ) (v : ι → ℂ) (h : ∀ s : ℂ, eval (s • v) P = 0) (k : ℕ) :
    eval v (homogeneousComponent k P) = 0 := by
  by_cases hk : P.totalDegree < k
  · rw [homogeneousComponent_eq_zero _ _ hk, map_zero]
  have hq : (∑ j ∈ Finset.range (P.totalDegree + 1),
      Polynomial.monomial j (eval v (homogeneousComponent j P))) = 0 := by
    refine Polynomial.funext fun s => ?_
    rw [Polynomial.eval_zero, ← h s, Polynomial.eval_finset_sum]
    conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_monomial, ComplexAnalyticAnalysisNs.complex_analytic_eq_of_mvpoly_poly_lem_38 (homogeneousComponent_isHomogeneous j P), mul_comm]
  have := congrArg (fun q => Polynomial.coeff q k) hq
  simpa [Polynomial.coeff_monomial, Nat.lt_succ_iff, not_lt.1 hk] using this

end MatrixLinearNs2372.SchemeSetting
