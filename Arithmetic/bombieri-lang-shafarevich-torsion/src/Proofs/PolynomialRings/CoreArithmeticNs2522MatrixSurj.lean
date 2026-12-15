import Proofs.PolynomialRings.CoreArithmeticNs2522CoreArithmeticNs2912

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : PolynomialRingsNs254 g q m C Γ} {Y' : PolynomialRingsNs254 g q m' C' Γ}

noncomputable def CombinatoricsGraphNs30.matrixSurjDef {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (q₀ : q ≠ 0) (j : V (Fin g) →+ C)
    (combinatorics_graph_eq_lem_462 : Function.Surjective j) (integral : ∀ a, j a = 0 → ∃ l, a = polynomial_rings_ne_zero_of_matrix_abs_lem l) (exponent : ∀ l, j (q • polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0) :
    CombinatoricsGraphNs30 g q C ⊥ where
  Ω := Ω
  map := j
  action := 1
  absDef_314 := h
  ne_zero := q₀
  surjective := combinatorics_graph_eq_lem_462
  integral := integral
  exponent := exponent
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨CoreArithmeticNs1748 Ω, h.artin_galois_prop_lem_1672, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨?_, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    · obtain ⟨l, rfl⟩ := integral l hl
      rw [show 16 • polynomial_rings_ne_zero_of_matrix_abs_lem l = polynomial_rings_ne_zero_of_matrix_abs_lem (16 • l) from (map_nsmul (IsMatrixLinearNeZeroPred10 g) 16 l).symm]
      refine (h.complex_analytic_eq_lem_544 _).trans ?_
      rw [Even.neg_one_zpow, one_smul]
      rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
      exact Even.mul_right (by decide) _
    · rfl

theorem polynomial_rings_iff_lem_424 {R ι : Type} [Field R] {x y : ι → R} (h : y ≠ 0) :
    (∃ c, ∀ i, x i = c * y i) ↔ ∀ i j, x i * y j = x j * y i := by
  refine ⟨fun ⟨c, hc⟩ i j => by rw [hc, hc, mul_right_comm], fun k => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨x j / y j, fun i => by rw [div_mul_eq_mul_div, ← k, mul_div_cancel_right₀ _ hj]⟩

theorem mvpoly_poly_eq_lem_336 {ι : Type} {Q : MvPolynomial ι ℂ} (h : Q.IsHomogeneous d) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) Q = c ^ d * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∑ v ∈ s.support, s v = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem mvpoly_poly_sum_eq_lem_46 (w : (Fin d → Fin m) → ℂ) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d ∧
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) :=
  ⟨∑ μ, MvPolynomial.C (w μ) * ∏ t, X (μ t), IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _, fun x => by simp⟩

theorem ArtinGaloisNs3196 {Q : MvPolynomial (Fin m) ℂ} (h : Q.IsHomogeneous d) : ∃ w : (Fin d → Fin m) → ℂ,
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) := by
  obtain ⟨w, rfl⟩ := MatrixLinearNs122.sum_prod_eq_of_mvpoly_poly_lem_2 _ Q h
  exact ⟨w, fun x => by simp⟩

theorem polynomial_rings_ne_zero_lem_168 (k₀ : k ≠ 0) : artinGaloisDef_112 g k ≠ 0 := by
  unfold artinGaloisDef_112 wittSubspaceDef_174
  positivity

namespace PolynomialRingsNs254

theorem polynomial_rings_ne_zero_lem_448 (a : V (Fin g)) : Y.mvpolyPolyDef_1202 a ≠ 0 := by
  obtain ⟨f, Λ, h⟩ := Y.matrix_linear_eq_of_submodule_lem_32.matrix_linear_exists_lem_94
  obtain ⟨c, -, hc⟩ := h.value a
  exact right_ne_zero_of_smul (hc.symm.trans_ne (h.embeds.ne_zero _))

theorem polynomial_rings_eq_lem_648 {a b : V (Fin g)} :
    Y.cover.map a = Y.cover.map b ↔ ∃ c : ℂ, ∀ i, Y.mvpolyPolyDef_1202 a i = c * Y.mvpolyPolyDef_1202 b i := by
  obtain ⟨f, Λ, h⟩ := Y.matrix_linear_eq_of_submodule_lem_32.matrix_linear_exists_lem_94
  obtain ⟨P, hP⟩ := Y.cover.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨s, s₀, hs⟩ := h.value a
  obtain ⟨t, t₀, ht⟩ := h.value b
  rw [← sub_eq_zero, ← map_sub, ← h.mem_iff, ← hP, map_sub, hP, ← h.embeds.fibre, hs, ht]
  refine ⟨fun ⟨c, hc⟩ => ⟨s⁻¹ * (c * t), fun i => ?_⟩, fun ⟨c, hc⟩ => ⟨s * c * t⁻¹, funext fun i => ?_⟩⟩
  · rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ s₀]
    exact congrFun hc i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ t₀, mul_assoc]
    exact congrArg _ (hc i)

theorem polynomial_rings_eq_lem_858 {σ : Γ} {a b : V (Fin g)} : Y.action σ (Y.cover.map a) = Y.cover.map b ↔
    ∃ c : ℂ, ∀ i, σ.1 (Y.mvpolyPolyDef_1202 a i) = c * Y.mvpolyPolyDef_1202 b i := by
  refine ⟨Y.conjugate σ a b, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨a', ha⟩ := Y.cover.surjective (Y.action σ (Y.cover.map a))
  obtain ⟨t, ht⟩ := Y.conjugate σ a a' ha.symm
  have t₀ : t ≠ 0 := fun z => polynomial_rings_ne_zero_lem_448 a (funext fun i =>
    (map_eq_zero σ.1).1 ((ht i).trans (by rw [z, zero_mul])))
  exact ha.symm.trans (polynomial_rings_eq_lem_648.2 ⟨t⁻¹ * c, fun i => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ t₀]
    exact (ht i).symm.trans (hc i)⟩)

noncomputable def polynomialRingsDef_378 (l : PolynomialRingsStruct432 g k) : V (Fin g) := (16 : ℝ)⁻¹ • core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) (PolynomialRingsNs1402.up l)

theorem PolynomialRingsNs412.mvpolyPolyDef_1202 {e : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* ℂ} {c : ArtinGaloisNs2698 g k m} (h : Y.PolynomialRingsNs412 e c) (l i) :
    Y.mvpolyPolyDef_1202 (polynomialRingsDef_378 l) i = e (c.value i l) :=
  (congrArg (Y.ψ i) (core_arithmetic_exists_lem_126 (n := 16) (by decide) _)).trans (h i l)

theorem polynomial_rings_eq_lem_1268 (k₀ : k ≠ 0) (hq : q ∣ k) {l : PolynomialRingsStruct432 g k} {x t}
    (h : PolynomialRingsNs1402.up l = x + (16 * k * artinGaloisDef_112 g k) • t) :
    Y.cover.map (polynomialRingsDef_378 l) = Y.cover.map (((16 * artinGaloisDef_112 g k : ℕ) : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem x) := by
  obtain ⟨r, rfl⟩ := hq
  have M₀ : (artinGaloisDef_112 g (q * r) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (polynomial_rings_ne_zero_lem_168 k₀)
  have e : polynomialRingsDef_378 l = ((16 * artinGaloisDef_112 g (q * r) : ℕ) : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem x + r • q • polynomial_rings_ne_zero_of_matrix_abs_lem t := by
    rw [polynomialRingsDef_378, core_arithmetic_eq_lem_118, h, PolynomialRingsNs1402.matrix_linear_lt_lem_124, show polynomial_rings_ne_zero_of_matrix_abs_lem (_ • t) = _ • polynomial_rings_ne_zero_of_matrix_abs_lem t from map_nsmul (IsMatrixLinearNeZeroPred10 g) _ _]
    push_cast
    match_scalars <;> field_simp
  rw [e, map_add, map_nsmul, Y.cover.exponent, smul_zero, add_zero]

theorem polynomial_rings_eq_lem_1048 (k₀ : k ≠ 0) (hq : q ∣ k) {P : C} (h : (16 * artinGaloisDef_112 g k) • P = 0) :
    ∃ l : PolynomialRingsStruct432 g k, Y.cover.map (polynomialRingsDef_378 l) = P := by
  have M₀ := polynomial_rings_ne_zero_lem_168 (g := g) k₀
  have := NeZero.mk (show 16 * k * artinGaloisDef_112 g k ≠ 0 by positivity)
  obtain ⟨a, rfl⟩ := Y.cover.surjective P
  obtain ⟨x, hx⟩ := Y.cover.integral _ ((map_nsmul _ _ a).trans h)
  obtain ⟨l, hl⟩ := PolynomialRingsNs1402.zmodZmodDef (m := 16 * k * artinGaloisDef_112 g k) x
  obtain ⟨t, ht⟩ := hl 0
  rw [show PolynomialRingsNs1402.up (0 : PolynomialRingsStruct432 g k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  refine ⟨l, (polynomial_rings_eq_lem_1268 k₀ hq (x := x) (t := -t) (by rw [ht, smul_neg, add_neg_cancel_right])).trans ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

end PolynomialRingsNs254

end CoreArithmeticNs2522
