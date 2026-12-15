import Proofs.ComplexAnalytic.CoreArithmeticNs2522ComplexAnalyticEventually
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinear1514

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix MvPolynomial Filter Topology

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : PolynomialRingsNs254 g q m C Γ} {Y' : PolynomialRingsNs254 g q m' C' Γ}
  {S : Set (C × C')} {G : Fin m' → MvPolynomial (Fin m) ℂ}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_526 {ι κ : Type} (x : κ → ℂ) (H : ι → MvPolynomial κ ℂ) (Q : MvPolynomial ι ℂ) :
    eval x (aeval H Q) = eval (fun i => eval x (H i)) Q := by
  induction Q using MvPolynomial.induction_on <;> simp_all

private theorem mvpoly_poly_eq_lem_712 {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} (h : Differentiable ℂ f)
    (Q : MvPolynomial ι ℂ) : Differentiable ℂ fun z => eval (f z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' a b => simpa only [map_add] using a.fun_add b
  | mul_X p i a => simpa only [map_mul, eval_X] using a.fun_mul (differentiable_pi.1 h i)

private theorem PolynomialRingsNs254.MatrixLinearNs506.artin_galois_eq_zero_of_mvpoly_poly_lem_94 (h : Y.MatrixLinearNs506 Y' d S) {r : ℕ} (hr : r ≤ polynomialRingsDef_400 g q d)
    {Q : MvPolynomial (Fin m) ℂ} (hQ : Q.IsHomogeneous r)
    (z : ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → eval (Y.mvpolyPolyDef_1202 a) Q = 0) (a : V (Fin g)) :
    eval (Y.mvpolyPolyDef_1202 a) Q = 0 := by
  refine h.dense r hr Q hQ (fun a ⟨p, hp, e⟩ => ?_) a
  obtain ⟨a', e'⟩ := Y'.cover.surjective p.2
  exact z a a' (by rwa [← e, e'])

private theorem PolynomialRingsNs254.MatrixLinearNs506.polynomial_rings_eq_lem_58 (h : Y.MatrixLinearNs506 Y' d S) (hG : Y.IsArtinGaloisExistsPred326 Y' d S G) (a : V (Fin g)) :
    ∃ a', ∃ c : ℂ, (fun i => eval (Y.mvpolyPolyDef_1202 a) (G i)) = c • Y'.mvpolyPolyDef_1202 a' := by
  by_contra! k
  obtain ⟨f, Λ, M⟩ := Y'.matrix_linear_eq_of_submodule_lem_32.matrix_linear_exists_lem_94
  obtain ⟨P, hP⟩ := Y'.cover.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨Q, Q₁, Q₂, Q₃⟩ := M.sum_exists_lem_64 Y'.matrix_linear_eq_of_submodule_lem_32 (y := fun i => eval (Y.mvpolyPolyDef_1202 a) (G i))
    (fun e => k 0 0 (e.trans (zero_smul _ _).symm)) fun z c e => by
      obtain ⟨a', rfl⟩ := P.surjective z
      obtain ⟨u, -, hu⟩ := M.value a'
      rw [hP, hu, smul_smul] at e
      exact k a' _ e
  refine Q₃ ((polynomial_rings_eq_of_mvpoly_poly_lem_526 _ G Q).symm.trans (h.artin_galois_eq_zero_of_mvpoly_poly_lem_94 ?_ (Q₁.aeval G hG.1) (fun b b' hb => ?_) a))
  · rw [polynomialRingsDef_400, mul_comm d]
    omega
  · obtain ⟨c, hc⟩ := hG.2.2 b b' hb
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_526, funext hc, mvpoly_poly_eq_lem_336 Q₁]
    exact mul_eq_zero_of_right _ (Q₂ _)

private theorem PolynomialRingsNs254.polynomial_rings_exists_lem_406 (Y : PolynomialRingsNs254 g q m C Γ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    (∀ i, (D i).IsHomogeneous 4) ∧ ∀ a i, eval (Y.mvpolyPolyDef_1202 a) (D i) = Y.mvpolyPolyDef_1202 (2 • a) i := by
  obtain ⟨D, hD⟩ := Y.matrix_linear_eq_of_submodule_lem_32.polynomial_rings_exists_lem_406
  exact ⟨D, fun i => (hD i).1, fun a i => ((hD i).2 _).symm.trans (congrArg _ (smul_comm _ _ _))⟩

private theorem PolynomialRingsNs254.MatrixLinearNs506.polynomial_rings_exists_lem_406 (h : Y.MatrixLinearNs506 Y' d S) (hG : Y.IsArtinGaloisExistsPred326 Y' d S G) {a a' : V (Fin g)}
    {c : ℂ} (c₀ : c ≠ 0) (e : ∀ i, eval (Y.mvpolyPolyDef_1202 a) (G i) = c * Y'.mvpolyPolyDef_1202 a' i) :
    ∃ c' : ℂ, ∀ i, eval (Y.mvpolyPolyDef_1202 (2 • a)) (G i) = c' * Y'.mvpolyPolyDef_1202 (2 • a') i := by
  obtain ⟨D, D₁, D₂⟩ := Y.polynomial_rings_exists_lem_406
  obtain ⟨D', D₃, D₄⟩ := Y'.polynomial_rings_exists_lem_406
  have v : ∀ {b b'} {u : ℂ}, (∀ i, eval (Y.mvpolyPolyDef_1202 b) (G i) = u * Y'.mvpolyPolyDef_1202 b' i) → ∀ i j,
      eval (Y.mvpolyPolyDef_1202 b) (aeval D (G i) * aeval G (D' j)) =
        eval (Y.mvpolyPolyDef_1202 (2 • b)) (G i) * (u ^ 4 * Y'.mvpolyPolyDef_1202 (2 • b') j) := fun hb i j => by
    rw [map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_526, polynomial_rings_eq_of_mvpoly_poly_lem_526, funext (D₂ _), funext hb, mvpoly_poly_eq_lem_336 (D₃ j), D₄]
  have w : ∀ i j, (aeval D (G i) * aeval G (D' j)).IsHomogeneous (4 * d + d * 4) := fun i j =>
    ((hG.1 i).aeval D D₁).mul ((D₃ j).aeval G hG.1)
  refine (polynomial_rings_iff_lem_424 (PolynomialRingsNs254.polynomial_rings_ne_zero_lem_448 _)).2 fun i j => ?_
  have := h.artin_galois_eq_zero_of_mvpoly_poly_lem_94 (by rw [polynomialRingsDef_400]; omega) ((w i j).sub (w j i)) (fun b b' hb => by
    obtain ⟨u, hu⟩ := hG.2.2 b b' hb
    obtain ⟨u', hu'⟩ := hG.2.2 (2 • b) (2 • b') (by simpa only [map_nsmul, Prod.smul_mk] using h.double _ hb)
    rw [map_sub, v hu, v hu, hu', hu']
    ring) a
  rw [map_sub, v e, v e] at this
  exact mul_left_cancel₀ (pow_ne_zero 4 c₀) (by linear_combination this)

private theorem PolynomialRingsNs254.MatrixLinearNs506.convex_measure_prop_lem_20 (h : Y.MatrixLinearNs506 Y' d S) (hG : Y.IsArtinGaloisExistsPred326 Y' d S G) :
    ∃ U : V (Fin g) →ₗ[ℝ] V (Fin g), (∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a, convex_measure_exists_lem_240 Y'.cover.Ω (U a) = T *ᵥ convex_measure_exists_lem_240 Y.cover.Ω a) ∧
      ∀ a, ∃ c : ℂ, ∀ i, eval (Y.mvpolyPolyDef_1202 a) (G i) = c * Y'.mvpolyPolyDef_1202 (U a) i := by
  obtain ⟨f, Λ, M⟩ := Y.matrix_linear_eq_of_submodule_lem_32.matrix_linear_exists_lem_94
  obtain ⟨f', Λ', M'⟩ := Y'.matrix_linear_eq_of_submodule_lem_32.matrix_linear_exists_lem_94
  obtain ⟨P, hP⟩ := Y.cover.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨P', hP'⟩ := Y'.cover.absDef_314.polynomial_rings_prop_lem_1754
  choose u u₀ hu using M.value
  choose u' h_step_hyp_4734 hu' using M'.value
  rw [← hP] at hu
  rw [← hP'] at hu'
  have e : ∀ a i, eval (f (P a)) (G i) = u a ^ d * eval (Y.mvpolyPolyDef_1202 a) (G i) := fun a i => by
    rw [hu]
    exact mvpoly_poly_eq_lem_336 (hG.1 i) _ _
  have up : ∀ {a a'} {c : ℂ}, (∀ i, eval (Y.mvpolyPolyDef_1202 a) (G i) = c * Y'.mvpolyPolyDef_1202 a' i) →
      (fun i => eval (f (P a)) (G i)) = (u a ^ d * c / u' a') • f' (P' a') := fun {a a' c} k => funext fun i => by
    rw [e, k, hu', smul_smul, div_mul_cancel₀ _ (h_step_hyp_4734 a'), ← mul_assoc]
    rfl
  have down : ∀ {a a'} {c : ℂ}, (fun i => eval (f (P a)) (G i)) = c • f' (P' a') →
      ∀ i, eval (Y.mvpolyPolyDef_1202 a) (G i) = c * u' a' / u a ^ d * Y'.mvpolyPolyDef_1202 a' i := fun {a a' c} k i => by
    have := congrFun k i
    rw [e, hu', smul_smul] at this
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (u₀ a)), mul_comm]
    exact this
  obtain ⟨T, hT⟩ := M'.embeds.complex_analytic_eq_of_diff_lem (Φ := fun z i => eval (f z) (G i))
    (differentiable_pi.2 fun i => mvpoly_poly_eq_lem_712 M.embeds.differentiable _)
    (fun z => by
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', c, k⟩ := h.polynomial_rings_eq_lem_58 hG a
      exact ⟨_, _, up (congrFun k)⟩)
    (fun z => by
      obtain ⟨i, hi⟩ := hG.2.1
      have := e 0 i
      rw [map_zero P] at this
      exact mul_ne_zero (pow_ne_zero _ (u₀ 0)) hi (this.symm.trans (congrFun z i)))
    (by
      obtain ⟨c, k⟩ := hG.2.2 0 0 (by rw [map_zero, map_zero]; exact h.zero)
      exact ⟨_, by simpa only [map_zero] using up k⟩)
    fun z w c c₀ k => by
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', rfl⟩ := P'.surjective w
      obtain ⟨c', k'⟩ := h.polynomial_rings_exists_lem_406 hG (div_ne_zero (mul_ne_zero c₀ (h_step_hyp_4734 a')) (pow_ne_zero _ (u₀ a))) (down k)
      exact ⟨_, by simpa only [map_nsmul] using up k'⟩
  refine ⟨P'.symm.toLinearMap ∘ₗ T.restrictScalars ℝ ∘ₗ P.toLinearMap, ⟨LinearMap.toMatrix' T, fun a => ?_⟩, fun a => ?_⟩
  · rw [← hP, ← hP', LinearMap.toMatrix'_mulVec]
    exact P'.apply_symm_apply _
  · obtain ⟨c, k⟩ := hT (P a)
    exact ⟨_, down (k.trans (congrArg (fun w => c • f' w) (P'.apply_symm_apply _).symm))⟩

theorem PolynomialRingsNs254.MatrixLinearNs506.complex_analytic_eq_lem_242 (h : Y.MatrixLinearNs506 Y' d S) (hG : Y.IsArtinGaloisExistsPred326 Y' d S G) :
    ∃ U : V (Fin g) →ₗ[ℝ] V (Fin g), (∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a, convex_measure_exists_lem_240 Y'.cover.Ω (U a) = T *ᵥ convex_measure_exists_lem_240 Y.cover.Ω a) ∧
      (∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0) ∧ Y.IsArtinGaloisExistsPred326 Y' d (Y.matrix_linear_prop_lem_2 Y' U) G := by
  obtain ⟨U, hU, k⟩ := h.convex_measure_prop_lem_20 hG
  have ker : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0 := fun a ha => by
    obtain ⟨c, hc⟩ := PolynomialRingsNs254.polynomial_rings_eq_lem_648.1 (ha.trans (map_zero _).symm)
    have c₀ : c ≠ 0 := fun z => Y.polynomial_rings_ne_zero_lem_448 a (funext fun i => by simp [hc, z])
    have e : ∀ i, eval (Y.mvpolyPolyDef_1202 a) (G i) = c ^ d * eval (Y.mvpolyPolyDef_1202 0) (G i) := fun i => by
      rw [funext hc, mvpoly_poly_eq_lem_336 (hG.1 i)]
    obtain ⟨u, hu⟩ := k a
    obtain ⟨w, hw⟩ := k 0
    obtain ⟨j, hj⟩ := hG.2.1
    have u₀ : u ≠ 0 := fun z => mul_ne_zero (pow_ne_zero d c₀) hj (by rw [← e, hu, z, zero_mul])
    refine (PolynomialRingsNs254.polynomial_rings_eq_lem_648.2 ⟨c ^ d * w / u, fun i => ?_⟩).trans (map_zero _)
    rw [div_mul_eq_mul_div, eq_div_iff u₀, mul_comm, ← hu, e, hw, map_zero U, mul_assoc]
  refine ⟨U, hU, ker, hG.1, hG.2.1, fun a a' ⟨b, hb⟩ => ?_⟩
  obtain ⟨e, e'⟩ := Prod.mk.inj hb
  have := ker (a - b) (by rw [map_sub, e, sub_self])
  rw [map_sub, map_sub, sub_eq_zero, e'] at this
  obtain ⟨c, hc⟩ := PolynomialRingsNs254.polynomial_rings_eq_lem_648.1 this
  obtain ⟨u, hu⟩ := k a
  exact ⟨u * c, fun i => by rw [hu, hc, mul_assoc]⟩

end CoreArithmeticNs2522
