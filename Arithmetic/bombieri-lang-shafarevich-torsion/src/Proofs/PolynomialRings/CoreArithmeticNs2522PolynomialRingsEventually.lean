import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEqPart11

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix MvPolynomial Filter Topology

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : PolynomialRingsNs254 g q m C Γ} {Y' : PolynomialRingsNs254 g q m' C' Γ}
  {S : Set (C × C')}

private theorem polynomial_rings_eventually_of_mvpoly_poly_lem_8 {Q : MvPolynomial (Fin m) ℂ} (h : eval (Y.mvpolyPolyDef_1202 0) Q ≠ 0) :
    ∀ᶠ a in 𝓝 0, eval (Y.mvpolyPolyDef_1202 a) Q ≠ 0 := by
  have c : Continuous Y.mvpolyPolyDef_1202 := continuous_pi fun i =>
    (ComplexAnalyticNs154.cont_eq_lem_16 (Y.matrix_linear_eq_of_submodule_lem_32.isTheta i).1).comp (continuous_const_smul 16)
  exact ((MvPolynomial.continuous_eval Q).comp c).continuousAt.eventually_ne h

private theorem polynomial_rings_ne_zero_lem_186 {ι : Type} {x y : ι → ℂ} {c : ℂ} (h : ∀ i, x i = c * y i) {i} (k : x i ≠ 0) :
    c ≠ 0 := by
  rintro rfl
  exact k (by rw [h, zero_mul])

private theorem mvpoly_poly_eq_lem_1050 {σ : Γ} {a b : V (Fin g)} (k : Y.action σ (Y.cover.map a) = Y.cover.map b) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d →
      σ.1 (eval (Y.mvpolyPolyDef_1202 a) Q) = c * eval (Y.mvpolyPolyDef_1202 b) (map (σ.1 : ℂ →+* ℂ) Q) := by
  obtain ⟨c, hc⟩ := PolynomialRingsNs254.polynomial_rings_eq_lem_858.1 k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (PolynomialRingsNs254.polynomial_rings_ne_zero_lem_448 (Y := Y) a)
  refine ⟨c ^ d, pow_ne_zero _ (polynomial_rings_ne_zero_lem_186 hc (i := i) ((map_ne_zero σ.1).2 hi)), fun Q hQ => ?_⟩
  rw [← mvpoly_poly_eq_lem_336 (hQ.map _), ← funext hc]
  exact map_eval (σ.1 : ℂ →+* ℂ) (Y.mvpolyPolyDef_1202 a) Q

private theorem polynomial_rings_eq_lem_6800 (h : Y.MatrixLinearNs506 Y' d S) {G} (hG : Y.IsArtinGaloisExistsPred326 Y' d S G) (σ : Γ) :
    Y.IsArtinGaloisExistsPred326 Y' d S fun i => map (σ.1 : ℂ →+* ℂ) (G i) := by
  refine ⟨fun i => (hG.1 i).map _, ?_, fun a a' ha => ?_⟩
  · obtain ⟨i, hi⟩ := hG.2.1
    obtain ⟨c, -, hc⟩ := mvpoly_poly_eq_lem_1050 (Y := Y) (d := d) (σ := σ) (a := 0) (b := 0) (by simp)
    refine ⟨i, fun k => hi ?_⟩
    rw [← map_eq_zero σ.1, hc _ (hG.1 i), k, mul_zero]
  · have hs := h.schemes_curves_eq_lem_248 σ⁻¹ _ ha
    obtain ⟨b, hb⟩ := Y.cover.surjective (Y.action σ⁻¹ (Y.cover.map a))
    obtain ⟨b', hb'⟩ := Y'.cover.surjective (Y'.action σ⁻¹ (Y'.cover.map a'))
    rw [← hb, ← hb'] at hs
    obtain ⟨c, hc⟩ := hG.2.2 b b' hs
    obtain ⟨c₁, h₀, h₁⟩ := mvpoly_poly_eq_lem_1050 (Y := Y) (d := d) (σ := σ) (a := b) (b := a)
      (by rw [hb, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
    obtain ⟨c₂, h₂⟩ := (PolynomialRingsNs254.polynomial_rings_eq_lem_858 (Y := Y') (σ := σ) (a := b') (b := a')).1
      (by rw [hb', ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
    refine ⟨c₁⁻¹ * (σ.1 c * c₂), fun i => ?_⟩
    rw [mul_assoc, mul_assoc, ← h₂, ← map_mul, ← hc, h₁ _ (hG.1 i), inv_mul_cancel_left₀ h₀]

private theorem polynomial_rings_eq_lem_3164 (h : Y.MatrixLinearNs506 Y' d S) {G H} (hG : Y.IsArtinGaloisExistsPred326 Y' d S G) (hH : Y.IsArtinGaloisExistsPred326 Y' d S H) (a i j) :
    eval (Y.mvpolyPolyDef_1202 a) (G i) * eval (Y.mvpolyPolyDef_1202 a) (H j) =
      eval (Y.mvpolyPolyDef_1202 a) (G j) * eval (Y.mvpolyPolyDef_1202 a) (H i) := by
  have := h.dense (d + d) (by unfold polynomialRingsDef_400; omega) (G i * H j - G j * H i)
    (((hG.1 i).mul (hH.1 j)).sub ((hG.1 j).mul (hH.1 i))) (fun b ⟨p, hp, e⟩ => ?_) a
  · simpa only [map_sub, map_mul, sub_eq_zero] using this
  · obtain ⟨b', hb'⟩ := Y'.cover.surjective p.2
    have hp' : (Y.cover.map b, Y'.cover.map b') ∈ S := by rwa [hb', ← e]
    obtain ⟨c, hc⟩ := hG.2.2 b b' hp'
    obtain ⟨c', hc'⟩ := hH.2.2 b b' hp'
    simp only [map_sub, map_mul, hc, hc']
    ring

private theorem polynomial_rings_eq_lem_3686 (h : Y.MatrixLinearNs506 Y' d S) {G H} {U W : V (Fin g) →ₗ[ℝ] V (Fin g)}
    (hG : Y.IsArtinGaloisExistsPred326 Y' d S G) (hH : Y.IsArtinGaloisExistsPred326 Y' d S H) (h_step_hyp_8276 : Y.IsArtinGaloisExistsPred326 Y' d (Y.matrix_linear_prop_lem_2 Y' U) G)
    (polynomialRingsDef_150 : Y.IsArtinGaloisExistsPred326 Y' d (Y.matrix_linear_prop_lem_2 Y' W) H) (a) : Y'.cover.map (U a) = Y'.cover.map (W a) := by
  obtain ⟨i, hi⟩ := hG.2.1
  obtain ⟨j, hj⟩ := hH.2.1
  refine DFunLike.congr_fun (complex_analytic_eq_lem_956 (u := Y'.cover.map.comp U.toAddMonoidHom)
    (v := Y'.cover.map.comp W.toAddMonoidHom) ?_) a
  filter_upwards [polynomial_rings_eventually_of_mvpoly_poly_lem_8 hi, polynomial_rings_eventually_of_mvpoly_poly_lem_8 hj] with b hb hb'
  change Y'.cover.map (U b) = Y'.cover.map (W b)
  obtain ⟨c, hc⟩ := h_step_hyp_8276.2.2 b (U b) ⟨b, rfl⟩
  obtain ⟨c', hc'⟩ := polynomialRingsDef_150.2.2 b (W b) ⟨b, rfl⟩
  refine PolynomialRingsNs254.polynomial_rings_eq_lem_648.2 ((polynomial_rings_iff_lem_424 (PolynomialRingsNs254.polynomial_rings_ne_zero_lem_448 _)).2 fun r s => ?_)
  have := polynomial_rings_eq_lem_3164 h hG hH b r s
  rw [hc, hc, hc', hc'] at this
  apply mul_left_cancel₀ (mul_ne_zero (polynomial_rings_ne_zero_lem_186 hc hb) (polynomial_rings_ne_zero_lem_186 hc' hb'))
  linear_combination this

theorem PolynomialRingsNs254.MatrixLinearNs506.polynomial_rings_exists_lem_238 (h : Y.MatrixLinearNs506 Y' d S) :
    ∃ U G, Y.PolynomialRingsNs2152 Y' U ∧ Y.IsArtinGaloisExistsPred326 Y' d S G ∧ Y.IsArtinGaloisExistsPred326 Y' d (Y.matrix_linear_prop_lem_2 Y' U) G := by
  obtain ⟨G, hG⟩ := h.prop_fld_2166
  obtain ⟨U, lin, ker, hU⟩ := h.complex_analytic_eq_lem_242 hG
  refine ⟨U, G, ⟨lin, ker, fun σ n a a' _ _ k => ?_⟩, hG, hU⟩
  obtain ⟨W, -, -, hW⟩ := h.complex_analytic_eq_lem_242 (polynomial_rings_eq_lem_6800 h hG σ)
  have e := polynomial_rings_eq_lem_3686 h hG (polynomial_rings_eq_lem_6800 h hG σ) hU hW
  let Φ : C →+ C' := Y.cover.map.liftOfSurjective Y.cover.surjective
    ⟨Y'.cover.map.comp U.toAddMonoidHom, fun x hx => ker x hx⟩
  have hΦ : ∀ x, Φ (Y.cover.map x) = Y'.cover.map (U x) := fun x =>
    AddMonoidHom.liftOfRightInverse_comp_apply ..
  obtain ⟨i, hi⟩ := hG.2.1
  rw [← hΦ a', ← k]
  refine DFunLike.congr_fun (complex_analytic_eq_lem_956
    (u := (Y'.action σ).toAddMonoidHom.comp (Y'.cover.map.comp U.toAddMonoidHom))
    (v := Φ.comp ((Y.action σ).toAddMonoidHom.comp Y.cover.map)) ?_) a
  filter_upwards [polynomial_rings_eventually_of_mvpoly_poly_lem_8 hi] with b hb
  obtain ⟨b', hb'⟩ := Y.cover.surjective (Y.action σ (Y.cover.map b))
  change Y'.action σ (Y'.cover.map (U b)) = Φ (Y.action σ (Y.cover.map b))
  rw [← hb', hΦ, e b']
  obtain ⟨c, hc⟩ := hU.2.2 b (U b) ⟨b, rfl⟩
  obtain ⟨c', hc'⟩ := hW.2.2 b' (W b') ⟨b', rfl⟩
  obtain ⟨c₁, -, h₁⟩ := mvpoly_poly_eq_lem_1050 (d := d) hb'.symm
  have c₀ : σ.1 c ≠ 0 := (map_ne_zero σ.1).2 (polynomial_rings_ne_zero_lem_186 hc hb)
  refine PolynomialRingsNs254.polynomial_rings_eq_lem_858.2 ⟨(σ.1 c)⁻¹ * (c₁ * c'), fun j => ?_⟩
  rw [mul_assoc, mul_assoc, ← hc', ← h₁ _ (hG.1 j), hc, map_mul, inv_mul_cancel_left₀ c₀]

private theorem polynomial_rings_eq_zero_lem_416 {W : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ a, Y.cover.map (W a) = 0) :
    W = 0 := by
  have key : ∀ x : ℝ, (∀ t : ℝ, ∃ z : ℤ, t * x = z) → x = 0 := by
    intro x hx
    by_contra x₀
    obtain ⟨z, hz⟩ := hx (2 * x)⁻¹
    have : (2 * z : ℤ) = 1 := by
      have : (2 * z : ℝ) = 1 := by rw [← hz]; field_simp
      exact_mod_cast this
    omega
  refine LinearMap.ext fun a => Prod.ext (funext fun i => key _ fun t => ?_) (funext fun i => key _ fun t => ?_)
  · obtain ⟨l, hl⟩ := Y.cover.integral _ (h (t • a))
    exact ⟨l.1 i, by simpa [polynomial_rings_ne_zero_of_matrix_abs_lem] using congrArg (fun v => v.1 i) hl⟩
  · obtain ⟨l, hl⟩ := Y.cover.integral _ (h (t • a))
    exact ⟨l.2 i, by simpa [polynomial_rings_ne_zero_of_matrix_abs_lem] using congrArg (fun v => v.2 i) hl⟩

private theorem polynomial_rings_eq_lem_64 (h : Y.MatrixLinearNs506 Y' d S) {G H} {U W : V (Fin g) →ₗ[ℝ] V (Fin g)}
    (hG : Y.IsArtinGaloisExistsPred326 Y' d S G) (hH : Y'.IsArtinGaloisExistsPred326 Y d (Prod.swap ⁻¹' S) H) (h_step_hyp_8276 : Y.IsArtinGaloisExistsPred326 Y' d (Y.matrix_linear_prop_lem_2 Y' U) G)
    (polynomialRingsDef_150 : Y'.IsArtinGaloisExistsPred326 Y d (Y'.matrix_linear_prop_lem_2 Y W) H) : W ∘ₗ U = LinearMap.id := by
  have ev : ∀ (x : Fin m → ℂ) i, eval x (aeval G (H i)) = eval (fun j => eval x (G j)) (H i) := fun x i => by
    rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    exact aeval_bind₁ ..
  have minor : ∀ a i j, eval (Y.mvpolyPolyDef_1202 a) (aeval G (H i)) * Y.mvpolyPolyDef_1202 a j =
      eval (Y.mvpolyPolyDef_1202 a) (aeval G (H j)) * Y.mvpolyPolyDef_1202 a i := fun a i j => by
    have := h.dense (d * d + 1) (by unfold polynomialRingsDef_400; omega) (aeval G (H i) * X j - aeval G (H j) * X i)
      ((((hH.1 i).aeval G hG.1).mul (isHomogeneous_X _ j)).sub (((hH.1 j).aeval G hG.1).mul (isHomogeneous_X _ i)))
      (fun b ⟨p, hp, e⟩ => ?_) a
    · simpa only [map_sub, map_mul, sub_eq_zero, eval_X] using this
    · obtain ⟨b', hb'⟩ := Y'.cover.surjective p.2
      have hp' : (Y.cover.map b, Y'.cover.map b') ∈ S := by rwa [hb', ← e]
      obtain ⟨c, hc⟩ := hG.2.2 b b' hp'
      obtain ⟨c', hc'⟩ := hH.2.2 b' b hp'
      simp only [map_sub, map_mul, eval_X, ev, hc, mvpoly_poly_eq_lem_336 (hH.1 _), hc']
      ring
  obtain ⟨i, hi⟩ := hG.2.1
  obtain ⟨j, hj⟩ := hH.2.1
  have h₀ : eval (Y.mvpolyPolyDef_1202 0) (aeval G (H j)) ≠ 0 := by
    obtain ⟨c, hc⟩ := h_step_hyp_8276.2.2 0 (U 0) ⟨0, rfl⟩
    simp only [ev, hc, mvpoly_poly_eq_lem_336 (hH.1 _), map_zero]
    exact mul_ne_zero (pow_ne_zero _ (polynomial_rings_ne_zero_lem_186 hc hi)) hj
  have e : Y.cover.map.comp (W ∘ₗ U).toAddMonoidHom = Y.cover.map := by
    refine complex_analytic_eq_lem_956 ?_
    filter_upwards [polynomial_rings_eventually_of_mvpoly_poly_lem_8 h₀] with b hb
    obtain ⟨c, hc⟩ := h_step_hyp_8276.2.2 b (U b) ⟨b, rfl⟩
    obtain ⟨c', hc'⟩ := polynomialRingsDef_150.2.2 (U b) (W (U b)) ⟨U b, rfl⟩
    have core_arithmetic_eq_lem_15176 : ∀ r, eval (Y.mvpolyPolyDef_1202 b) (aeval G (H r)) = c ^ d * c' * Y.mvpolyPolyDef_1202 (W (U b)) r := fun r => by
      simp only [ev, hc, mvpoly_poly_eq_lem_336 (hH.1 _), hc', mul_assoc]
    refine PolynomialRingsNs254.polynomial_rings_eq_lem_648.2 ((polynomial_rings_iff_lem_424 (PolynomialRingsNs254.polynomial_rings_ne_zero_lem_448 _)).2 fun r s => ?_)
    have := minor b r s
    rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, mul_assoc, mul_assoc _ _ (Y.mvpolyPolyDef_1202 b r)] at this
    exact mul_left_cancel₀ (polynomial_rings_ne_zero_lem_186 core_arithmetic_eq_lem_15176 hb) this
  rw [← sub_eq_zero]
  refine polynomial_rings_eq_zero_lem_416 (Y := Y) fun a => ?_
  rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun e a

theorem PolynomialRingsNs254.MatrixLinearNs506.polynomial_rings_prop_lem_1754 (h : Y.MatrixLinearNs506 Y' d S) (h' : Y'.MatrixLinearNs506 Y d (Prod.swap ⁻¹' S)) :
    ∃ U : V (Fin g) ≃ₗ[ℝ] V (Fin g), Y.PolynomialRingsNs2152 Y' U ∧ Y'.PolynomialRingsNs2152 Y U.symm := by
  obtain ⟨U, G, hU, hG, h_step_hyp_8276⟩ := h.polynomial_rings_exists_lem_238
  obtain ⟨W, H, hW, hH, polynomialRingsDef_150⟩ := h'.polynomial_rings_exists_lem_238
  exact ⟨LinearEquiv.ofLinearMap U W (polynomial_rings_eq_lem_64 h' hH hG polynomialRingsDef_150 h_step_hyp_8276) (polynomial_rings_eq_lem_64 h hG hH h_step_hyp_8276 polynomialRingsDef_150), hU, hW⟩

end CoreArithmeticNs2522
