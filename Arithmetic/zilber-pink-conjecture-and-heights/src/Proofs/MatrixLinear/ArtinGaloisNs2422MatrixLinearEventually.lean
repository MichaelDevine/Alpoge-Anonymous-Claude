import Proofs.MatrixLinear.ArtinGaloisNs2422Matrix478

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2422
open Matrix Complex PureShimura.PolynomialRingsNs280
open MvPolynomial (eval X C)
open MatrixLinearNs2372 (IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934)

variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {u ξ η Δ q : IsPolynomialRingsEqPred490 D.n ℂ} {c : CoreArithmeticNs1920 D.n ℂ}

theorem matrix_linear_eventually_of_ideal_prime_lem (hx : x ∈ D.X) (h : ConvexMeasureNs1494 x (-I) η) (a : N.MatrixLinearNs34 D (D.e2 η)) (t : D.SchemesCurvesNs116 η x y) :
    (∀ u, ConvexMeasureNs1494 y I u → ConvexMeasureNs1494 x I (D.e2 (-η) *ᵥ u)) ∧ ∀ u, D.pm x *ᵥ (D.e2 (-η) *ᵥ u) = 0 → D.pm y *ᵥ u = 0 := by
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := core_arithmetic_eq_zero_lem_140 hx h
  have n1 := t.2 ▸ matrix_linear_eq_lem_9022 t.1 (mvpoly_poly_eq_lem_10 y - D.e2 η *ᵥ mvpoly_poly_eq_lem_10 x)
  have e : D.e2 η * D.artinGaloisDef_152 x = (D.artinGaloisDef_152 y - ad D.L ℂ (mvpoly_poly_eq_lem_10 y - D.e2 η *ᵥ mvpoly_poly_eq_lem_10 x)) * D.e2 η := by
    rw [matrix_linear_eq_lem_7996, artinGaloisDef_152, artinGaloisDef_152, sub_sub_cancel, a.2]
  generalize mvpoly_poly_eq_lem_10 y - D.e2 η *ᵥ mvpoly_poly_eq_lem_10 x = m at n1 e
  generalize D.e2 η = g, D.e2 (-η) = g' at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 e ⊢
  have polynomial_rings_not_lem_24 : ∀ u, ConvexMeasureNs1494 y I u → ad D.L ℂ m *ᵥ u = 0 := fun u w => (n1.matrix_linear_le_of_matrix_lem_2 w).mvpoly_poly_eq_lem_20 t.1 2 (by push_cast; ring) (by norm_num)
  refine ⟨fun u w => ?_, fun u w => ?_⟩
  · rw [ConvexMeasureNs1494, mulVec_mulVec, ← one_mul (D.artinGaloisDef_152 x), ← core_arithmetic_le_lem_4728, mul_assoc g', e, mul_assoc, mul_assoc, core_arithmetic_le_lem_2850, mul_one, ← mulVec_mulVec,
      sub_mulVec, polynomial_rings_not_lem_24 u w, sub_zero, w, mulVec_smul]
  · have convexMeasureDef_106 : D.pm y * ad D.L ℂ m = ad D.L ℂ m * D.mvpoly_poly_coeff_ne_zero_lem y := by
      have s := n1.shift
      have s2 : D.artinGaloisDef_152 y * (ad D.L ℂ m * D.artinGaloisDef_152 y) = _ := (mul_assoc _ _ _).symm.trans (congrArg (· * D.artinGaloisDef_152 y) s)
      simp only [PolynomialRingsNs280.pm, mvpoly_poly_coeff_ne_zero_lem, sq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, add_mul, mul_neg, mul_assoc, s, s2]
      module
    rw [show ad D.L ℂ m * D.mvpoly_poly_coeff_ne_zero_lem y = 0 from ext_iff_mulVec.2 fun u => by
      rw [← mulVec_mulVec, polynomial_rings_not_lem_24 _ (matrix_linear_eq_lem_9022 t.1 u), zero_mulVec]] at convexMeasureDef_106
    have polynomial_rings_le_lem_1608 : D.pm y * g * D.artinGaloisDef_152 x = -I • (D.pm y * g) := by
      rw [mul_assoc, e, ← mul_assoc, mul_sub, convexMeasureDef_106, sub_zero, (matrix_linear_eq_lem_12860 t.1).2.1, smul_mul_assoc]
    have polynomial_rings_le_lem_1756 : D.pm y * g * D.pm x = D.pm y * g := by
      generalize D.pm y * g = G at polynomial_rings_le_lem_1608
      simp only [PolynomialRingsNs280.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, polynomial_rings_le_lem_1608, smul_mul_assoc]
      match_scalars
      linear_combination -I_mul_I
    rw [← mul_one (D.pm y), ← core_arithmetic_le_lem_2850, ← mul_assoc, ← polynomial_rings_le_lem_1756, ← mulVec_mulVec, ← mulVec_mulVec, w, mulVec_zero]

def SchemesCurvesNs400 (x : IsPolynomialRingsEqPred490 D.n ℝ) (c : CoreArithmeticNs1920 D.n ℂ) (q η : IsPolynomialRingsEqPred490 D.n ℂ) : IsPolynomialRingsEqPred490 D.n ℂ := D.pm x *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (mvpoly_poly_eq_lem_10 x - q + I • η)))

theorem top (h : ConvexMeasureNs1494 x (-I) η) (t : D.SchemesCurvesNs116 η x y) (h1 : c * D.artinGaloisDef_152 y = D.artinGaloisDef_152 y * c) (h2 : c *ᵥ (mvpoly_poly_eq_lem_10 y - q) = 0) :
    ConvexMeasureNs1494 y I (c *ᵥ (mvpoly_poly_eq_lem_10 x - q + I • η)) := by
  have n1 := t.2 ▸ matrix_linear_eq_lem_9022 t.1 (mvpoly_poly_eq_lem_10 y - D.e2 η *ᵥ mvpoly_poly_eq_lem_10 x)
  rw [show mvpoly_poly_eq_lem_10 x - q + I • η = mvpoly_poly_eq_lem_10 y - q - (mvpoly_poly_eq_lem_10 y - D.e2 η *ᵥ mvpoly_poly_eq_lem_10 x) by rw [matrix_linear_eq_lem_8168 h]; abel, mulVec_sub c (mvpoly_poly_eq_lem_10 y - q), h2,
    zero_sub]
  refine ConvexMeasureNs1494.mvpoly_poly_eq_lem_14 ?_
  rw [ConvexMeasureNs1494, mulVec_mulVec, ← h1, ← mulVec_mulVec, n1, mulVec_smul]

theorem matrix_linear_eq_zero_of_deriv_lem {n : ℕ} {f : ℂ → IsPolynomialRingsEqPred490 n ℂ} (a b c d : IsPolynomialRingsEqPred490 n ℂ) (h : ∀ e, f e = a + e • b + e ^ 2 • c + e ^ 3 • d)
    (h' : ∀ i, deriv (fun e => f e i) 0 = 0) : b = 0 := funext fun i => by
  have : HasDerivAt (fun e : ℂ => a i + e * b i + e ^ 2 * c i + e ^ 3 * d i) _ 0 :=
    ((((hasDerivAt_id' 0).mul_const _).const_add _).fun_add ((hasDerivAt_pow 2 0).mul_const _)).fun_add
      ((hasDerivAt_pow 3 0).mul_const _)
  simpa using this.deriv.symm.trans (Eq.trans (by simp only [h]; rfl) (h' i))

theorem deriv_sum_eq_of_coeff_lem (hx : x ∈ D.X) (h : ConvexMeasureNs1494 x (-I) η) (a : N.MatrixLinearNs34 D (D.e2 η)) (t : D.SchemesCurvesNs116 η x y) (h1 : c * D.artinGaloisDef_152 y = D.artinGaloisDef_152 y * c)
    (h2 : c *ᵥ (mvpoly_poly_eq_lem_10 y - q) = 0) (hΔ : ConvexMeasureNs1494 x (-I) Δ) (h3 : ∀ i, deriv (fun e : ℂ => SchemesCurvesNs400 x c q (η + e • Δ) i) 0 = 0) :
    c *ᵥ (D.pm y *ᵥ Δ) = 0 := by
  obtain ⟨f1, f2⟩ := matrix_linear_eventually_of_ideal_prime_lem hx h a t
  have m1 := (hΔ.matrix_linear_le_of_matrix_lem_2 (f1 _ (top h t h1 h2))).pm (by ring)
  have e : ∀ e : ℂ, SchemesCurvesNs400 x c q (η + e • Δ) = D.pm x *ᵥ (D.e2 ((-e) • Δ) *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (mvpoly_poly_eq_lem_10 x - q + I • η)) +
      (e * I) • D.e2 (-η) *ᵥ (c *ᵥ Δ))) := fun e => by
    rw [SchemesCurvesNs400, neg_add_rev, ← neg_smul, matrix_linear_eq_lem_9142 hx (hΔ.smul _) h.mvpoly_poly_eq_lem_14, ← mulVec_mulVec, smul_add, ← add_assoc, smul_smul,
      mulVec_add c, mulVec_add (D.e2 (-η)), mulVec_smul, mulVec_smul, mul_comm I]
  replace f2 := f2 (c *ᵥ Δ)
  generalize D.e2 (-η) *ᵥ (c *ᵥ (mvpoly_poly_eq_lem_10 x - q + I • η)) = m, D.e2 (-η) *ᵥ (c *ᵥ Δ) = k at m1 e f2
  have := matrix_linear_eq_zero_of_deriv_lem (D.pm x *ᵥ m) (I • D.pm x *ᵥ k) ((2 : ℂ)⁻¹ • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ m)) -
    I • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ k)) ((2⁻¹ * I) • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ k))) (fun s => (e s).trans (by
      simp only [matrix_linear_eq_lem_286, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_add, mulVec_smul, m1]
      module)) h3
  rw [mulVec_mulVec, show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec]
  exact f2 ((smul_eq_zero.1 this).resolve_left I_ne_zero)

section
variable {σ : Type} {n : ℕ} {f g : (σ → ℂ) → IsPolynomialRingsEqPred490 n ℂ}
def MatrixLinearNs2564 (f : (σ → ℂ) → IsPolynomialRingsEqPred490 n ℂ) : Prop := ∀ j, ∃ P, ∀ z, eval z P = f z j
theorem MatrixLinearNs2564.const (a : IsPolynomialRingsEqPred490 n ℂ) : MatrixLinearNs2564 fun _ : σ → ℂ => a := fun j => ⟨C (a j), fun _ => MvPolynomial.eval_C _⟩
theorem MatrixLinearNs2564.polynomialRingsDef_42 (e : Fin n → σ) : MatrixLinearNs2564 fun z => z ∘ e := fun j => ⟨X (e j), fun _ => MvPolynomial.eval_X _⟩
theorem MatrixLinearNs2564.add (h : MatrixLinearNs2564 f) (h' : MatrixLinearNs2564 g) : MatrixLinearNs2564 fun z => f z + g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P + Q, fun z => by rw [map_add, a, b]; rfl⟩
theorem MatrixLinearNs2564.core_arithmetic_prop_lem_12 (h : MatrixLinearNs2564 f) (h' : MatrixLinearNs2564 g) : MatrixLinearNs2564 fun z => f z - g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P - Q, fun z => by rw [map_sub, a, b]; rfl⟩
theorem MatrixLinearNs2564.smul (h : MatrixLinearNs2564 f) (c : ℂ) : MatrixLinearNs2564 fun z => c • f z := fun j =>
  (h j).elim fun P a => ⟨C c * P, fun z => by rw [map_mul, a, MvPolynomial.eval_C]; rfl⟩
theorem MatrixLinearNs2564.mul {M : (σ → ℂ) → CoreArithmeticNs1920 n ℂ} (h : ∀ i, MatrixLinearNs2564 fun z => M z i) (h' : MatrixLinearNs2564 f) : MatrixLinearNs2564 fun z => M z *ᵥ f z := fun i => by
  choose P a using h i
  choose Q b using h'
  exact ⟨∑ j, P j * Q j, fun z => by simp only [map_sum, map_mul, a, b]; rfl⟩
theorem MatrixLinearNs2564.ad (L : MatrixMatrixSumStruct n) (h : MatrixLinearNs2564 f) (i : Fin n) : MatrixLinearNs2564 fun z => ad L ℂ (f z) i := fun j => by
  choose Q b using h
  exact ⟨∑ k, Q k * C (L.c k i j : ℂ), fun z => by simp [PureShimura.ad, b, Matrix.sum_apply]⟩
end

theorem matrix_linear_eq_lem_8190 {σ : Type} {M : (σ → ℂ) → CoreArithmeticNs1920 D.n ℂ} {f : (σ → ℂ) → IsPolynomialRingsEqPred490 D.n ℂ} (x : IsPolynomialRingsEqPred490 D.n ℝ) (q : IsPolynomialRingsEqPred490 D.n ℂ)
    (h : ∀ i, MatrixLinearNs2564 fun z => M z i) (h' : MatrixLinearNs2564 f) : MatrixLinearNs2564 fun z => SchemesCurvesNs400 x (M z) q (f z) := by
  have a := MatrixLinearNs2564.mul h ((MatrixLinearNs2564.const (mvpoly_poly_eq_lem_10 x - q)).add (h'.smul I))
  have b := ((MatrixLinearNs2564.const 0).core_arithmetic_prop_lem_12 h').ad D.L
  simp only [zero_sub] at b
  simp only [SchemesCurvesNs400, matrix_linear_eq_lem_286]
  exact MatrixLinearNs2564.mul (fun _ => .const _) ((a.add (MatrixLinearNs2564.mul b a)).add ((MatrixLinearNs2564.mul b (MatrixLinearNs2564.mul b a)).smul _))

theorem artin_galois_eq_lem_7100 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    ConvexMeasureNs1494 x (-I) (D.co x y) ∧ N.MatrixLinearNs34 D (D.e2 (D.co x y)) ∧ D.SchemesCurvesNs116 (D.co x y) x y :=
  have h := ((ch D).1 x hx).2 y hy
  ⟨h.1 ▸ matrix_linear_mem_lem_204 hx _, (artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 x hx).2.1 _ h.1), h.2.1⟩

theorem lin_indep_iff_of_mvpoly_poly_lem (ta : MatrixLinearNs2372.MvpolyPolyFinrankStruct26) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) : F.PolynomialRingsNs120 := by
  intro D U U' N v y w hy hw rk polynomial_rings_lt_lem_158 core_arithmetic_eq_lem_15176 hU hU' h
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have matrix_linear_eq_lem_4104 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  obtain ⟨⟨N', d⟩, a1, -, -, -, -, -, -, a2⟩ := core_arithmetic_le_lem_6338 D U' _ hU'
  obtain ⟨v', hv'⟩ := (a1 N').1 d
  have c := fun t ht => artin_galois_eq_lem_7100 ch artinGaloisDef_260 x0 (hy.2.1 t ht)
  have c1 := fun t ht => matrix_linear_eq_lem_3054 (N := N') artinGaloisDef_260 (hy.2.1 t ht) ((a2 N' v' hv' _ (hy.2.1 t ht)).2
    ((val_fld_3436 D U' _ hU').1 _ (h t ht).1).1)
  have c2 : ∀ t ∈ Metric.ball (0 : ℂ) 1, computable_eq_lem_48 N' (v'.map Int.cast) *ᵥ (mvpoly_poly_eq_lem_10 (y t) - mvpoly_poly_eq_lem_10 (y 0)) = 0 := fun t ht =>
    (congrArg _ (funext fun i => (ofReal_sub _ _).symm)).trans (matrix_linear_exists_lem_74 hv' hU' (h t ht).1.2)
  have coreArithmeticDef_584 := MatrixLinearNs2564.polynomialRingsDef_42 (σ := Fin D.n × Fin D.n ⊕ Fin D.n) .inr
  choose PolynomialRingsNs1206 e0 using (MatrixLinearNs2564.mul (fun i => .const (D.pm D.y₀ i)) coreArithmeticDef_584).core_arithmetic_prop_lem_12 coreArithmeticDef_584
  choose CoreArithmeticNs3744 e1 using matrix_linear_eq_lem_8190 (M := fun z => computable_eq_lem_48 N (of fun i j => z (Sum.inl (i, j)))) D.y₀ 0
    (fun i => (MatrixLinearNs2564.const _).core_arithmetic_prop_lem_12 (MatrixLinearNs2564.polynomialRingsDef_42 fun j => Sum.inl (i, j))) coreArithmeticDef_584
  choose E2 e2 using matrix_linear_eq_lem_8190 (M := fun _ => computable_eq_lem_48 N' (v'.map Int.cast)) D.y₀ (mvpoly_poly_eq_lem_10 (y 0)) (fun _ => .const _) coreArithmeticDef_584
  obtain ⟨W, CoreArithmeticNs1616, CoreArithmeticNs3740⟩ : ∃ W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ), Module.finrank ℂ W = Module.finrank ℂ ↥(D.slice U' (y 0) ⊓
      D.slice U (y 0)) ∧ ∀ Δ, D.pm D.y₀ *ᵥ Δ = Δ → D.pm (y 0) *ᵥ Δ ∈ D.slice U' (y 0) ⊓ D.slice U (y 0) → Δ ∈ W := by
    have i := invertibleOfIsUnitDet _ (((ch D).1 _ x0).2 _ hU.1).2.2.1.isUnit
    refine ⟨_, (toLinearEquiv' _ i).symm.finrank_map_eq _, fun Δ a b => ⟨_, b, (toLinearEquiv' _ i).symm_apply_eq.2 ?_⟩⟩
    change _ = (_ + _) *ᵥ Δ
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, sub_mulVec 1 (D.pm D.y₀), one_mulVec, a, sub_self, mulVec_zero,
      add_zero]
  rw [← CoreArithmeticNs1616]
  refine ta _ _ _ 1 (artinGaloisDef_934 w) _ (Sum.elim PolynomialRingsNs1206 (Sum.elim CoreArithmeticNs3744 E2)) W hw hy.1 rk ?_ fun Δ k => ?_
  · rintro (i | i | i) t ht
    · exact (e0 i _).trans (congrFun (sub_eq_zero.2 (((ch D).1 _ x0).2 _ (hy.2.1 t ht)).1) i)
    · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := c t ht
      have linear_recurrence_eq_lem_844 := congrArg (· *ᵥ mvpoly_poly_eq_lem_10 D.y₀) (((((artinGaloisDef_260 D).2.2 _ x0).2.2.2 _ _ linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320).2.2 (w t)).1 (h t ht).2).1
      have linear_recurrence_eq_lem_372 := (matrix_linear_eq_zero_lem_1424 D.y₀).pm (by ring)
      simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, linear_recurrence_eq_lem_372, sub_zero, zero_mulVec,
        inv_eq_left_inv (core_arithmetic_eq_zero_lem_140 x0 linear_recurrence_eq_lem_486).1] at linear_recurrence_eq_lem_844
      refine (e1 i _).trans (congrFun (show SchemesCurvesNs400 D.y₀ (computable_eq_lem_48 N (w t)) 0 (D.co D.y₀ (y t)) = 0 from ?_) i)
      rw [SchemesCurvesNs400, sub_zero, ← matrix_linear_eq_lem_8168 linear_recurrence_eq_lem_486, computable_eq_lem_48, sub_mulVec, mulVec_sub, mulVec_sub, linear_recurrence_eq_lem_844, sub_zero, smul_mulVec, one_mulVec,
        mulVec_smul, mulVec_mulVec (mvpoly_poly_eq_lem_10 D.y₀), (core_arithmetic_eq_zero_lem_140 x0 linear_recurrence_eq_lem_486).1, one_mulVec, mulVec_smul, linear_recurrence_eq_lem_372, smul_zero]
    · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := c t ht
      exact (e2 i _).trans (congrFun (((matrix_linear_eventually_of_ideal_prime_lem x0 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320).1 _ (top linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320 (c1 t ht) (c2 t ht))).pm rfl) i)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := c 0 matrix_linear_eq_lem_4104
  have d0 := sub_eq_zero.1 (matrix_linear_eq_zero_of_deriv_lem (f := fun e => D.pm D.y₀ *ᵥ (D.co D.y₀ (y 0) + e • Δ) - (D.co D.y₀ (y 0) + e • Δ))
    (D.pm D.y₀ *ᵥ D.co D.y₀ (y 0) - D.co D.y₀ (y 0)) (D.pm D.y₀ *ᵥ Δ - Δ) 0 0
    (fun e => by rw [mulVec_add, mulVec_smul]; module) fun i => by
      have := k (.inl i)
      simp only [Sum.elim_inl, e0] at this
      exact this)
  have d1 : ConvexMeasureNs1494 D.y₀ (-I) Δ := d0 ▸ matrix_linear_mem_lem_204 x0 Δ
  refine CoreArithmeticNs3740 Δ d0 ⟨⟨submodule_ne_zero_lem_28 hv' (deriv_sum_eq_of_coeff_lem x0 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 (c1 0 matrix_linear_eq_lem_4104) (c2 0 matrix_linear_eq_lem_4104) d1 fun i => ?_), _, rfl⟩, submodule_ne_zero_lem_28 core_arithmetic_eq_lem_15176 (deriv_sum_eq_of_coeff_lem (q := 0) x0 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
    (matrix_linear_eq_lem_3054 artinGaloisDef_260 hU.1 (polynomial_rings_lt_lem_158 ▸ (h 0 matrix_linear_eq_lem_4104).2)) (by rw [sub_zero]; exact matrix_linear_exists_lem_74 core_arithmetic_eq_lem_15176 (matrix_linear_exists_lem_634 hU) hU.2.2) d1 fun i => ?_), _, rfl⟩
  · have := k (.inr (.inr i))
    simp only [Sum.elim_inr, e2] at this
    exact this
  · have := k (.inr (.inl i))
    simp only [Sum.elim_inr, Sum.elim_inl, e1] at this
    rw [← polynomial_rings_lt_lem_158]
    exact this

end PureShimura.ArtinGaloisNs2422
