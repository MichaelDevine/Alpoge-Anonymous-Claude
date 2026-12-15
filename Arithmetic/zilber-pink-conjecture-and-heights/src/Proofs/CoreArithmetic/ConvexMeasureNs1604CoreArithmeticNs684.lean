import Proofs.CoreArithmetic.ConvexMeasureNs1604Lt146
import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.ConvexMeasureNs1604
open PureShimura.MatrixLinearNs806 hiding k
open Matrix PureShimura.L PureShimura.MatrixLinearNs806.CoreArithmeticNs170 PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644
variable {T : CombinatoricsGraphNs618} {a : Fin (T.n + 1) → T.R} {J : T.R}

def CoreArithmeticNs684 (a : Fin (T.n + 1) → T.R) (J : T.R) : Prop := (∀ b, T.PolynomialRingsNs64 1 (a b)) ∧ ∀ t : Fin T.n → T.F,
  (∀ b, T.φ (t b) = T.ι (a b.succ) / T.ι (a 0)) → T.ι J = T.ι (a 0) ^ (T.k * (T.n + 1)) * T.convex_measure_eq_lem_7024 t
theorem CoreArithmeticNs684.map (h : CoreArithmeticNs684 a J) {σ Φ} (s : T.CoreArithmeticNs3736 σ Φ) : CoreArithmeticNs684 (fun b => Φ (a b)) (Φ J) := ⟨fun b => s.2.1 _ _ (h.1 b), fun t' e => by
  choose t ht using fun b : Fin T.n => artin_galois_eq_lem_56 (h.1 b.succ) (h.1 0)
  rw [← matrix_linear_eq_lem_8470, h.2 t ht, map_mul, map_pow, matrix_linear_eq_lem_8470, s.2.2 t t' fun b => by rw [e, ht, map_div₀, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470]]⟩
theorem CoreArithmeticNs684.eq (h : CoreArithmeticNs684 a J) {a' J'} (h' : CoreArithmeticNs684 a' J') (n : a 0 ≠ 0) (n' : a' 0 ≠ 0) (e : ∀ b, a b * a' 0 = a' b * a 0) :
    J' * a 0 ^ (T.k * (T.n + 1)) = J * a' 0 ^ (T.k * (T.n + 1)) := inj_eq_lem_352 (by
  choose t ht using fun b : Fin T.n => artin_galois_eq_lem_56 (h.1 b.succ) (h.1 0)
  rw [map_mul, map_mul, h.2 t ht, h'.2 t fun b => by
    rw [ht, div_eq_div_iff ((map_ne_zero_iff _ inj_eq_lem_352).2 n) ((map_ne_zero_iff _ inj_eq_lem_352).2 n'), ← map_mul, ← map_mul, e], map_pow, map_pow]
  ring)
theorem CoreArithmeticNs684.matrix_linear_le_lem_12 (h : CoreArithmeticNs684 a J) : T.PolynomialRingsNs64 (T.k * (T.n + 1) + 1) J := by
  choose t ht using fun b : Fin T.n => artin_galois_eq_lem_56 (h.1 b.succ) (h.1 0)
  have q := h.2 t ht
  obtain ⟨j, f, g, u, v, e⟩ := (T.matrix_linear_iff_lem_150 _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [convex_measure_eq_lem_7024, e] at q
  by_cases c : g = 0
  · rw [inj_eq_lem_352 (q.trans (by simp [c] : _ = T.ι 0))]; exact fun _ _ => by simp
  have d := zmod_eq_lem_358 (zmod_eq_lem_358 (tot_deg_le_of_mvpoly_poly_lem_204 (h.1 0) (T.k * (T.n + 1))) T.val_fld_3136.2) u
  rw [one_mul, ← inj_eq_lem_352 (show T.ι (J * g) = T.ι (a 0 ^ _ * T.ν * f) by
    rw [map_mul, q, map_mul, map_mul, map_pow, mul_assoc, mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ inj_eq_lem_352).2 c), mul_assoc])] at d
  have := artin_galois_eq_lem_9866 d
  rw [map_mul, artin_galois_eq_lem_9866 v, ← Polynomial.monomial_mul_monomial, mul_left_inj' (by simpa using c)] at this
  simpa [this] using coeff_eq_lem_306 J (T.k * (T.n + 1) + 1)

theorem abs_ne_zero_of_mvpoly_poly_lem_6 (fn : IsZetaLseriesExistsPred2) : MatrixLinearNs832.IsArtinGaloisEqPred1248 := by
  rintro D C M T o m p t is σ y y' u Ψ g g' k - ⟨polynomial_rings_eq_lem_2330, abelianHeightsDef_16, mk⟩ li
  obtain ⟨d, h⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  obtain ⟨d', h'⟩ := (o.inj.2 _).1 ⟨g', rfl⟩
  obtain ⟨u', w, -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ _ _ u k).1
  have p2 := Nat.mul_pos p p
  have lv : ∀ g, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, o.mat g = matrixMatrixDef_106 γ.1 → g ∈ m.Γ := fun g γ a e => (is.core_arithmetic_eq_of_matrix_lem_476 g).2 ⟨γ, a, by rw [e, one_mul, mul_one]⟩
  have key : ∀ y, ∃ s : ℂ, s ≠ 0 ∧ ∀ j, ∀ f ∈ T.polynomial_rings_exists_lem m.Γ, T.PolynomialRingsNs64 j f → Ψ f = f → T.ev y (T.ρ g' (Ψ (T.ρ g⁻¹ f))) = s ^ j * T.ev y f := fun y => by
    obtain ⟨_, v, n, e⟩ := polynomial_rings_exists_lem_554 matrix_abs_lt_lem_2 (T := matrixLinearDef_1564 C) k (Nat.mul_pos p2 (pow_pos h.1 2)) ((t.mul_right _).mul_right _) _
      (o.im.1.le ⟨g'⁻¹ • y, rfl⟩)
    obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
    obtain ⟨_, v', n', e'⟩ := (matrixLinearDef_1564 C).tot _ σ _ _ u p2 (t.mul_right _) k _ (h.2.1.2 _ (C.wf _ _ _ _ n).1)
    obtain ⟨r, q, -, c⟩ := matrix_linear_eq_lem_120 fn h h' p2 (t.mul_right _) w.c w.symm.c w.i ((matrix_iff_lem_62 w.c w.c).1 li) n n' e
      (core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 e' artin_galois_eq_lem_6518) (w.inv _ p2).2)
    rw [← o.eqv, ← o.eqv, smul_inv_smul] at q
    obtain ⟨s₂, q₂⟩ := mk M m.Γ p lv _ _ r q (core_arithmetic_dvd_lem_168 c e')
    obtain ⟨s₁, q₁⟩ := mk (M * d ^ 2) (m.Γ.comap (MulAut.conj g).toMonoidHom) (Nat.mul_pos p (pow_pos h.1 2)) (fun a γ b z =>
      let ⟨γ', b', z'⟩ := matrix_linear_mem_lem_924 h b
      lv (g * a * g⁻¹) γ' b' (by rw [map_mul, map_mul, z, z', mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])) _ _ v n
      (mul_assoc M M _ ▸ e)
    refine ⟨s₂ / s₁, by simp, fun j f b dg z => ?_⟩
    have e1 := (polynomial_rings_eq_lem_2330.2.1 _ _ (artin_galois_eq_lem_2514 (g := g⁻¹) dg) s₁ _).symm.trans (q₁ _ fun a r => by
      rw [← artin_galois_exists_lem_764, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, artin_galois_exists_lem_764, b (g * a * g⁻¹) r])
    rw [artin_galois_eq_lem_146 g⁻¹, inv_inv, ← q₂ f b, z, show T.ev _ f = _ from dg s₂ y] at e1
    rw [artin_galois_eq_lem_146, div_pow, div_mul_eq_mul_div, ← e1, mul_div_cancel_left₀ _ (by simp)]
  have matrix_le_lem_204 := fun y i => (key y).choose_spec.2 1 _ (m.core_arithmetic_mem_lem_118 i) (m.matrix_linear_mem_lem_1776 i) (abelianHeightsDef_16 i)
  refine fun i => (T.ρ g').injective ((polynomial_rings_eq_of_mvpoly_poly_lem_898 fun y => ?_).trans (artin_galois_eq_lem_12 g' _).symm)
  obtain ⟨I, n, -⟩ := m.core_arithmetic_eq_lem_19028 y
  rw [map_mul, mul_ne_zero_iff] at n
  have n0 : m.z (I 0) ≠ 0 := fun z => n.1 (by rw [z, map_zero])
  have j : CoreArithmeticNs684 (fun b => m.z (I b)) (m.J I) := ⟨fun b => m.matrix_linear_mem_lem_1776 _, m.jac I⟩
  have mvpolyPolyDef_950 := j.map polynomial_rings_eq_lem_2330
  simp only [abelianHeightsDef_16] at mvpolyPolyDef_950
  have e := congrArg (T.ev y) (j.eq (((j.map (o.can.1 g⁻¹)).map polynomial_rings_eq_lem_2330).map (o.can.1 g')) n0 (by simpa using n0) fun b => polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x =>
    (map_mul _ _ _).trans (((congrArg _ (matrix_le_lem_204 x _)).trans (by ring)).trans ((congrArg (· * _) (matrix_le_lem_204 x _)).symm.trans (map_mul _ _ _).symm)))
  rw [map_mul, map_mul, map_pow, map_pow] at e
  replace e := (congrArg (· * _) ((key y).choose_spec.2 _ _ (m.matrixLinearDef_602 I) j.matrix_linear_le_lem_12 (mul_right_cancel₀ (pow_ne_zero _ n0)
    (j.eq mvpolyPolyDef_950 n0 n0 fun _ => rfl)))).symm.trans (e.trans (congrArg (_ * · ^ _) (matrix_le_lem_204 y _)))
  rw [matrix_le_lem_204, pow_one, mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero (T.k * (T.n + 1)) (key y).choose_spec.1) n.2)
    (pow_ne_zero (T.k * (T.n + 1)) n.1)) (show _ * (key y).choose = _ * 1 by linear_combination e), one_mul]

theorem core_arithmetic_prop_lem_2502 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (p1 : MatrixLinearNs2372.F.PolynomialRingsNs244) (matrixLinearDef_936 : MatrixLinearNs2372.F.MvpolyPolyIdealStruct104) (abs_subset_lem : F.IsAbsMemPred16) (c2 : F.ArtinGaloisNs674) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) (ib : MvpolyPolyIdealStruct8) (artin_galois_mem_lem_526 : PolySeparableInjStruct)
    (matrixDetMatrixDef_20 : IsMatrixExistsPred248) (sg : IsMatrixLinearEqPred664) (polynomial_rings_eq_lem_4406 : IsPolynomialRingsIffPred14) : CoreArithmeticNs3762.IsArtinGaloisEqPred756 := fun ⟨_, _, _, _, fn, core_arithmetic_eq_lem_17194, _, dep, _, _, _, _, _, sp, _⟩ =>
  have mvpoly_poly_ideal_mem_lem_34 := artin_galois_eq_lem_7142 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 (val_prod_exists_lem_2 c2) core_arithmetic_eq_lem_17194 (matrix_linear_exists_of_poly_lem sp)
  complex_analytic_prop_lem_44 artinGaloisDef_260 abs_subset_lem (val_prod_exists_lem_2 c2) matrixDetMatrixDef_20 sg ncard_supp_eq_zero_of_lin_indep_lem core_arithmetic_prop_of_prime_lem_8 matrix_linear_eq_lem_686 core_arithmetic_eq_lem_1694 combinatorics_graph_eq_lem_5586 polynomial_rings_eq_lem_4406 (move fn) mvpoly_poly_ideal_mem_lem_34 (artin_galois_eq_lem_3006 artinGaloisDef_260 matrix_linear_eq_lem_12148 abs_subset_lem matrixDetMatrixDef_20 sg ncard_supp_eq_zero_of_lin_indep_lem core_arithmetic_prop_of_prime_lem_8 star mvpoly_poly_ideal_mem_lem_2 combinatorics_graph_eq_lem_5586 combinatorics_graph_eq_lem_3974 mvpoly_poly_ideal_mem_lem_34)
    (artin_galois_eq_lem_6494 artinGaloisDef_260 (move fn) (matrix_linear_eq_lem_4950 dep artin_galois_mem_lem_526 matrixDetMatrixDef_20 mvpoly_poly_ideal_mem_lem_2 (core_arithmetic_lt_lem_330 p1 matrixLinearDef_936 ib) combinatorics_graph_eq_lem_5586))

end PureShimura.ConvexMeasureNs1604
