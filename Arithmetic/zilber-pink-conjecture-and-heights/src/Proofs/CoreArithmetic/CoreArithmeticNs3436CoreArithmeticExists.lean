import Proofs.PolynomialRings.CoreArithmeticNs3436PolynomialRingsNs2228

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.CoreArithmeticNs3436
open Matrix Complex Filter Topology PureShimura.MatrixLinearNs826.Ab
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (polynomial_rings_mem_lem_578)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) (H : PolynomialRingsNs2228) {k w r : ℕ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {T : CoreArithmeticNs3204 D} {β : matrixLinearDef_768 D.n} {e : CoreArithmeticNs1920 D.n ℝ}
  {θ η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {h h' : CoreArithmeticNs1920 D.n ℂ}

def Q (k : ℕ) (e : CoreArithmeticNs1920 D.n ℝ) (η θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (h : CoreArithmeticNs1920 D.n ℂ) (x : IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  ∃ T : CoreArithmeticNs3204 D, T.σ = .refl ℂ ∧ T.y = x ∧ K.CombinatoricsGraphNs80 T k η θ ∧ T.h * e.map ofReal = h * e.map ofReal

include H K in
theorem core_arithmetic_exists_lem_356 (cm : IsMatrixExistsPred68) (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (s : T.σ = .refl ℂ) {Γ : Subgroup (matrixLinearDef_768 D.n)} (i : Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 3) ≠ 0)
    (p : ∀ γ ∈ Γ, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 → ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, T.h * IsAbsPropPred2 D γ * e.map ofReal = IsAbsPropPred2 D β * T.h * e.map ofReal) :
    ∃ a, PolynomialRingsNs2040 D a ∧ coeff_deg_sum_mem_lem D a * e.map ofReal = T.h * e.map ofReal ∧ submoduleMatrixMatrixDef_2 a *ᵥ T.y = T.y' := by
  obtain ⟨c, a1, a2, a3, polynomial_rings_le_lem_1128, -⟩ := (H.det_deriv_eq_lem_6 D K T).2.2.2.2.2.2.1
  rw [s] at a1 polynomial_rings_le_lem_1128
  replace polynomial_rings_le_lem_1128 : c.h = T.h⁻¹ := polynomial_rings_le_lem_1128
  have u := T.ok.2.2.1.1
  have z : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, IsAbsPropPred2 D γ * e.map ofReal = e.map ofReal * IsAbsPropPred2 D γ := fun γ m => matrix_eq_lem_1614 γ ▸ polynomial_rings_eq_lem_5644 K H T matrix_linear_eq_lem_2184 (polynomial_rings_eq_lem_7220 H m)
  obtain ⟨a, q, p1, p2⟩ := cm D e c Γ matrix_linear_eq_lem_2184 a1 (combinatoricsGraphDef_12 H matrix_linear_eq_lem_2184 a1) i fun γ m => (p γ m.1 m.2).imp fun β b => ⟨b.1, calc
    _ = T.h⁻¹ * (T.h * IsAbsPropPred2 D γ * e.map ofReal) * T.h⁻¹ := by rw [polynomial_rings_le_lem_1128, mul_assoc T.h, nonsing_inv_mul_cancel_left _ _ u, z γ m.2]
    _ = _ := by rw [b.2, mul_assoc (IsAbsPropPred2 D β), combinatoricsGraphDef_12 H matrix_linear_eq_lem_2184 s, ← mul_assoc (IsAbsPropPred2 D β), mul_assoc T.h⁻¹,
      mul_nonsing_inv_cancel_right _ _ u, z β b.1, ← mul_assoc, ← polynomial_rings_le_lem_1128, combinatoricsGraphDef_12 H matrix_linear_eq_lem_2184 a1]⟩
  have q' := ((H.el D).2.1 a q).1
  have core_arithmetic_le_lem_4728 := MatrixLinearNs826.K.matrix_det_eq_lem_346 q.1
  replace p1 : e.map ofReal * coeff_deg_sum_mem_lem D a = _ := (Matrix.map_mul (f := ofRealHom)).symm.trans p1
  refine ⟨_, q', ?_, by rw [← a3, ← p2, mulVec_mulVec, mul_eq_one_comm.1 core_arithmetic_le_lem_4728, one_mulVec, a2]⟩
  have core_arithmetic_le_lem_2850 : coeff_deg_sum_mem_lem D a * coeff_deg_sum_mem_lem D a⁻¹ = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans
    ((congrArg (·.map ofReal) core_arithmetic_le_lem_4728).trans (Matrix.map_one _ ofReal_zero ofReal_one))
  rw [← mul_one (T.h * _), ← core_arithmetic_le_lem_2850, ← mul_assoc, mul_assoc T.h, p1, polynomial_rings_le_lem_1128, ← mul_assoc, combinatoricsGraphDef_12 H matrix_linear_eq_lem_2184 s, mul_nonsing_inv_cancel_right _ _ u,
    polynomial_rings_eq_lem_5644 K H T matrix_linear_eq_lem_2184 q']

variable {K} (B : ComplexAnalyticNs18 3 k θ)
include H B
theorem MatrixLinearNs2798 (s : T.σ = .refl ℂ) (j : K.CombinatoricsGraphNs80 T k η θ) : ∀ᶠ x in 𝓝[D.X] T.y, Q K k e η θ T.h x := by
  obtain ⟨t, p⟩ := (H.det_deriv_eq_lem_6 D K T).2.2.2.2.2.2.2.2.1 s
  filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually ((H.artinGaloisDef_132 D K _ T.ok.2.2.1 _ T.ok.1 _ t).2.1 _
    self_mem_nhdsWithin), eventually_all.2 fun i => eventually_eventually_nhdsWithin.2 ((p _ _ _).1 (j i)).2,
    self_mem_nhdsWithin] with x a b hx
  obtain ⟨d, d1, d2, -, core_arithmetic_le_lem_3474, -, matrix_eq_zero_lem_198⟩ := mk K H T T.ok.2.2.1 hx (a T.ok.2.2.1).1 (H.det_deriv_eq_lem_6 D K T).1
  exact ⟨d, d1, d2, fun i => matrix_eq_zero_lem_198 _ _ _ (artin_galois_prop_lem_1672 H (B.2.2.1 i).1 (a T.ok.2.2.1).2) (b i), by rw [core_arithmetic_le_lem_3474]⟩
theorem shift (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (a : Q K k e η θ h x) (b : Q K k e η θ h' x) (p : Q K k e η θ h y) : Q K k e η θ h' y := by
  obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := a
  obtain ⟨d, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := b
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := p
  obtain ⟨β, m, -, q, -⟩ := polynomial_rings_iff_lem_176 H B matrix_linear_eq_lem_2184 matrix_linear_eq_lem_12938 (d1.trans c1.symm) (d2.trans c2.symm) d3
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, -, u4, h_lt_hyp_1872⟩ := post K H T (polynomial_rings_eq_lem_7220 H m)
  exact ⟨u, u1.trans t1, core_arithmetic_eq_lem_20322.trans t2, fun i => (h_lt_hyp_1872 _ _ _ (B.2.2.1 i).1).2 (matrix_linear_eq_lem_4650 H (matrix_linear_le_lem_2088 i) (fun _ _ => rfl) fun x hx => by
    rw [matrix_exists_lem_174, core_arithmetic_mem_lem_912 H.cn (B.2.2.1 i) m hx]), by rw [u4, matrix_eq_lem_1614, mul_assoc, matrix_linear_lt_lem_352, ← core_arithmetic_le_lem_3474, q c1, mul_assoc, combinatoricsGraphDef_634]⟩
theorem const (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (a : ∀ x ∈ D.X, ∃ T : CoreArithmeticNs3204 D, T.σ = .refl ℂ ∧ T.y = x ∧ K.CombinatoricsGraphNs80 T k η θ) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    Q K k e η θ h x → Q K k e η θ h y :=
  isPreconnected_connectedComponentIn.induction₂' (fun x y => Q K k e η θ h x → Q K k e η θ h y) (fun x hx => by
    obtain ⟨T, t1, rfl, matrix_linear_le_lem_2088⟩ := a x hx
    exact (MatrixLinearNs2798 H B t1 matrix_linear_le_lem_2088).mono fun y p => ⟨fun q => shift H B matrix_linear_eq_lem_2184 ⟨T, t1, rfl, matrix_linear_le_lem_2088, rfl⟩ q p,
      fun q => shift H B matrix_linear_eq_lem_2184 p q ⟨T, t1, rfl, matrix_linear_le_lem_2088, rfl⟩⟩) (fun _ _ _ _ _ _ p q => q ∘ p) hx hy

omit B in
theorem core_arithmetic_eq_lem_5058 (la : IsPolynomialRingsExistsPred70) (cm : IsMatrixExistsPred68) : IsSchemesCurvesExistsPred116 := by
  intro D K k r θ B e c matrix_linear_eq_lem_2184 he IsDerivExistsPred14 t
  refine ⟨fun j f m => ⟨?_, ?_⟩, fun g d q s p diff_matrix_det_eq_lem => ?_⟩
  · exact (up H B IsDerivExistsPred14 (fun x hx => (t x hx).2) (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  · exact (ideal_prime_eq_zero_lem H B IsDerivExistsPred14 t (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  obtain ⟨η, e1, e2⟩ := up H B IsDerivExistsPred14 (fun x hx => (t x hx).2) (fun _ => dvd_rfl) fun i => combinatorics_graph_eq_lem_1170 (K := K) H B dvd_rfl (polynomial_rings_exists_lem_108 H B i) q
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706⟩ := polynomial_rings_iff_lem_512 K H q s p
  have artinGaloisDef_534 : K.CombinatoricsGraphNs80 T k (fun y i => η i y) θ := fun i => (matrix_linear_prop_lem_1706 _ _ _ _ (diff_matrix_det_eq_lem i)).2 (e1 i).2
  obtain ⟨Γ, i, hΓ⟩ := artin_galois_exists_of_submodule_lem H fun i => (e1 i).1
  obtain ⟨a, matrix_linear_prop_lem_860, a1, a2⟩ := core_arithmetic_exists_lem_356 K H cm matrix_linear_eq_lem_2184 t1 i fun γ m abelian_heights_eq_lem_2914 => by
    obtain ⟨v, v1, v2, v3, matrix_linear_le_lem_1238⟩ := const H B matrix_linear_eq_lem_2184 (fun x hx => by
      obtain ⟨c', ⟨c1, c2, -⟩, combinatoricsGraphDef_634⟩ := e2 x hx
      obtain ⟨d', d1, d2, d3⟩ := (t _ ((mvpoly_poly_tot_deg_exists_lem_18 H q).2 _ c'.ok.1)).1
      obtain ⟨T, t1, t2, -, -, -, matrix_linear_prop_lem_1706⟩ := polynomial_rings_iff_lem_512 K H q (d1.trans c1.symm) d2
      exact ⟨T, t1, t2.trans c2, fun i => (matrix_linear_prop_lem_1706 _ _ _ _ (d3 i)).2 (combinatoricsGraphDef_634 i)⟩) T.ok.1 ((mvpoly_poly_tot_deg_exists_lem_18 H (polynomial_rings_eq_lem_7220 H abelian_heights_eq_lem_2914)).2 _ T.ok.1) ⟨T, t1, rfl, artinGaloisDef_534, rfl⟩
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322, -, u4, -, h_eq_hyp_2792⟩ := pre K H (polynomial_rings_eq_lem_7220 H abelian_heights_eq_lem_2914) T.ok.1 v2
    obtain ⟨β, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, -⟩ := polynomial_rings_iff_lem_176 H B matrix_linear_eq_lem_2184 artinGaloisDef_534 (u1.trans (v1.trans t1.symm)) core_arithmetic_eq_lem_20322 fun i =>
      matrix_linear_eq_lem_4650 H (h_eq_hyp_2792 _ _ _ (v3 i)) (fun x hx => by rw [matrix_exists_lem_174]; exact hΓ γ m i x hx) fun _ _ => rfl
    exact ⟨β, mvpoly_poly_eq_lem_1986, by rw [← polynomial_rings_eq_lem_4406 t1, u4, ← matrix_eq_lem_1614, mul_assoc, mul_assoc, polynomial_rings_eq_lem_5644 K H T matrix_linear_eq_lem_2184 (polynomial_rings_eq_lem_7220 H abelian_heights_eq_lem_2914), ← mul_assoc, ← mul_assoc, matrix_linear_le_lem_1238]⟩
  have ch := (H.tensor_liouville_eq_lem D e matrix_linear_eq_lem_2184).2.2.1 c he
  have l1 : K.lam T ^ k = 1 := mul_right_cancel₀ (pow_ne_zero k (H.det_deriv_eq_lem_6 D K c).1) (by
    rw [← mul_pow, matrix_linear_eq_lem_12402, one_mul]
    exact la D K k r θ B _ θ (fun x hx => (t x hx).2) _ d _ c ⟨s, rfl, diff_matrix_det_eq_lem⟩ ⟨rfl, rfl, IsDerivExistsPred14⟩)
  refine ⟨a, matrix_linear_prop_lem_860, by rw [← t2, a2, matrix_linear_le_lem_2088], by rw [← matrix_linear_lt_lem_352, mul_assoc, mul_assoc, ch, ← mul_assoc, ← mul_assoc, a1], fun j f f' J =>
    (matrix_linear_prop_lem_1706 _ _ _ _ J).1 ((((H.det_deriv_eq_lem_6 D K T).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨matrix_linear_le_lem_2088 ▸ (artinGaloisDef_1574 H J).2.1,
      eventually_mem_nhdsWithin.mono fun x hx => ?_⟩)⟩
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ((H.tensor_liouville_eq_lem D e matrix_linear_eq_lem_2184).2.2.2 x hx).1 _ _ a1
  rw [pow_mul, l1, one_pow, one_smul, ← polynomial_rings_exists_lem_766 K H matrix_linear_prop_lem_860 hx, diff_on_diff_eq_lem_22, diff_on_diff_eq_lem_22, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38]

omit H B in
theorem cont_mem_lem_26 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (artinGaloisDef_132 : IsArtinGaloisEqPred1432) (det_deriv_eq_lem_6 : IsBijIffPred) (tensor_liouville_eq_lem : IsPolynomialRingsEventuallyPred8) (it : IsDiffAnalyticSubmoduleNeZeroPred) (rk : IsMvpolyPolyExistsPred36) (un : MatrixStruct100) (mvpoly_poly_le_of_submodule_lem : IsPolynomialRingsExistsPred372) (matrixLinearDef_486 : IsMatrixLinearExistsPred546) (el : IsAbsExistsPred82)
    (la : IsPolynomialRingsExistsPred70) (cm : IsMatrixExistsPred68) : IsSchemesCurvesExistsPred116 := core_arithmetic_eq_lem_5058 ⟨cn, artinGaloisDef_132, det_deriv_eq_lem_6, tensor_liouville_eq_lem, it, rk, un, mvpoly_poly_le_of_submodule_lem, matrixLinearDef_486, el⟩ la cm

end PureShimura.MatrixLinearNs826.CoreArithmeticNs3436
