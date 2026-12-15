import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
import Proofs.MatrixLinear.MatrixLinearNs766CoreArithmeticEq
import Proofs.PolynomialRings.CoreArithmeticNs3214MvpolyPolyCoeff
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open MvPolynomial (eval)
open SmoothHypersurfaces
namespace ProjectiveVarieties.CoreArithmeticNs3214.PolynomialRingsNs1538
variable {n N d : ℕ} {J : Type} {G ξ : J → MatrixLinearNs2040 N}

theorem matrix_linear_prop_lem_2132 (cl : IsMvpolyPolyCompactIffPred) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (ξ j).IsHomogeneous d) {x η η' : E N} {a : ℂ} (a0 : a ≠ 0)
    (q : IsConvexMeasureEqZeroPred20 G ξ x η) (q' : IsConvexMeasureEqZeroPred20 G ξ (a • x) η') : ∃ b : ℂ, η' = a • η + b • x := by
  have t := PolynomialRingsNs1272.deriv_sum_eq_zero_lem h h' a0 q.2.1 q'.2.1
  obtain ⟨u, hu⟩ : ∃ u, u = a⁻¹ • η' - η := ⟨_, rfl⟩
  rw [← hu] at t
  have t' : derivSumDef_2 G x (a • u) = 0 := funext fun j => by
    refine Eq.trans ?_ ((congrArg (a * ·) (congrFun t j)).trans (mul_zero a))
    simp only [derivSumDef_2, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm a]
  have f := q'.2.2 _ (((((cl N J G x).2.2.2.2 d h q.1).2 a a0).2 _).2 t')
  have e := MatrixLinearNs766.core_arithmetic_eq_lem_90 a0 q.1.1 (a⁻¹ • η') u 0 0
  rw [zero_smul, add_zero, add_zero, smul_inv_smul₀ a0, f] at e
  have z : tensorLiouvilleDef_162 x u u = 0 := (congrArg (MatrixLinearNs766.ArtinGaloisNs1316 x x u) hu).trans ((map_sub _ _ _).trans (sub_eq_zero.2 (e.symm.trans (q.2.2 u t).symm)))
  obtain ⟨c, hc⟩ := not_forall.1 fun w => (MatrixLinearNs766.nat_deg_exists_lem_2 q.1.1 w).ne' z
  rw [not_not, hu] at hc
  refine ⟨-(a * c), ?_⟩
  rw [← smul_inv_smul₀ a0 η', eq_add_of_sub_eq (eq_neg_of_add_eq_zero_right hc), smul_add, smul_neg, smul_smul, neg_smul, add_comm]

theorem IsCoreArithmeticEqPred2 (o : MatrixLinearStruct34) {X : MatrixLinearNs2890 n} {ε : X.M → CoreArithmeticNs1920 N} {c c' : ComplexAnalyticNs64 n X.M} {p p' : E n → E N} {z : X.M} (hc : IsDiffMemPred c) (hc' : IsDiffMemPred c')
    (q : ConvexMeasureNs1122 G ε c p z) (q' : ConvexMeasureNs1122 G ε c' p' z) {s s' a b : ℂ} {D D' : E N} (s0 : s ≠ 0) (h_step_hyp_57694 : s' ≠ 0)
    (e : s' • p' (c' z) = a • s • p (c z)) (e' : D' = a • D + b • s • p (c z)) :
    convexMeasureDef_260 c' (c' z) (toP c (c z) (tensorLiouvilleDef_46 p (fun _ => s⁻¹ • D) (c z))) = tensorLiouvilleDef_46 p' (fun _ => s'⁻¹ • D') (c' z) := by
  obtain ⟨a1, -, a3, polynomial_rings_le_lem_1128, -⟩ := o.D1 n X
  obtain ⟨-, t, r, r1, r2⟩ := (o.PolynomialRingsNs1846 n N 0 J _ G ε c c' p p' z).2 ((o.PolynomialRingsNs1846 n N 0 J _ G ε c c p p z).1 q).1 ((o.PolynomialRingsNs1846 n N 0 J _ G ε c' c p' p z).1 q').1
  have k : (c' ∘ c.symm) (c z) = c' z := congrArg c' (c.left_inv q.1)
  have i := q.2.self_of_nhds.1
  have w := r2.self_of_nhds.2
  rw [c.left_inv q.1] at w
  rw [w, smul_smul, smul_smul] at e
  have e2 := smul_left_injective ℂ (MatrixLinearNs766.nz i) e
  have f := ((o.MatrixLinearNs766 n N p (fun _ => s⁻¹ • D) _ i).2.2.2.2.2.2.2 p' (fun _ => s'⁻¹ • D') (c' ∘ c.symm) r (s'⁻¹ * (b * s))
    (by rw [k]; exact q'.2.self_of_nhds.1) t r1 (r2.mono fun _ a => a.2)).2 (by
      rw [e', smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_assoc]
      congr 2
      field_simp
      linear_combination -e2)
  rw [k] at f
  rw [f, (polynomial_rings_le_lem_1128 c c' (a1 c hc).1 (a1 c' hc').1 z ⟨q.1, q'.1⟩).2.2.2.1]
  exact congrArg (mvpoly_poly_eq_lem_4 c c' (c z)) (DFunLike.congr_fun (a3 c (a1 c hc).1 _ (c.map_source q.1)).2.1 _)
end ProjectiveVarieties.CoreArithmeticNs3214.PolynomialRingsNs1538

namespace ProjectiveVarieties.CoreArithmeticNs3214
theorem polynomial_rings_eq_lem_290 : MatrixLinearStruct34 → IsAnalyticDetIffPred → IsConvexMeasureExistsPred100 := by
  intro o pa σ J J' _ _ p U G G' P IsNormLePred22 G₁ g f₁ ga hg y m Z ε X ε₁ ψ v μ ν i₀ _ _ _ v₀ _
  have A := pa σ J J' p U G G' P IsNormLePred22 G₁ g f₁ ga hg y m
  suffices h : ∀ (i : Fin σ.r) (z : Z.M), ∃ w : E σ.n, ∀ x η β (c' : ComplexAnalyticNs64 σ.n X.M) p₁ (s : ℂ), ε z = matrix_linear_iff_of_submodule_lem_24 x →
      IsConvexMeasureEqZeroPred20 (G' y) (derivCoeffSumDef σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → IsDiffMemPred c' → ConvexMeasureNs1122 (G₁ y) ε₁ c' p₁ (ψ i z) →
      push P g β i (x, y) = s • p₁ (c' (ψ i z)) → convexMeasureDef_260 c' (c' (ψ i z)) w =
        tensorLiouvilleDef_46 p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z)) by
    choose w hw using h
    exact ⟨w, fun z i => hw i z⟩
  intro i z
  by_contra n
  have n0 := not_exists.1 n 0
  simp only [not_forall] at n0
  obtain ⟨x, η, β, c, q, s, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, -⟩ := n0
  refine n ⟨toP c (c (ψ i z)) (tensorLiouvilleDef_46 q (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c (ψ i z))),
    fun x' η' β' c' q' s' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 val_fld_2500 => ?_⟩
  obtain ⟨a, a0, rfl⟩ := (((o.MatrixLinearNs1394 _ _ (G' y) x).2.2.2.1 a2.1.1).2.2 x' polynomial_rings_eq_lem_4406.1.1).1 (a1.symm.trans mvpoly_poly_eq_lem_1986)
  obtain ⟨b, rfl⟩ := PolynomialRingsNs1538.matrix_linear_prop_lem_2132 o.MatrixLinearNs1394 i₀.form v₀.1 a0 a2 polynomial_rings_eq_lem_4406
  obtain ⟨a', b', e, e'⟩ := ((A x a2.1 β i a3).2.2 v η a2.2.1).2 β' a b a0 polynomial_rings_eq_lem_3516
  rw [polynomial_rings_exists_lem_148] at e e'
  exact PolynomialRingsNs1538.IsCoreArithmeticEqPred2 o polynomial_rings_le_lem_1128 polynomial_rings_exists_lem_690 polynomial_rings_le_lem_1056 core_arithmetic_le_lem_4402 (left_ne_zero_of_smul (polynomial_rings_exists_lem_148.symm.trans_ne (A x a2.1 β i a3).2.1.1))
    (left_ne_zero_of_smul (val_fld_2500.symm.trans_ne (A _ polynomial_rings_eq_lem_4406.1 β' i polynomial_rings_eq_lem_3516).2.1.1)) (val_fld_2500.symm.trans e) e'
end ProjectiveVarieties.CoreArithmeticNs3214
