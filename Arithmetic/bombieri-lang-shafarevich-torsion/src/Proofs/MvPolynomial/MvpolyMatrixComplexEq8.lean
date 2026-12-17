import Proofs.Measure.MeasurableMeasureIntegral13
import Proofs.Matrix.MatrixDetLinearMapEq7
import Proofs.MvPolynomial.MvpolyMatrixLinearMap7
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open MvPolynomial (eval)
open aux_sym_4033
namespace aux_sym_7646.aux_sym_8701.AuxNs4480
variable {n N d : ℕ} {J : Type} {G ξ : J → aux_sym_7951 N}

theorem aux_sym_9307 (cl : complexDef_582) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (ξ j).IsHomogeneous d) {x η η' : E N} {a : ℂ} (a0 : a ≠ 0)
    (q : evalDef_23 G ξ x η) (q' : evalDef_23 G ξ (a • x) η') : ∃ b : ℂ, η' = a • η + b • x := by
  have t := AuxNs3741.aux_decl_380 h h' a0 q.2.1 q'.2.1
  obtain ⟨u, hu⟩ : ∃ u, u = a⁻¹ • η' - η := ⟨_, rfl⟩
  rw [← hu] at t
  have t' : aux_sym_3888 G x (a • u) = 0 := funext fun j => by
    refine Eq.trans ?_ ((congrArg (a * ·) (congrFun t j)).trans (mul_zero a))
    simp only [aux_sym_3888, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm a]
  have f := q'.2.2 _ (((((cl N J G x).2.2.2.2 d h q.1).2 a a0).2 _).2 t')
  have e := aux_sym_2679.aux_decl_130 a0 q.1.1 (a⁻¹ • η') u 0 0
  rw [zero_smul, add_zero, add_zero, smul_inv_smul₀ a0, f] at e
  have z : complexDef_530 x u u = 0 := (congrArg (aux_sym_2679.AuxStruct153 x x u) hu).trans ((map_sub _ _ _).trans (sub_eq_zero.2 (e.symm.trans (q.2.2 u t).symm)))
  obtain ⟨c, hc⟩ := not_forall.1 fun w => (aux_sym_2679.aux_sym_233 q.1.1 w).ne' z
  rw [not_not, hu] at hc
  refine ⟨-(a * c), ?_⟩
  rw [← smul_inv_smul₀ a0 η', eq_add_of_sub_eq (eq_neg_of_add_eq_zero_right hc), smul_add, smul_neg, smul_smul, neg_smul, add_comm]

theorem aux_sym_105 (o : AuxStruct47) {X : AuxNs6851 n} {ε : X.M → aux_sym_5046 N} {c c' : AuxStruct121 n X.M} {p p' : E n → E N} {z : X.M} (hc : complexDerivDef_28 c) (hc' : complexDerivDef_28 c')
    (q : aux_sym_5591 G ε c p z) (q' : aux_sym_5591 G ε c' p' z) {s s' a b : ℂ} {D D' : E N} (s0 : s ≠ 0) (h_step_51066 : s' ≠ 0)
    (e : s' • p' (c' z) = a • s • p (c z)) (e' : D' = a • D + b • s • p (c z)) :
    auxDef_3953 c' (c' z) (toP c (c z) (aux_decl_538 p (fun _ => s⁻¹ • D) (c z))) = aux_decl_538 p' (fun _ => s'⁻¹ • D') (c' z) := by
  obtain ⟨a1, -, a3, aux_sym_6438, -⟩ := o.D1 n X
  obtain ⟨-, t, r, r1, r2⟩ := (o.aux_sym_8729 n N 0 J _ G ε c c' p p' z).2 ((o.aux_sym_8729 n N 0 J _ G ε c c p p z).1 q).1 ((o.aux_sym_8729 n N 0 J _ G ε c' c p' p z).1 q').1
  have k : (c' ∘ c.symm) (c z) = c' z := congrArg c' (c.left_inv q.1)
  have i := q.2.self_of_nhds.1
  have w := r2.self_of_nhds.2
  rw [c.left_inv q.1] at w
  rw [w, smul_smul, smul_smul] at e
  have e2 := smul_left_injective ℂ (aux_sym_2679.nz i) e
  have f := ((o.aux_sym_2679 n N p (fun _ => s⁻¹ • D) _ i).2.2.2.2.2.2.2 p' (fun _ => s'⁻¹ • D') (c' ∘ c.symm) r (s'⁻¹ * (b * s))
    (by rw [k]; exact q'.2.self_of_nhds.1) t r1 (r2.mono fun _ a => a.2)).2 (by
      rw [e', smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_assoc]
      congr 2
      field_simp
      linear_combination -e2)
  rw [k] at f
  rw [f, (aux_sym_6438 c c' (a1 c hc).1 (a1 c' hc').1 z ⟨q.1, q'.1⟩).2.2.2.1]
  exact congrArg (aux_sym_79 c c' (c z)) (DFunLike.congr_fun (a3 c (a1 c hc).1 _ (c.map_source q.1)).2.1 _)
end aux_sym_7646.aux_sym_8701.AuxNs4480

namespace aux_sym_7646.aux_sym_8701
theorem aux_lem_1463 : AuxStruct47 → detComplexAnalyticDef → auxDef_8701 := by
  intro o pa σ J J' _ _ p U G G' P aux_sym_3836 G₁ g f₁ ga hg y m Z ε X ε₁ ψ v μ ν i₀ _ _ _ v₀ _
  have A := pa σ J J' p U G G' P aux_sym_3836 G₁ g f₁ ga hg y m
  suffices h : ∀ (i : Fin σ.r) (z : Z.M), ∃ w : E σ.n, ∀ x η β (c' : AuxStruct121 σ.n X.M) p₁ (s : ℂ), ε z = aux_sym_3763 x →
      evalDef_23 (G' y) (aux_sym_2737 σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → complexDerivDef_28 c' → aux_sym_5591 (G₁ y) ε₁ c' p₁ (ψ i z) →
      push P g β i (x, y) = s • p₁ (c' (ψ i z)) → auxDef_3953 c' (c' (ψ i z)) w =
        aux_decl_538 p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z)) by
    choose w hw using h
    exact ⟨w, fun z i => hw i z⟩
  intro i z
  by_contra n
  have n0 := not_exists.1 n 0
  simp only [not_forall] at n0
  obtain ⟨x, η, β, c, q, s, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, -⟩ := n0
  refine n ⟨toP c (c (ψ i z)) (aux_decl_538 q (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c (ψ i z))),
    fun x' η' β' c' q' s' aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 aux_sym_4226 => ?_⟩
  obtain ⟨a, a0, rfl⟩ := (((o.AuxNs3458 _ _ (G' y) x).2.2.2.1 a2.1.1).2.2 x' aux_sym_6691.1.1).1 (a1.symm.trans aux_sym_8407)
  obtain ⟨b, rfl⟩ := AuxNs4480.aux_sym_9307 o.AuxNs3458 i₀.form v₀.1 a0 a2 aux_sym_6691
  obtain ⟨a', b', e, e'⟩ := ((A x a2.1 β i a3).2.2 v η a2.2.1).2 β' a b a0 aux_sym_5404
  rw [aux_sym_1912] at e e'
  exact AuxNs4480.aux_sym_105 o aux_sym_6438 aux_sym_9087 aux_sym_6135 aux_sym_7089 (left_ne_zero_of_smul (aux_sym_1912.symm.trans_ne (A x a2.1 β i a3).2.1.1))
    (left_ne_zero_of_smul (aux_sym_4226.symm.trans_ne (A _ aux_sym_6691.1 β' i aux_sym_5404).2.1.1)) (aux_sym_4226.symm.trans e) e'
end aux_sym_7646.aux_sym_8701
