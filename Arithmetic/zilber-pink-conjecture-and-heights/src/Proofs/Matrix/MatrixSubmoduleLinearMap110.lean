import Proofs.Matrix.MatrixSubmoduleLinIndep19
import Proofs.Matrix.MatrixLinearMapRingHom12

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace aux_sym_6671.N.MatrixSubmoduleNs11
open Matrix Filter Topology aux_sym_6671.AuxStruct54 NormedSpace aux_sym_6671.L
open Complex hiding exp

theorem aux_sym_110 {𝔸 E F : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ₗ[ℝ] 𝔸) (c : 𝔸 →ₗ[ℝ] F) :
    HasStrictFDerivAt (fun z => c (exp (a z))) (c ∘ₗ a).toContinuousLinearMap 0 := by
  have h : HasStrictFDerivAt exp (1 : 𝔸 →L[ℝ] 𝔸) (a.toContinuousLinearMap 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  exact c.toContinuousLinearMap.hasStrictFDerivAt.comp 0 (h.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)
def aux_decl_230 (n : ℕ) : aux_sym_5046 n ℝ →ₗ[ℝ] aux_sym_6047 n where
  toFun A := A.map ofReal
  map_add' _ _ := funext₂ fun _ _ => ofReal_add _ _
  map_smul' _ _ := funext₂ fun _ _ => ofReal_mul _ _
section
open scoped Matrix.Norms.Operator
theorem aux_sym_4918 {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] aux_sym_5046 n ℝ) :
    HasStrictFDerivAt (fun z => aux_decl_230 n (exp (a z))) (aux_decl_230 n ∘ₗ a).toContinuousLinearMap 0 := aux_sym_110 a (aux_decl_230 n)
theorem aux_lem_23175 {n : ℕ} (A : aux_sym_5046 n ℝ) : (exp A).map ofReal = exp (A.map ofReal) :=
  map_exp (ofRealHom.mapMatrix (m := Fin n)) (continuous_id.matrix_map continuous_ofReal) A
end

theorem aux_sym_10587 {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] aux_sym_5046 n ℝ)
    (b : E →ₗ[ℝ] aux_sym_3583 n ℂ) {Φ : aux_sym_6047 n → aux_sym_3583 n ℂ} {g : aux_sym_6047 n} (e1 : aux_decl_230 n (exp (a 0)) = g) (aux_sym_5420 : AnalyticAt ℂ Φ g)
    (s : ∀ ξ, ∃ p, fderiv ℂ Φ g (aux_decl_230 n (a p)) + b p = ξ) : Tendsto (fun p => aux_decl_230 n (exp (a p))) (𝓝 0) (𝓝 g) ∧
      ∀ U ∈ 𝓝 (0 : E), (fun p => Φ (aux_decl_230 n (exp (a p))) + b p) '' U ∈ 𝓝 (Φ g) := by
  subst e1
  have k := aux_sym_4918 a
  have := FiniteDimensional.complete ℝ E
  have d : HasStrictFDerivAt (fun p => Φ (aux_decl_230 n (exp (a p))) + b p) _ 0 :=
    ((aux_sym_5420.hasStrictFDerivAt.restrictScalars ℝ).comp 0 k).add b.toContinuousLinearMap.hasStrictFDerivAt
  refine ⟨k.continuousAt.tendsto, fun U u => ?_⟩
  have e := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 s)
  rw [b.map_zero, add_zero] at e
  rw [← e]
  exact image_mem_map u

section
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X)
include hy
theorem aux_decl_233 : D.pm y * D.aux_sym_905 y = -I • D.pm y := by
  have aux_sym_10146 : D.aux_sym_905 y ^ 3 = -D.aux_sym_905 y := complex_eq_lem_155 (connectedComponentIn_subset _ _ hy)
  rw [pm, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, aux_sym_10146, ← pow_two, smul_comm (-I), smul_sub (-I), smul_smul,
    neg_mul, I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
theorem aux_decl_287 : D.pm y * (1 - D.pm y) = 0 := by
  nth_rw 2 [pm]
  rw [mul_sub, mul_one, mul_smul_comm, mul_sub, mul_smul_comm, pow_two, ← mul_assoc, aux_decl_233 hy, smul_mul_assoc, aux_decl_233 hy, smul_smul,
    smul_smul, ← sub_smul, smul_smul, neg_mul_neg, mul_neg, I_mul_I]
  norm_num
theorem aux_sym_838 {s : aux_sym_3583 D.n ℝ} {ξ : aux_sym_3583 D.n ℂ} (e : aux_sym_1028 D ℝ y (((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im) - s) = 0) :
    D.pm y *ᵥ ξ = D.pm y *ᵥ aux_sym_135 s := by
  have aux_sym_6682 : ∀ u v : aux_sym_3583 D.n ℝ, aux_sym_135 (u - v) = aux_sym_135 u - aux_sym_135 v := fun u v => funext fun _ => ofReal_sub _ _
  have e2 := congrArg (fun v => D.pm y *ᵥ aux_sym_135 v) e
  have aux_sym_7858 : aux_sym_135 (fun i => (ξ i).re) = ξ - I • aux_sym_135 fun i => (ξ i).im := funext fun i =>
    eq_sub_of_add_eq ((congrArg (_ + ·) (mul_comm _ _)).trans (re_add_im (ξ i)))
  have aux_sym_755 : ∀ v, D.pm y *ᵥ aux_sym_135 (ad D.L ℝ y *ᵥ v) = -I • D.pm y *ᵥ aux_sym_135 v := fun v => by
    rw [eq_of_matrix_lem_759, ← complex_eq_lem_106, mulVec_mulVec, ← smul_mulVec, ← aux_decl_233 hy, aux_sym_905]
  simp only [aux_sym_1028] at e2
  rwa [aux_sym_755, show aux_sym_135 (0 : aux_sym_3583 D.n ℝ) = 0 from rfl, mulVec_zero, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero), aux_sym_6682, aux_sym_6682,
    mulVec_sub, mulVec_sub, aux_sym_755, aux_sym_7858, mulVec_sub, mulVec_smul, neg_smul, sub_neg_eq_add, sub_add_cancel, sub_eq_zero] at e2
theorem inj (ch : aux_sym_8136) (aux_sym_1524 : auxDef_11238) {x x' : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) (hx' : x' ∈ D.X) {η : aux_sym_3583 D.n ℂ}
    (e : D.co y x' + (1 - D.pm y) *ᵥ η = D.co y x) : x = x' := by
  have c2 := ((ch D).1 y hy).2
  obtain ⟨-, a1, -, a2⟩ := (aux_sym_1524 D).2.2 y hy
  have aux_sym_647 := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, (c2 _ hx').1, (c2 x hx).1, mulVec_mulVec, aux_decl_287 hy, zero_mulVec, add_zero] at aux_sym_647
  have t : D.aux_sym_1065 (D.co y x') y x := by rw [aux_sym_647]; exact (c2 x hx).2.1
  exact (a2 _ _ ((aux_sym_1524 D).1 _ (a1 _ (c2 _ hx').1)) (c2 _ hx').2.1).1 x t
theorem aux_sym_8472 (ch : aux_sym_8136) (aux_sym_1524 : auxDef_11238) (Z : aux_sym_3583 D.n ℝ) {ξ : aux_sym_3583 D.n ℂ} (h : AuxNs120 D ((exp (ad D.L ℝ Z)).map ofReal) →
    ∃ y' ∈ Set.univ, complexDef_122 D ((exp (ad D.L ℝ Z)).map ofReal) y y' ∧ D.co y y' = ξ) : D.co y (exp (ad D.L ℝ Z) *ᵥ y) = ξ := by
  have A : AuxNs120 D ((exp (ad D.L ℝ Z)).map ofReal) := by
    rw [aux_lem_23175, ← complex_eq_lem_106]; exact ⟨isUnit_det_of_right_inverse (exp_eq_lem_88 _), exp_lem_16 _⟩
  obtain ⟨y', -, t1, t2⟩ := h A
  rw [(((aux_sym_1524 D).2.2 y hy).2.2.2 _ y' A t1).1 _ ⟨((ch D).2 Z).2 y hy, by rw [eq_of_matrix_lem_759, sub_self, mulVec_zero]⟩, t2]
end

theorem aux_decl_367 (ch : aux_sym_8136) (aux_sym_1524 : auxDef_11238) (aux_sym_1032 : auxDef_13518) (D : AuxStruct54) (S : Submodule ℝ (aux_sym_3583 D.n ℝ)) {y} (hy : y ∈ D.X)
    (h : ∀ v, ∃ s ∈ S, aux_sym_1028 D ℝ y (v - s) = 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y := by
  obtain ⟨Φ, aux_sym_5420, aux_sym_10781, o⟩ := aux_sym_1032 D y hy y hy
  obtain ⟨a, ha⟩ : ∃ a : S × aux_sym_3583 D.n ℂ →ₗ[ℝ] aux_sym_5046 D.n ℝ, ∀ p, a p = ad D.L ℝ p.1 :=
    ⟨aux_sym_5248 D.L ℝ ∘ₗ S.subtype ∘ₗ LinearMap.fst ℝ _ _, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : S × aux_sym_3583 D.n ℂ →ₗ[ℝ] aux_sym_3583 D.n ℂ, ∀ p, b p = (1 - D.pm y) *ᵥ p.2 :=
    ⟨(1 - D.pm y).mulVecLin.restrictScalars ℝ ∘ₗ LinearMap.snd ℝ _ _, fun _ => rfl⟩
  have e1 : aux_decl_230 D.n (exp (a 0)) = (1 : aux_sym_5046 D.n ℂ) := by
    rw [map_zero, NormedSpace.exp_zero]; exact Matrix.map_one _ ofReal_zero ofReal_one
  obtain ⟨t, u⟩ := aux_sym_10587 a b e1 aux_sym_5420 fun ξ => by
    obtain ⟨s, hs, e⟩ := h ((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im)
    refine ⟨(⟨s, hs⟩, ξ), ?_⟩
    rw [ha, hb, show aux_decl_230 D.n (ad D.L ℝ s) = ad D.L ℂ (aux_sym_135 s) from (complex_eq_lem_106 s).symm, aux_sym_10781 _ rfl, ← aux_sym_838 hy e, sub_mulVec, one_mulVec,
      add_sub_cancel]
  have q : ∀ᶠ p in 𝓝 (0 : S × aux_sym_3583 D.n ℂ), D.co y (exp (ad D.L ℝ p.1) *ᵥ y) = Φ (aux_decl_230 D.n (exp (a p))) :=
    (t.eventually (o _ univ_mem)).mono fun p hp => by
      rw [ha] at hp ⊢
      exact aux_sym_8472 hy ch aux_sym_1524 _ hp
  have z : Φ (1 : aux_sym_5046 D.n ℂ) = D.co y y := by
    rw [← e1, ← q.self_of_nhds, Prod.fst_zero, ZeroMemClass.coe_zero, aux_eq_zero_lem_1359, NormedSpace.exp_zero, one_mulVec]
  replace u := u _ (q.and (continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
    (show ‖(0 : S)‖ < ε by simpa using ε0)))
  rw [z] at u
  filter_upwards [((ch D).1 y hy).1 y hy u, self_mem_nhdsWithin] with x hx aux_sym_3582
  obtain ⟨p, ⟨x1, aux_sym_9368⟩, aux_sym_9616⟩ := hx
  exact ⟨p.1, p.1.2, aux_sym_9368, inj hy ch aux_sym_1524 aux_sym_3582 (((ch D).2 p.1).2 y hy) (η := p.2) (by rw [x1, ← hb]; exact aux_sym_9616)⟩

theorem aux_sym_9393 : auxDef_1240 := by
  intro ch aux_sym_1524 aux_sym_1032 _ D S h
  refine ⟨fun y hy ε => aux_decl_367 ch aux_sym_1524 aux_sym_1032 D S hy (h y hy), fun p hp x hx y hy =>
    isPreconnected_connectedComponentIn.induction₂' (fun x y => p x → p y) (fun x hx => ?_)
      (fun _ _ _ _ _ _ a b => b ∘ a) hx hy⟩
  filter_upwards [aux_decl_367 ch aux_sym_1524 aux_sym_1032 D S hx (h x hx) one_pos, self_mem_nhdsWithin] with y ⟨Z, z, _, e⟩ aux_sym_4298
  refine ⟨fun a => e ▸ hp x hx Z z a, fun a => ?_⟩
  have := hp y aux_sym_4298 _ (neg_mem z) a
  rwa [e, mulVec_mulVec, aux_eq_lem_14178, mul_eq_one_comm.1 (exp_eq_lem_88 _), one_mulVec] at this

end aux_sym_6671.N.MatrixSubmoduleNs11
