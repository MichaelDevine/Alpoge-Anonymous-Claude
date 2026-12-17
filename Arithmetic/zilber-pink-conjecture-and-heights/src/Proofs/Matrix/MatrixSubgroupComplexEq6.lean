import Proofs.MvPolynomial.MvpolyPolyMatrixDefs6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxStruct292
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_2962.Ab
open aux_sym_10665 (aux_sym_364)
open aux_sym_10665.P (aux_sym_9938)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)
variable {D : AuxStruct54} (K : AuxStruct76 D) (H : aux_sym_10496) {k w r : ℕ} {x y : aux_sym_3583 D.n ℝ} {T : aux_sym_8668 D} {β : aux_sym_5527 D.n} {e : aux_sym_5046 D.n ℝ}
  {θ η : aux_sym_3583 D.n ℝ → Fin r → ℂ} {h h' : aux_sym_5046 D.n ℂ}

def Q (k : ℕ) (e : aux_sym_5046 D.n ℝ) (η θ : aux_sym_3583 D.n ℝ → Fin r → ℂ) (h : aux_sym_5046 D.n ℂ) (x : aux_sym_3583 D.n ℝ) : Prop :=
  ∃ T : aux_sym_8668 D, T.σ = .refl ℂ ∧ T.y = x ∧ K.aux_sym_733 T k η θ ∧ T.h * e.map ofReal = h * e.map ofReal

include H K in
theorem eq_of_subgroup_complex_lem_3 (cm : auxDef_4475) (aux_sym_1889 : submoduleDef_111 D e) (s : T.σ = .refl ℂ) {Γ : Subgroup (aux_sym_5527 D.n)} (i : Γ.relIndex (D.aux_sym_5807 3) ≠ 0)
    (p : ∀ γ ∈ Γ, γ ∈ D.aux_sym_5807 3 → ∃ β ∈ D.aux_sym_5807 3, T.h * aux_sym_364 D γ * e.map ofReal = aux_sym_364 D β * T.h * e.map ofReal) :
    ∃ a, aux_sym_9710 D a ∧ aux_decl_38 D a * e.map ofReal = T.h * e.map ofReal ∧ aux_sym_4062 a *ᵥ T.y = T.y' := by
  obtain ⟨c, a1, a2, a3, aux_sym_6438, -⟩ := (H.aux_sym_7353 D K T).2.2.2.2.2.2.1
  rw [s] at a1 aux_sym_6438
  replace aux_sym_6438 : c.h = T.h⁻¹ := aux_sym_6438
  have u := T.ok.2.2.1.1
  have z : ∀ γ ∈ D.aux_sym_5807 3, aux_sym_364 D γ * e.map ofReal = e.map ofReal * aux_sym_364 D γ := fun γ m => aux_eq_lem_8680 γ ▸ aux_sym_8398 K H T aux_sym_1889 (aux_lem_32371 H m)
  obtain ⟨a, q, p1, p2⟩ := cm D e c Γ aux_sym_1889 a1 (aux_sym_119 H aux_sym_1889 a1) i fun γ m => (p γ m.1 m.2).imp fun β b => ⟨b.1, calc
    _ = T.h⁻¹ * (T.h * aux_sym_364 D γ * e.map ofReal) * T.h⁻¹ := by rw [aux_sym_6438, mul_assoc T.h, nonsing_inv_mul_cancel_left _ _ u, z γ m.2]
    _ = _ := by rw [b.2, mul_assoc (aux_sym_364 D β), aux_sym_119 H aux_sym_1889 s, ← mul_assoc (aux_sym_364 D β), mul_assoc T.h⁻¹,
      mul_nonsing_inv_cancel_right _ _ u, z β b.1, ← mul_assoc, ← aux_sym_6438, aux_sym_119 H aux_sym_1889 a1]⟩
  have q' := ((H.el D).2.1 a q).1
  have aux_sym_7635 := aux_sym_2962.K.aux_eq_lem_15113 q.1
  replace p1 : e.map ofReal * aux_decl_38 D a = _ := (Matrix.map_mul (f := ofRealHom)).symm.trans p1
  refine ⟨_, q', ?_, by rw [← a3, ← p2, mulVec_mulVec, mul_eq_one_comm.1 aux_sym_7635, one_mulVec, a2]⟩
  have aux_sym_4725 : aux_decl_38 D a * aux_decl_38 D a⁻¹ = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans
    ((congrArg (·.map ofReal) aux_sym_7635).trans (Matrix.map_one _ ofReal_zero ofReal_one))
  rw [← mul_one (T.h * _), ← aux_sym_4725, ← mul_assoc, mul_assoc T.h, p1, aux_sym_6438, ← mul_assoc, aux_sym_119 H aux_sym_1889 s, mul_nonsing_inv_cancel_right _ _ u,
    aux_sym_8398 K H T aux_sym_1889 q']

variable {K} (B : AuxStruct50 3 k θ)
include H B
theorem aux_sym_10485 (s : T.σ = .refl ℂ) (j : K.aux_sym_733 T k η θ) : ∀ᶠ x in 𝓝[D.X] T.y, Q K k e η θ T.h x := by
  obtain ⟨t, p⟩ := (H.aux_sym_7353 D K T).2.2.2.2.2.2.2.2.1 s
  filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually ((H.aux_sym_822 D K _ T.ok.2.2.1 _ T.ok.1 _ t).2.1 _
    self_mem_nhdsWithin), eventually_all.2 fun i => eventually_eventually_nhdsWithin.2 ((p _ _ _).1 (j i)).2,
    self_mem_nhdsWithin] with x a b hx
  obtain ⟨d, d1, d2, -, aux_sym_5663, -, aux_sym_7310⟩ := mk K H T T.ok.2.2.1 hx (a T.ok.2.2.1).1 (H.aux_sym_7353 D K T).1
  exact ⟨d, d1, d2, fun i => aux_sym_7310 _ _ _ (aux_sym_5811 H (B.2.2.1 i).1 (a T.ok.2.2.1).2) (b i), by rw [aux_sym_5663]⟩
theorem shift (aux_sym_1889 : submoduleDef_111 D e) (a : Q K k e η θ h x) (b : Q K k e η θ h' x) (p : Q K k e η θ h y) : Q K k e η θ h' y := by
  obtain ⟨c, c1, c2, aux_sym_10146, aux_sym_10046⟩ := a
  obtain ⟨d, d1, d2, d3, aux_sym_5663⟩ := b
  obtain ⟨T, t1, t2, aux_sym_9222, aux_sym_8421⟩ := p
  obtain ⟨β, m, -, q, -⟩ := complex_iff_lem_26 H B aux_sym_1889 aux_sym_10146 (d1.trans c1.symm) (d2.trans c2.symm) d3
  obtain ⟨u, u1, aux_sym_8753, -, u4, h_step_45198⟩ := post K H T (aux_lem_32371 H m)
  exact ⟨u, u1.trans t1, aux_sym_8753.trans t2, fun i => (h_step_45198 _ _ _ (B.2.2.1 i).1).2 (aux_lem_11087 H (aux_sym_9222 i) (fun _ _ => rfl) fun x hx => by
    rw [aux_eq_lem_9126, aux_eq_lem_11283 H.cn (B.2.2.1 i) m hx]), by rw [u4, aux_eq_lem_8680, mul_assoc, aux_sym_8421, ← aux_sym_5663, q c1, mul_assoc, aux_sym_10046]⟩
theorem const (aux_sym_1889 : submoduleDef_111 D e) (a : ∀ x ∈ D.X, ∃ T : aux_sym_8668 D, T.σ = .refl ℂ ∧ T.y = x ∧ K.aux_sym_733 T k η θ) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    Q K k e η θ h x → Q K k e η θ h y :=
  isPreconnected_connectedComponentIn.induction₂' (fun x y => Q K k e η θ h x → Q K k e η θ h y) (fun x hx => by
    obtain ⟨T, t1, rfl, aux_sym_9222⟩ := a x hx
    exact (aux_sym_10485 H B t1 aux_sym_9222).mono fun y p => ⟨fun q => shift H B aux_sym_1889 ⟨T, t1, rfl, aux_sym_9222, rfl⟩ q p,
      fun q => shift H B aux_sym_1889 p q ⟨T, t1, rfl, aux_sym_9222, rfl⟩⟩) (fun _ _ _ _ _ _ p q => q ∘ p) hx hy

omit B in
theorem aux_lem_6581 (la : auxDef_1899) (cm : auxDef_4475) : auxDef_9343 := by
  intro D K k r θ B e c aux_sym_1889 he aux_sym_7980 t
  refine ⟨fun j f m => ⟨?_, ?_⟩, fun g d q s p aux_sym_1282 => ?_⟩
  · exact (up H B aux_sym_7980 (fun x hx => (t x hx).2) (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  · exact (aux_decl_44 H B aux_sym_7980 t (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  obtain ⟨η, e1, e2⟩ := up H B aux_sym_7980 (fun x hx => (t x hx).2) (fun _ => dvd_rfl) fun i => aux_lem_6940 (K := K) H B dvd_rfl (aux_lem_3627 H B i) q
  obtain ⟨T, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739, aux_sym_7625⟩ := complex_iff_lem_89 K H q s p
  have aux_sym_3524 : K.aux_sym_733 T k (fun y i => η i y) θ := fun i => (aux_sym_7625 _ _ _ _ (aux_sym_1282 i)).2 (e1 i).2
  obtain ⟨Γ, i, hΓ⟩ := aux_sym_472 H fun i => (e1 i).1
  obtain ⟨a, aux_sym_4055, a1, a2⟩ := eq_of_subgroup_complex_lem_3 K H cm aux_sym_1889 t1 i fun γ m aux_sym_9946 => by
    obtain ⟨v, v1, v2, v3, aux_sym_5719⟩ := const H B aux_sym_1889 (fun x hx => by
      obtain ⟨c', ⟨c1, c2, -⟩, aux_sym_10046⟩ := e2 x hx
      obtain ⟨d', d1, d2, d3⟩ := (t _ ((aux_sym_5026 H q).2 _ c'.ok.1)).1
      obtain ⟨T, t1, t2, -, -, -, aux_sym_7625⟩ := complex_iff_lem_89 K H q (d1.trans c1.symm) d2
      exact ⟨T, t1, t2.trans c2, fun i => (aux_sym_7625 _ _ _ _ (d3 i)).2 (aux_sym_10046 i)⟩) T.ok.1 ((aux_sym_5026 H (aux_lem_32371 H aux_sym_9946)).2 _ T.ok.1) ⟨T, t1, rfl, aux_sym_3524, rfl⟩
    obtain ⟨u, u1, aux_sym_8753, -, u4, -, h_step_16111⟩ := pre K H (aux_lem_32371 H aux_sym_9946) T.ok.1 v2
    obtain ⟨β, aux_sym_8407, -, aux_sym_6691, -⟩ := complex_iff_lem_26 H B aux_sym_1889 aux_sym_3524 (u1.trans (v1.trans t1.symm)) aux_sym_8753 fun i =>
      aux_lem_11087 H (h_step_16111 _ _ _ (v3 i)) (fun x hx => by rw [aux_eq_lem_9126]; exact hΓ γ m i x hx) fun _ _ => rfl
    exact ⟨β, aux_sym_8407, by rw [← aux_sym_6691 t1, u4, ← aux_eq_lem_8680, mul_assoc, mul_assoc, aux_sym_8398 K H T aux_sym_1889 (aux_lem_32371 H aux_sym_9946), ← mul_assoc, ← mul_assoc, aux_sym_5719]⟩
  have ch := (H.aux_sym_2 D e aux_sym_1889).2.2.1 c he
  have l1 : K.lam T ^ k = 1 := mul_right_cancel₀ (pow_ne_zero k (H.aux_sym_7353 D K c).1) (by
    rw [← mul_pow, aux_sym_9739, one_mul]
    exact la D K k r θ B _ θ (fun x hx => (t x hx).2) _ d _ c ⟨s, rfl, aux_sym_1282⟩ ⟨rfl, rfl, aux_sym_7980⟩)
  refine ⟨a, aux_sym_4055, by rw [← t2, a2, aux_sym_9222], by rw [← aux_sym_8421, mul_assoc, mul_assoc, ch, ← mul_assoc, ← mul_assoc, a1], fun j f f' J =>
    (aux_sym_7625 _ _ _ _ J).1 ((((H.aux_sym_7353 D K T).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨aux_sym_9222 ▸ (aux_sym_10603 H J).2.1,
      eventually_mem_nhdsWithin.mono fun x hx => ?_⟩)⟩
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := ((H.aux_sym_2 D e aux_sym_1889).2.2.2 x hx).1 _ _ a1
  rw [pow_mul, l1, one_pow, one_smul, ← aux_eq_lem_14837 K H aux_sym_4055 hx, aux_decl_659, aux_decl_659, aux_sym_7014, aux_sym_619]

omit H B in
theorem aux_sym_7911 (cn : aux_sym_10665.auxDef_10560) (aux_sym_822 : aux_sym_7375) (aux_sym_7353 : mvpolyTraceRingHomDef) (aux_sym_2 : complexEventuallyNhdsDef_17) (it : auxDef_4442) (rk : mvpolyPolyComplexDef_8) (un : auxDef_10752) (aux_sym_4565 : auxDef_10205) (aux_sym_3452 : matrixNhdsIUnionDef) (el : nhdsNormExpDef)
    (la : auxDef_1899) (cm : auxDef_4475) : auxDef_9343 := aux_lem_6581 ⟨cn, aux_sym_822, aux_sym_7353, aux_sym_2, it, rk, un, aux_sym_4565, aux_sym_3452, el⟩ la cm

end aux_sym_6671.aux_sym_2962.AuxStruct292
