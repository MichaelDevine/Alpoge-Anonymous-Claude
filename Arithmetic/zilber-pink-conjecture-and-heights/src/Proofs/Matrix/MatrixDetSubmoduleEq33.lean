import Proofs.Matrix.MatrixDetTrace52

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxStruct4
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2962 aux_sym_6671.aux_sym_2962.AuxNs2466 Matrix Complex Filter Topology
open aux_sym_9078 (aux_sym_5591)
open aux_sym_10665 (aux_sym_364 aux_sym_4497)
open aux_sym_10665.P (aux_sym_4150)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)

section
variable {D : AuxStruct54} {K : AuxStruct76 D} (H : aux_sym_10496) {k w r M : ℕ} {θ θ' θ₂ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : aux_sym_3583 D.n ℝ → aux_sym_3583 D.n ℝ} {J J₂ f f' : aux_sym_6710 D}
  {x y : aux_sym_3583 D.n ℝ} {z z' : ℂ × aux_sym_3583 D.n ℂ} {ξ : aux_sym_3583 D.n ℂ} {d d₂ : aux_sym_8668 D} {g e : aux_sym_5046 D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : aux_sym_5527 D.n}
section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {V : ι → E → E} {Ψ : E → E} {q : E} {a b : ι} {F : E → ℂ}
theorem complex_deriv_eq_of_analytic_lem_6 (aux_sym_5420 : AnalyticAt ℂ Ψ q) (h : AnalyticAt ℂ F (Ψ q)) :
    ∀ᶠ p in 𝓝 q, aux_sym_3308 V a (F ∘ Ψ) p = fderiv ℂ F (Ψ p) (fderiv ℂ Ψ p (V a p)) :=
  (aux_sym_5420.eventually_analyticAt.and (aux_sym_5420.continuousAt.eventually h.eventually_analyticAt)).mono fun p m =>
    congrArg (· (V a p)) (fderiv_comp p m.2.differentiableAt m.1.differentiableAt)
theorem nhds_of_complex_analytic_lem_4 (aux_sym_5420 : AnalyticAt ℂ Ψ q) (r : ∀ᶠ p in 𝓝 q, fderiv ℂ Ψ p (V a p) = V b (Ψ p)) (h : AnalyticAt ℂ F (Ψ q)) :
    aux_sym_3308 V a (F ∘ Ψ) =ᶠ[𝓝 q] aux_sym_3308 V b F ∘ Ψ := ((complex_deriv_eq_of_analytic_lem_6 aux_sym_5420 h).and r).mono fun _ m => m.1.trans (congrArg _ m.2)
end
include H
theorem eq_zero_of_complex_lem_57 (d : aux_sym_8668 D) (hy : y ∈ D.X) {s : ℂ} (h : (K.V z (s, K.cd y)).2 = 0) : D.pm y *ᵥ z.2 = 0 := by
  obtain ⟨t, t', -⟩ := ((H.ch D).1 _ aux_sym_4150).2 y hy
  obtain ⟨a, a1, a2, rfl, aux_sym_6438, -⟩ := (H.aux_sym_7353 D K d).2.2.2.2.2.2.2.2.2 _ ((H.aux_sym_1524 D).1 _ (aux_sym_209 H.aux_sym_1524 t)) _ aux_sym_4150 _ t'
  have := ((H.aux_sym_7353 D K a).2.2.1 _).1.1 (a2 ▸ (eq_of_complex_lem_966 K _).symm.trans ((congrArg _ h).trans (mulVec_zero _)))
  rwa [aux_sym_8668.τ, a1, aux_sym_6438, (K.bij.2 _ hy).2.2, show ∀ v : aux_sym_3583 D.n ℂ, RingEquiv.refl ℂ ∘ v = v from fun _ => rfl, mulVec_mulVec _ (D.e2 _),
    mul_eq_one_comm.1 (aux_sym_298.aux_sym_9507.aux_eq_lem_2314 D.mem (t ▸ aux_sym_298.aux_sym_9507.eq_of_complex_lem_819 D.mem _)), one_mulVec] at this
theorem aux_sym_5853 (d : aux_sym_8668 D) (aux_sym_1889 : submoduleDef_111 D e) (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : ∀ᶠ x in 𝓝[D.X] y, K.V z (s, K.cd x) = 0) :
    z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := by
  have a := AuxNs4467.aux_sym_407 aux_sym_1889 hy (neg_ne_zero.2 I_ne_zero) (AuxNs4467.complex_mem_lem_40 (y := y)) (fun w m => by exact Eventually.self_of_nhdsWithin (x := y) m hy) z.2
    ((h.and self_mem_nhdsWithin).mono fun x m => by
      have := eq_zero_of_complex_lem_57 H d m.2 (congrArg Prod.snd m.1)
      rw [aux_sym_298.aux_sym_9507.aux_eq_lem_4368, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
      rw [neg_smul, neg_add_eq_zero]; exact this)
  have b := (aux_sym_5849 H (s, K.cd y)).map_add (z.1, K.B *ᵥ 0) (0, z.2)
  rw [show (z.1, K.B *ᵥ 0) + (0, z.2) = z by simp] at b
  have := ((h.self_of_nhdsWithin hy).symm.trans b).trans (congrArg₂ (· + ·) (eq_of_complex_lem_698 K _ _ _) (aux_sym_1489 aux_sym_1889 a _))
  exact ⟨by simpa [n, Prod.ext_iff] using this, a⟩
theorem complex_eq_lem_438 (d : aux_sym_8668 D) (aux_sym_1889 : submoduleDef_111 D e) (B : AuxStruct50 3 k θ) (l : aux_sym_9593 K k θ θ' ψ J x) (i : aux_sym_1926 K k θ' x 1) (h : ∀ ξ, ∃ z, aux_sym_3623 K k θ θ' ψ J x z ξ) :
    ∃ c : aux_sym_8668 D, c.σ = .refl ℂ ∧ c.y = x ∧ c.y' = ψ x ∧ ∀ w f, complexEventuallyNhdsDef_25 D f (ψ x) → K.J c w (aux_decl_220 w ψ J f) f := by
  have aux_sym_5420 := l.aux_sym_5420 1
  have ho := aux_lem_107 H B l.aux_sym_208
  have ha := fun i => l.val 1 ▸ complex_analytic_lem_29 K (k := k) l.aux_sym_208 (ho i) (1 * J x)
  have aux_sym_9412 := l.inj ho i
  let R : Submodule ℂ ((ℂ × aux_sym_3583 D.n ℂ) × ℂ × aux_sym_3583 D.n ℂ) := .ofLinearComb
    {a | ∀ᶠ p in 𝓝 (1, K.cd x), fderiv ℂ (AuxNs30 K ψ J) p (aux_sym_5849 H p a.1) = aux_sym_5849 H (AuxNs30 K ψ J p) a.2} ⟨0, by simp⟩
    fun _ u _ v a b => (Eventually.and u v).mono fun p m => by simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul, m]
  have aux_sym_6612 : ∀ z z', (∀ i, aux_sym_3308 K.V z (K.hat k (θ · i) ∘ AuxNs30 K ψ J) =ᶠ[𝓝 (1, K.cd x)] aux_sym_3308 K.V z' (K.hat k (θ · i)) ∘ AuxNs30 K ψ J) → (z, z') ∈ R :=
    fun z z' u => by
      filter_upwards [eventually_all.2 u, eventually_all.2 fun i => complex_deriv_eq_of_analytic_lem_6 (V := K.V) (a := z) aux_sym_5420 (ha i), (aux_sym_8597 l.m 1).eventually (l.aux_sym_3679 H),
        (continuous_fst.tendsto (1, K.cd x)).eventually_ne one_ne_zero] with p a b c n
      exact sub_eq_zero.1 ((aux_sym_7531 H three_pos dvd_rfl B c.aux_sym_208).aux_sym_43 H c.aux_sym_208 (aux_lem_107 H B c.aux_sym_208) one_ne_zero (mul_ne_zero n c.n) _ fun i =>
        (map_sub _ _ _).trans (sub_eq_zero.2 ((b i).symm.trans (a i))))
  have r1 : ∀ z z', (∀ i, aux_sym_9604 K k (θ' · i) z =ᶠ[𝓝[D.X] x] aux_decl_220 k ψ J (aux_sym_9604 K k (θ · i) z')) → (z, z') ∈ R := fun z z' u => aux_sym_6612 _ _ fun i =>
    ((LinearMapRingHomNs2.nhds_lem (l.hat 1).symm).trans (nhds_of_complex_lem_5 H l.m (l.aux_sym_5811 (ho i)) 1)).trans ((nhds_of_complex_lem_10 K l.m ((nhds_lem_13 (l.aux_sym_5344 i).symm).trans (u i)) 1).trans
      ((l.hat 1).trans ((l.val 1 ▸ (nhds_of_complex_lem_5 H l.aux_sym_208 (ho i) _).symm :).comp_tendsto aux_sym_5420.continuousAt)))
  have aux_sym_538 : ∀ a : ℂ, ((a, 0), (a, 0)) ∈ R := fun a => aux_sym_5420.eventually_analyticAt.mono fun p m => by
    have v := fun p => (congrArg (K.V · p) (congrArg (a, ·) (mulVec_zero K.B))).symm.trans (eq_of_complex_lem_698 K a 0 p)
    refine (congrArg _ (v p)).trans (.trans ?_ (v _).symm)
    refine (m.differentiableAt.hasFDerivAt.hasLineDerivAt _).unique ?_
    simp only [HasLineDerivAt, AuxNs30, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_zero, add_zero, smul_eq_mul]
    exact (mul_right_comm p.1 a _ ▸ ((hasDerivAt_mul_const _).const_add _).mul_const _).prodMk (hasDerivAt_const _ _)
  have aux_sym_1028 : ∀ a ∈ R, ∀ b ∈ R, ((0, ad D.L ℂ a.1.2 *ᵥ b.1.2), (0, ad D.L ℂ a.2.2 *ᵥ b.2.2)) ∈ R := fun a u b v => aux_sym_6612 _ _ fun i => by
    have t := fun a (u : a ∈ R) b (v : b ∈ R) => (LinearMapRingHomNs2.nhds_lem (V := K.V) (x := a.1) (nhds_of_complex_analytic_lem_4 (V := K.V) (a := b.1) (b := b.2) aux_sym_5420 v (ha i))).trans
      (nhds_of_complex_analytic_lem_4 (b := a.2) aux_sym_5420 u (LinearMapRingHomNs2.complex_analytic_lem_36 (complex_analytic_lem_74 K) (ha i)))
    filter_upwards [t a u b v, t b v a u, ((ha i).comp aux_sym_5420).eventually_analyticAt, aux_sym_5420.continuousAt.eventually (ha i).eventually_analyticAt]
      with p p1 p2 aux_sym_838 aux_sym_2364
    exact neg_injective ((((H.aux_sym_4658 D K).2.2.1 _ _ _ _ aux_sym_838).symm.trans (congrArg₂ (· - ·) p1 p2)).trans ((H.aux_sym_4658 D K).2.2.1 _ _ _ _ aux_sym_2364))
  have z0 : ∀ a b, e.map ofReal *ᵥ a = 0 → e.map ofReal *ᵥ b = 0 → ((0, a), (0, b)) ∈ R := fun a b u v => .of_forall fun p =>
    (congrArg _ (aux_sym_1489 aux_sym_1889 u p)).trans ((map_zero _).trans (aux_sym_1489 aux_sym_1889 v _).symm)
  have aux_sym_5336 : ∀ z, (z, 0) ∈ R → z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := fun z u => aux_sym_5853 H d aux_sym_1889 l.m one_ne_zero
    ((tendsto_const_nhds.prodMk_nhds (K.aux_sym_5420.2 _ l.m)).eventually ((Eventually.and u (aux_sym_5420.fderiv.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds aux_sym_9412))).mono fun p m => m.2 (m.1.trans ((map_zero _).trans (map_zero _).symm))))
  have aux_sym_5555 : ∀ z, (0, z) ∈ R → e.map ofReal *ᵥ z.2 = 0 := fun z u => (aux_sym_5853 H d aux_sym_1889 l.aux_sym_208 l.n (l.aux_sym_10587 aux_sym_9412 (P := fun p => K.V z p = 0)
    (Eventually.mono u fun p m => m.symm.trans ((congrArg _ (map_zero _)).trans (map_zero _))))).2
  obtain ⟨T, hT⟩ := (LinearMap.snd ℂ _ _ ∘ₗ R.subtype).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun a =>
    (h a.2).elim fun z p => ⟨⟨_, add_mem (r1 _ _ p) (aux_sym_538 a.1)⟩, by simp⟩)
  let S := LinearMap.fst ℂ _ _ ∘ₗ R.subtype ∘ₗ T ∘ₗ LinearMap.inr ℂ _ _
  obtain ⟨u, hu⟩ : ∃ u : aux_sym_5046 D.n ℂ, ∀ v, u *ᵥ v = e.map ofReal *ᵥ (S v).2 + (v - e.map ofReal *ᵥ v) := ⟨LinearMap.toMatrix'
    ((e.map ofReal).mulVecLin ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ S + (.id - (e.map ofReal).mulVecLin)), LinearMap.toMatrix'_mulVec _⟩
  have s1 : ∀ v, (((S v).1, u *ᵥ v), (0, v)) ∈ R := fun v => by
    convert add_mem (sub_mem (T (0, v)).2 (z0 _ 0 (aux_sym_2758 aux_sym_1889 (S v).2) (mulVec_zero _))) (z0 _ 0 (aux_sym_2758 aux_sym_1889 v) (mulVec_zero _)) using 1
    have := LinearMap.congr_fun hT (0, v)
    simp only [LinearMap.comp_apply, LinearMap.snd_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    ext : 2 <;> simp [hu, S, this]
  have c := AuxNs4467.aux_sym_9789 aux_sym_1889
  have s2 : ∀ v, u *ᵥ v - e.map ofReal *ᵥ u *ᵥ v = v - e.map ofReal *ᵥ v := fun v => by
    rw [hu, mulVec_add, aux_sym_2758 aux_sym_1889, add_zero, ← sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (aux_sym_2758 aux_sym_1889 _)), add_sub_cancel_left]
  have aux_sym_7098 : ∀ a b, ad D.L ℂ a *ᵥ b - e.map ofReal *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - e.map ofReal *ᵥ a) *ᵥ (b - e.map ofReal *ᵥ b) := fun a b => by
    rw [L.aux_sym_6328, c.ad, sub_mulVec, ← c, ← mulVec_mulVec, aux_sym_2758 aux_sym_1889, mulVec_zero, sub_zero, mulVec_sub, mulVec_mulVec, mulVec_mulVec, c]
  have aux_sym_9858 := fun a b => aux_sym_5336 _ (by simpa [-mulVec_mulVec] using sub_mem (s1 (ad D.L ℂ a *ᵥ b)) (aux_sym_1028 _ (s1 a) _ (s1 b)))
  have hm : L.aux_sym_10576 D.L u := fun a => mulVec_injective (funext fun b => by
    have := (aux_sym_9858 a b).2
    rw [mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_left_inj, s2, this, aux_sym_7098, aux_sym_7098, s2, s2])
  replace s1 : ∀ v, ((0, u *ᵥ v), (0, v)) ∈ R := fun v => aux_sym_3853 (LinearMap.fst ℂ _ _ ∘ₗ S) (fun a b => (aux_sym_9858 a b).1) v ▸ s1 v
  have un : IsUnit u.det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero u.mulVecLin).2
    fun v (o : u *ᵥ v = 0) => by
      have := s2 v
      rwa [aux_sym_5555 (0, v) (o ▸ s1 v :), o, mulVec_zero, sub_zero, sub_zero, eq_comm] at this))
  have aux_sym_7635 := mul_nonsing_inv u un
  have aux_sym_4725 := nonsing_inv_mul u un
  have hi := hm.aux_decl_130 aux_sym_7635
  let c : aux_sym_8668 D := ⟨.refl ℂ, x, ψ x, u⁻¹, 1 * J x, l.m, l.aux_sym_208, ⟨isUnit_nonsing_inv_det u un, hi⟩, mul_ne_zero one_ne_zero l.n,
    (mul_assoc _ _ _).trans ((aux_decl_343 (L.det_ne_zero_lem_7 D.mem) (complex_eq_lem_464 x) (complex_eq_lem_464 _) (g' := u) (by
      rw [← congrArg (· * u) (hi.aux_sym_9261 aux_sym_4725), mul_assoc, aux_sym_4725, mul_one])).2 (mulVec_injective (funext fun v => ?_)))⟩
  · refine ⟨c, rfl, rfl, rfl, fun w f o => LinearMapRingHomNs2.AuxNs4520.congr ((LinearMapRingHomNs2.aux_lem_3332 _ _ K.V (complex_analytic_lem_74 K) (.refl ℂ) c.τ _ _).2.2.2.2 _ aux_sym_5420 (l.val 1) (fun a => ?_) _
      (complex_analytic_lem_29 K l.aux_sym_208 o _)) (l.hat 1).symm .rfl⟩
    have := add_mem (aux_sym_538 a.1) (s1 (u⁻¹ *ᵥ a.2))
    rw [mulVec_mulVec, aux_sym_7635, one_mulVec, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, zero_add, zero_add] at this
    exact this
  have p : D.pm (ψ x) *ᵥ (D.pm (ψ x) *ᵥ v - v) = 0 := by rw [mulVec_sub, mulVec_mulVec, L.aux_eq_lem_10668 (aux_sym_10665.P.aux_sym_283 l.aux_sym_208), sub_self]
  have q := (((H.aux_sym_4658 D K).2.2.2.2 _ l.aux_sym_208).2 (1 * J x)).1 _ p
  rw [← l.val] at q
  have := eq_zero_of_complex_lem_57 H d l.m ((congrArg Prod.snd (aux_sym_9412 (((s1 _).self_of_nhds.trans q).trans (aux_sym_538 _).self_of_nhds.symm))).trans (by simp [aux_sym_5849, aux_eq_lem_8122]))
  rwa [mulVec_mulVec, mulVec_sub, mulVec_mulVec, sub_eq_zero] at this
end

end aux_sym_4729.aux_sym_6445.AuxStruct4
