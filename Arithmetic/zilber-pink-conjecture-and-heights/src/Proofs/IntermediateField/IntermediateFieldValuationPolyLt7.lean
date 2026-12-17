import Proofs.Polynomial.PolyIdealRingHom3
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.AuxNs2729
open aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs462.T aux_sym_6671.aux_sym_4702.aux_sym_6157

theorem ring_hom_complex_lt_lem_2 {c : ℂ} (h : IsAlgebraic ℚ c) : aux_sym_3372 fun _ V => c ∈ V ∧ ∀ σ : ℂ ≃+* ℂ, V.valuation (σ c - c) < 1 → σ c = c := by
  obtain ⟨P, n, e⟩ := id h
  refine aux_lem_2477 (aux_lem_16788 (den h) (of_complex_lem_88 fun d : P.rootSet ℂ => den (((isAlgebraic_of_mem_rootSet d.2).sub h).inv))) fun _ V k => ⟨k.1, fun σ l =>
    sub_eq_zero.1 (((aux_sym_236 V).1 l).resolve_right fun z => z (k.2 ⟨σ c, (Polynomial.mem_rootSet_of_ne n).2 ?_⟩))⟩
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom c P).trans (by rw [e, map_zero])
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {x : T.X} {k : IntermediateField ℚ ℂ}
theorem aux_sym_8739 (h : m.AuxNs243 k x) (f : T.R) : IsAlgebraic k (T.ev x f) := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ integralClosure k ℂ := m.aux_sym_4136 (S := (integralClosure k ℂ).toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show IsIntegral k (T.ev x _) from (T.ev x).commutes c ▸ (mem_algebraicClosure_iff'.1 c.2).tower_top)
    fun i => isIntegral_algebraMap (x := (⟨_, h i⟩ : k))
  exact (isIntegral_trans (A := integralClosure k ℂ) _ ((m.aux_lem_5776 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict _ fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl)).isAlgebraic
theorem aux_lem_28887 {f : T.R} (h : f ∈ T.aux_sym_35 m.Γ) : aux_sym_3372 fun _ V => ∀ x (σ : ℂ ≃+* ℂ), (∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (σ a - a) < 1) →
    (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) → σ (T.ev x f) = T.ev x f := by
  refine aux_lem_2477 (aux_sym_6180 m (fun V => ⨅ s : {s : T.X × (ℂ ≃+* ℂ) // (∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (s.2 a - a) < 1) ∧
    ∀ i, s.2 (T.ev s.1 (m.z i)) = T.ev s.1 (m.z i)}, (s.1.2.toRingHom.comp (T.ev s.1.1 : T.R →+* ℂ)).eqLocus (T.ev s.1.1))
    (fun c => aux_lem_2477 (ring_hom_complex_lt_lem_2 (mem_algebraicClosure_iff.1 c.2)) fun _ V k => Subring.mem_iInf.2 fun s => ?_)
    (fun V i => Subring.mem_iInf.2 fun s => s.2.2 i) h) fun _ V k x σ a b => Subring.mem_iInf.1 k ⟨(x, σ), a, b⟩
  change s.1.2 (T.ev _ _) = T.ev _ _
  rw [AlgHom.commutes]
  exact k.2 _ (s.2.1 _ k.1 (mem_algebraicClosure_iff.1 c.2))

theorem aux_sym_6088 (aux_sym_5889 : sumDef_197) : auxDef_12477 := by
  classical
  intro T m E
  obtain ⟨A, l, fx⟩ := m.aux_lem_22754 fun f : E => f.1
  obtain ⟨G, _, _, _, q, aux_sym_1323, aux_sym_1492, -, aux_sym_4257⟩ := l.AuxNs334 ⊤
  have up : ∀ {f}, f ∈ T.aux_sym_35 A → f ∈ m.B ⊤ A := fun h => m.aux_sym_7997.2 ⟨h, m.aux_lem_5776 _⟩
  refine aux_lem_2477 (of_complex_lem_88 (P := fun (i : E × m.χ) _ V => ∀ x (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ), m.aux_sym_3628 V x → m.AuxNs243 k x →
    (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
    V.valuation (T.ev x (m.aux_sym_176 i.2)) = 1 → σ (T.ev x i.1) = T.ev x i.1) fun i => ?_) fun _ V h x k σ a b c d f u =>
      a.2.elim fun e v => h (⟨f, u⟩, ⟨e, v.1⟩) x k σ a b c d v.2
  obtain ⟨N, n, d, a, b, h1, h2⟩ := aux_sym_5889 T m A ⟨l.op, l.le, l.aux_sym_2804⟩ _ i.2.2
  have mu := pow_mem (m.aux_mem_lem_1651 (K := ⊤) ⊤ i.2) N
  obtain ⟨t, t1, t2⟩ := ring_hom_sum_eq_zero_lem (G := G) (a := fun j => ⟨_, up (h1 j).1⟩) (b := fun j => ⟨_, up (h1 j).2.1⟩) (μ := ⟨_, m.aux_le_lem_1756 l.le mu⟩)
    (aux_sym_1323.forall.2 fun g => Subtype.ext (by
      simp only [aux_sym_4257, aux_sym_1492, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, h2 _ g.2, apply_ite Subtype.val, ZeroMemClass.coe_zero]))
    ⟨_, up (fx i.1)⟩
  refine aux_lem_2477 (aux_lem_16788 (aux_lem_16788 (of_complex_lem_88 fun j => aux_lem_28887 (f := (t j).1) fun g u => congrArg Subtype.val ((aux_sym_4257 ⟨g, u⟩ _).symm.trans (t1 ..)))
    (aux_lem_28887 (m.aux_mem_lem_2490 mu))) (of_complex_lem_88 fun j => aux_lem_16788 (aux_sym_2081 m (a j)) (aux_sym_2081 m (b j)))) fun _ V ⟨⟨e1, e2⟩, aux_sym_7858⟩ x k σ h r s z v => ?_
  have s' := fun a u (w : IsAlgebraic ℚ a) => s a u (w.tower_top k)
  have v' : V.valuation (T.ev x (m.aux_sym_176 i.2 ^ N)) = 1 := by rw [map_pow, map_pow, v, one_pow]
  refine sub_eq_zero.1 ((mul_eq_zero.1 (t2 ℂ ((T.ev x : T.R →+* ℂ).comp (Subring.subtype _)) (σ.toRingHom.comp ((T.ev x : T.R →+* ℂ).comp
    (Subring.subtype _))) (fun j => e1 j x σ s' z) (e2 x σ s' z))).resolve_left (mul_ne_zero (fun e => ?_) fun e => ?_))
  · exact zero_ne_one ((map_zero _).symm.trans ((congrArg V.valuation e).symm.trans v'))
  have := V.valuation.map_sum_lt one_ne_zero fun j (_ : j ∈ Finset.univ) => aux_lem_11712 V (s _ (aux_mem_lem_769 h (aux_sym_7858 j).1) (aux_sym_8739 r _)) (aux_mem_lem_769 h (aux_sym_7858 j).2)
  have e' : ∑ j, T.ev x (a j) * T.ev x (b j) = T.ev x (m.aux_sym_176 i.2 ^ N) := by simpa using congrArg (T.ev x) (h2 1 (one_mem _))
  simp only [sub_mul, Finset.sum_sub_distrib] at this
  rw [show ∑ j, σ (T.ev x (a j)) * T.ev x (b j) = 0 from e, e', zero_sub, Valuation.map_neg, v'] at this
  exact this.false

end aux_sym_6671.aux_sym_3000.AuxNs2729
