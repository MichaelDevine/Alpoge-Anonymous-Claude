import Proofs.MvPolynomial.MvpolyMatrixDet30
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology aux_sym_4033
open Matrix hiding vec
namespace aux_sym_7646.aux_sym_8701.AuxNs4912
variable {n N N' k r : ℕ} {J : Type}

theorem aux_sym_283 {G : E k → J → aux_sym_7951 N'} {O : Set (E k)} {Z : E k → AuxNs6851 n} {ε : ∀ t, (Z t).M → aux_sym_5046 N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} {A c₀ c φ Q} (m : DetComplexAnalyticStruct G O Z ε s Φ A c₀ c φ Q) (t : O) {x : (Z s).M}
    (hx : x ∈ c₀.source) (h : (c₀ x, t.1) ∈ A) :
    Q (φ (c₀ x, t), t) ∈ aux_decl_194 (G t) ∧ ε t (Φ t x) = aux_sym_3763 (Q (φ (c₀ x, t), t)) := by
  obtain ⟨e, p, -⟩ := m.eq t _ h
  rw [c₀.left_inv hx] at e p
  obtain ⟨-, a, b, -⟩ := p.2.self_of_nhds
  rw [(c t).left_inv p.1, e] at b
  rw [e] at a
  exact ⟨a, b.symm⟩

theorem aux_sym_110 {G : E k → J → aux_sym_7951 N'} {O : Set (E k)} {Z : E k → AuxNs6851 n} {ε : ∀ t, (Z t).M → aux_sym_5046 N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} (hs : s ∈ O) (hΦ : Φ ⟨s, hs⟩ = Homeomorph.refl _)
    (mv : ∀ x, ∃ A c₀ c φ Q, DetComplexAnalyticStruct G O Z ε s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ A)
    (e : ∀ t, Fin r → (Z t).M → aux_sym_5046 N) (tr : ∀ a b : E N, aux_sym_6129 a b ≠ 0 → trace (aux_sym_3763 a * aux_sym_3763 b) ≠ 0)
    (H : ∀ x ∈ aux_decl_194 (G s), ∃ T : Fin r → E N' × E k → E N,
      (∀ i, ContinuousAt (T i) (x, s) ∧ aux_sym_6129 (T i (x, s)) (T i (x, s)) ≠ 0) ∧ ∀ᶠ q in 𝓝 (x, s), q.2 ∈ O →
        q.1 ∈ aux_decl_194 (G q.2) → ∀ z i, ε q.2 z = aux_sym_3763 q.1 → e q.2 i z = aux_sym_3763 (T i q)) :
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0 := by
  refine ((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t x => ∀ (ht : t ∈ O) i, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0) fun x _ => ?_).mono
      fun t h ht i x => h x trivial ht i
  obtain ⟨A, c₀, c, φ, Q, m, hx, hA⟩ := mv x
  obtain ⟨T, hT, ev⟩ := H _ (aux_sym_283 m ⟨s, hs⟩ hx hA).1
  have aux_sym_2139 : ContinuousAt φ (c₀ x, s) := m.smooth.continuousOn.continuousAt (m.isOpen.mem_nhds hA)
  have aux_sym_5078 : ContinuousAt Q (φ (c₀ x, s), s) := (m.eq ⟨s, hs⟩ _ hA).2.2.2.1.continuousAt
  have aux_sym_2847 : Tendsto (fun q : E n × E k => (Q (φ q, q.2), q.2)) (𝓝 (c₀ x, s)) (𝓝 (Q (φ (c₀ x, s), s), s)) :=
    (aux_sym_5078.tendsto.comp (aux_sym_2139.tendsto.prodMk_nhds continuousAt_snd.tendsto)).prodMk_nhds continuousAt_snd.tendsto
  have aux_sym_5270 : Tendsto (fun z : E k × (Z s).M => c₀ z.2) (𝓝 (s, x)) (𝓝 (c₀ x)) :=
    (c₀.continuousAt hx).tendsto.comp continuousAt_snd.tendsto
  have aux_sym_5336 : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, z.1)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    aux_sym_5270.prodMk_nhds continuousAt_fst.tendsto
  have aux_sym_5555 : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, s)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    aux_sym_5270.prodMk_nhds tendsto_const_nhds
  have ci : Continuous fun q : E N × E N => aux_sym_6129 q.1 q.2 := by
    unfold aux_sym_6129
    fun_prop
  have aux_sym_3657 : ∀ᶠ z : E k × (Z s).M in 𝓝 (s, x), ∀ i,
      aux_sym_6129 (T i (Q (φ (c₀ z.2, s), s), s)) (T i (Q (φ (c₀ z.2, z.1), z.1), z.1)) ≠ 0 :=
    eventually_all.2 fun i => ((ci.tendsto _).comp (((hT i).1.tendsto.comp (aux_sym_2847.comp aux_sym_5555)).prodMk_nhds
      ((hT i).1.tendsto.comp (aux_sym_2847.comp aux_sym_5336)))).eventually_ne (hT i).2
  filter_upwards [aux_sym_3657, (aux_sym_2847.comp aux_sym_5336).eventually ev, (aux_sym_2847.comp aux_sym_5555).eventually ev, aux_sym_5336.eventually (m.isOpen.mem_nhds hA),
    aux_sym_5555.eventually (m.isOpen.mem_nhds hA), continuousAt_snd.tendsto.eventually (c₀.open_source.mem_nhds hx)]
    with z a aux_sym_8407 aux_sym_6691 d1 d2 hz ht i
  obtain ⟨p1, aux_sym_1323⟩ := aux_sym_283 m ⟨z.1, ht⟩ hz d1
  obtain ⟨p2, aux_sym_1492⟩ := aux_sym_283 m ⟨s, hs⟩ hz d2
  rw [hΦ] at aux_sym_1492
  have f1 : e z.1 i (Φ ⟨z.1, ht⟩ z.2) = _ := aux_sym_8407 ht p1 _ i aux_sym_1323
  have f2 : e s i z.2 = _ := aux_sym_6691 hs p2 _ i aux_sym_1492
  rw [f1, f2]
  exact tr _ _ (a i)

end aux_sym_7646.aux_sym_8701.AuxNs4912
