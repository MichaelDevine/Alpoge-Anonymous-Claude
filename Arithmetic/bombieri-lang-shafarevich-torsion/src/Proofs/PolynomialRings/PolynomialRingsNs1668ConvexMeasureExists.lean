import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology SmoothHypersurfaces
open Matrix hiding vec
namespace ProjectiveVarieties.CoreArithmeticNs3214.PolynomialRingsNs1668
variable {n N N' k r : ℕ} {J : Type}

theorem IsConvexMeasureExistsPred2 {G : E k → J → MatrixLinearNs2040 N'} {O : Set (E k)} {Z : E k → MatrixLinearNs2890 n} {ε : ∀ t, (Z t).M → CoreArithmeticNs1920 N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} {A c₀ c φ Q} (m : TensorLiouvilleStruct32 G O Z ε s Φ A c₀ c φ Q) (t : O) {x : (Z s).M}
    (hx : x ∈ c₀.source) (h : (c₀ x, t.1) ∈ A) :
    Q (φ (c₀ x, t), t) ∈ cone_2 (G t) ∧ ε t (Φ t x) = matrix_linear_iff_of_submodule_lem_24 (Q (φ (c₀ x, t), t)) := by
  obtain ⟨e, p, -⟩ := m.eq t _ h
  rw [c₀.left_inv hx] at e p
  obtain ⟨-, a, b, -⟩ := p.2.self_of_nhds
  rw [(c t).left_inv p.1, e] at b
  rw [e] at a
  exact ⟨a, b.symm⟩

theorem sum_eq_lem_20 {G : E k → J → MatrixLinearNs2040 N'} {O : Set (E k)} {Z : E k → MatrixLinearNs2890 n} {ε : ∀ t, (Z t).M → CoreArithmeticNs1920 N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} (hs : s ∈ O) (hΦ : Φ ⟨s, hs⟩ = Homeomorph.refl _)
    (mv : ∀ x, ∃ A c₀ c φ Q, TensorLiouvilleStruct32 G O Z ε s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ A)
    (e : ∀ t, Fin r → (Z t).M → CoreArithmeticNs1920 N) (tr : ∀ a b : E N, tensorLiouvilleDef_126 a b ≠ 0 → trace (matrix_linear_iff_of_submodule_lem_24 a * matrix_linear_iff_of_submodule_lem_24 b) ≠ 0)
    (H : ∀ x ∈ cone_2 (G s), ∃ T : Fin r → E N' × E k → E N,
      (∀ i, ContinuousAt (T i) (x, s) ∧ tensorLiouvilleDef_126 (T i (x, s)) (T i (x, s)) ≠ 0) ∧ ∀ᶠ q in 𝓝 (x, s), q.2 ∈ O →
        q.1 ∈ cone_2 (G q.2) → ∀ z i, ε q.2 z = matrix_linear_iff_of_submodule_lem_24 q.1 → e q.2 i z = matrix_linear_iff_of_submodule_lem_24 (T i q)) :
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0 := by
  refine ((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t x => ∀ (ht : t ∈ O) i, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0) fun x _ => ?_).mono
      fun t h ht i x => h x trivial ht i
  obtain ⟨A, c₀, c, φ, Q, m, hx, hA⟩ := mv x
  obtain ⟨T, hT, ev⟩ := H _ (IsConvexMeasureExistsPred2 m ⟨s, hs⟩ hx hA).1
  have val_fld_1126 : ContinuousAt φ (c₀ x, s) := m.smooth.continuousOn.continuousAt (m.isOpen.mem_nhds hA)
  have IsZmodLePred10 : ContinuousAt Q (φ (c₀ x, s), s) := (m.eq ⟨s, hs⟩ _ hA).2.2.2.1.continuousAt
  have matrixDef_284 : Tendsto (fun q : E n × E k => (Q (φ q, q.2), q.2)) (𝓝 (c₀ x, s)) (𝓝 (Q (φ (c₀ x, s), s), s)) :=
    (IsZmodLePred10.tendsto.comp (val_fld_1126.tendsto.prodMk_nhds continuousAt_snd.tendsto)).prodMk_nhds continuousAt_snd.tendsto
  have linear_recurrence_eq_lem_476 : Tendsto (fun z : E k × (Z s).M => c₀ z.2) (𝓝 (s, x)) (𝓝 (c₀ x)) :=
    (c₀.continuousAt hx).tendsto.comp continuousAt_snd.tendsto
  have linear_recurrence_eq_lem_486 : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, z.1)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    linear_recurrence_eq_lem_476.prodMk_nhds continuousAt_fst.tendsto
  have linear_recurrence_eq_lem_500 : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, s)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    linear_recurrence_eq_lem_476.prodMk_nhds tendsto_const_nhds
  have ci : Continuous fun q : E N × E N => tensorLiouvilleDef_126 q.1 q.2 := by
    unfold tensorLiouvilleDef_126
    fun_prop
  have linear_recurrence_eq_lem_320 : ∀ᶠ z : E k × (Z s).M in 𝓝 (s, x), ∀ i,
      tensorLiouvilleDef_126 (T i (Q (φ (c₀ z.2, s), s), s)) (T i (Q (φ (c₀ z.2, z.1), z.1), z.1)) ≠ 0 :=
    eventually_all.2 fun i => ((ci.tendsto _).comp (((hT i).1.tendsto.comp (matrixDef_284.comp linear_recurrence_eq_lem_500)).prodMk_nhds
      ((hT i).1.tendsto.comp (matrixDef_284.comp linear_recurrence_eq_lem_486)))).eventually_ne (hT i).2
  filter_upwards [linear_recurrence_eq_lem_320, (matrixDef_284.comp linear_recurrence_eq_lem_486).eventually ev, (matrixDef_284.comp linear_recurrence_eq_lem_500).eventually ev, linear_recurrence_eq_lem_486.eventually (m.isOpen.mem_nhds hA),
    linear_recurrence_eq_lem_500.eventually (m.isOpen.mem_nhds hA), continuousAt_snd.tendsto.eventually (c₀.open_source.mem_nhds hx)]
    with z a mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 d1 d2 hz ht i
  obtain ⟨p1, witt_subspace_eq_lem_336⟩ := IsConvexMeasureExistsPred2 m ⟨z.1, ht⟩ hz d1
  obtain ⟨p2, core_arithmetic_exists_lem_182⟩ := IsConvexMeasureExistsPred2 m ⟨s, hs⟩ hz d2
  rw [hΦ] at core_arithmetic_exists_lem_182
  have f1 : e z.1 i (Φ ⟨z.1, ht⟩ z.2) = _ := mvpoly_poly_eq_lem_1986 ht p1 _ i witt_subspace_eq_lem_336
  have f2 : e s i z.2 = _ := polynomial_rings_eq_lem_4406 hs p2 _ i core_arithmetic_exists_lem_182
  rw [f1, f2]
  exact tr _ _ (a i)

end ProjectiveVarieties.CoreArithmeticNs3214.PolynomialRingsNs1668
