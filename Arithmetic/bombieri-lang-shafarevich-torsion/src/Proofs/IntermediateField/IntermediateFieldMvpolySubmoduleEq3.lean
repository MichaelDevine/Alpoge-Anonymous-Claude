import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq4
set_option autoImplicit false

namespace AuxNs5267.aux_sym_9861
open MvPolynomial IntermediateField Filter aux_sym_10583 AuxNs ENNReal
noncomputable section
variable {σ : AuxStruct286} {ι : Type}

theorem eventually_aeval_eq_of_mvpoly_lem_3 (g : MvPolynomial ι σ.Q) (p : σ.I → MvPolynomial ι aux_sym_7787) (S : Finset (ι →₀ ℕ)) (hS : ∀ i, ∀ α ∉ S, (p i).coeff α = 0)
    (h : ∀ α, ∀ᶠ i in σ.U, σ.rep (g.coeff α) i = (p i).coeff α) (z : ι → σ.Q) :
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  obtain ⟨G, hG⟩ := mvpoly_coeff_eq_of_finset_lem_2 (R := σ.I → aux_sym_7787) S (fun α i => (p i).coeff α) fun α a => funext fun i => hS i α a
  have e1 : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) G = g := MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; exact ((σ.aux_eq_lem_15725 _).symm.trans (Germ.coe_eq.2 (h α))).symm
  have e2 : ∀ i, MvPolynomial.map (Pi.evalRingHom (fun _ => aux_sym_7787) i) G = p i := fun i => MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; rfl
  refine (σ.eventually_eq_lem_4 (f := eval (fun j => σ.rep (z j)) G) ?_).mono fun i e => e.trans ?_
  · refine ((map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) _ G).trans ?_).symm
    rw [e1]
    exact congrArg (eval · g) (funext fun j => σ.aux_eq_lem_15725 (z j))
  · refine (map_eval (Pi.evalRingHom (fun _ => aux_sym_7787) i) _ G).trans ?_
    rw [e2]; rfl
theorem mvpoly_eventually_eq_lem_8 (g : MvPolynomial ι σ.Q) : ∃ p : σ.I → MvPolynomial ι aux_sym_7787, ∀ z : ι → σ.Q,
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  classical
  choose p hp using fun i => mvpoly_coeff_eq_of_finset_lem_2 g.support (fun α => if α ∈ g.support then σ.rep (g.coeff α) i else 0) fun α a => if_neg a
  refine ⟨p, eventually_aeval_eq_of_mvpoly_lem_3 g p g.support (fun i α a => (hp i α).trans (if_neg a)) fun α => ?_⟩
  by_cases a : α ∈ g.support
  · exact .of_forall fun i => ((hp i α).trans (if_pos a)).symm
  · rw [notMem_support_iff.1 a]
    exact σ.aux_lem_22072.mono fun i e => e.trans ((hp i α).trans (if_neg a)).symm
theorem eventually_eq_lem_43 (D : AuxStruct28 σ) (z : Fin (D.M + 1) → σ.Q) :
    ∀ᶠ i in σ.U, (fun j => σ.rep (aux_sym_387 D.F z j) i) = aux_sym_387 (D.f i) fun j => σ.rep (z j) i :=
  (eventually_all.2 fun j => eventually_aeval_eq_of_mvpoly_lem_3 (D.F j) (D.f · j) (Finsupp.finite_of_degree_le D.δ).toFinset
    (fun i α a => (D.fld_2081 i j).coeff_eq_zero fun e => a ((Set.Finite.mem_toFinset _).2 e.le)) (D.lim j) z).mono fun _ => funext
theorem eventually_eq_lem_52 [Finite ι] (z : σ.I → ι → aux_sym_7787) : ∃ w : ι → σ.Q, ∀ᶠ i in σ.U, (fun j => σ.rep (w j) i) = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → aux_sym_7787) : σ.Q), (eventually_all.2 fun j => σ.aux_eq_lem_16547 fun i => z i j).mono fun _ => funext⟩
theorem eventually_iff_of_mvpoly_ideal_lem [Fintype ι] (I : Ideal (MvPolynomial ι σ.Q)) : ∃ V : σ.I → Set (ι → aux_sym_7787), (∀ i, 0 ∉ V i) ∧
    ∀ z : ι → σ.Q, z ≠ 0 ∧ I ≤ aux_sym_407 σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  choose p hp using fun g : MvPolynomial ι σ.Q => mvpoly_eventually_eq_lem_8 g
  refine ⟨fun i => {z | z ≠ 0 ∧ ∀ g ∈ s, aeval z (p g i) = 0}, fun i h => h.1 rfl, fun z => ⟨fun h => (σ.aux_ne_zero_lem_1111 h.1).and
    ((eventually_all_finset s).2 fun g a => ((hp g z).and (σ.eventually_iff_lem_3 (aeval z g))).mono fun i e =>
      e.1.symm.trans (e.2.2 (h.2 (hs.le (Submodule.subset_span a))))), fun h => ⟨?_, hs.ge.trans (Submodule.span_le.2 fun g a => ?_)⟩⟩⟩
  · rintro rfl
    obtain ⟨i, a, b⟩ := (h.and σ.aux_lem_22072).exists
    exact a.1 (funext fun _ => b)
  · obtain ⟨i, u, v, w⟩ := (h.and ((hp g z).and (σ.eventually_iff_lem_3 (aeval z g)))).exists
    exact w.1 (v.trans (u.2 g a))
theorem eventually_iff_lem_14 (D : AuxStruct28 σ) : ∃ V : σ.I → Set (Fin (D.M + 1) → aux_sym_7787), (∀ i, 0 ∉ V i) ∧
    (∀ z, z ≠ 0 ∧ D.I ≤ aux_sym_407 σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i) ∧ ∀ᶠ i in σ.U, ∀ z ∈ V i, aux_sym_387 (D.f i) z ∈ V i := by
  obtain ⟨V, v0, a⟩ := eventually_iff_of_mvpoly_ideal_lem D.I
  refine ⟨V, v0, a, by_contra fun n => ?_⟩
  obtain ⟨z, hz⟩ := ((Ultrafilter.eventually_not.2 n).mono fun i => not_forall.1).choice
  obtain ⟨w, e⟩ := eventually_eq_lem_52 z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ (Classical.not_imp.1 q.1).1)
  obtain ⟨i, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := (hz.and (e.and (((a _).1 ⟨mt (D.nd w v.2) v.1, aux_lem_21274 D.maps v.2⟩).and (eventually_eq_lem_43 D w)))).exists
  rw [aux_sym_9620, aux_sym_1492] at aux_sym_4257
  exact aux_sym_1323 fun _ => aux_sym_4257
theorem eventually_ne_zero_lem_7 (D : AuxStruct28 σ) {x} (hx : x ∈ D.P) (h : σ.I → (Fin (D.M + 1) → aux_sym_7787) → ℝ)
    (hs : ∀ i (c : aux_sym_7787) z, c ≠ 0 → h i (c • z) = h i z) : ∃ z : Fin (D.M + 1) → σ.Q, z ≠ 0 ∧ D.I ≤ aux_sym_407 σ.Q z ∧ ∀ᶠ i in σ.U,
      h i (fun j => σ.rep (x j) i) ≤ h i (fun j => σ.rep (z j) i) ∧
        h i (fun j => σ.rep (aux_sym_387 D.F z j) i) ≤ h i (fun j => σ.rep (z j) i) := by
  obtain ⟨V, v0, a, b⟩ := eventually_iff_lem_14 D
  have k : ∀ᶠ i in σ.U, ∃ z, z ∈ V i ∧ h i (fun j => σ.rep (x j) i) ≤ h i z ∧ h i (aux_sym_387 (D.f i) z) ≤ h i z := by
    filter_upwards [b, (a x).1 ⟨hx.1, hx.2.1⟩, hx.2.2.2] with i b v ⟨m, n, c, l, e⟩
    have o : ∀ k, (aux_sym_387 (D.f i))^[k] (fun j => σ.rep (x j) i) ∈ V i := fun k => Set.MapsTo.iterate b k v
    obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := (Finset.range n).exists_max_image (fun k => h i ((aux_sym_387 (D.f i))^[k] fun j => σ.rep (x j) i))
      ⟨m, Finset.mem_range.2 l⟩
    refine ⟨_, o k, aux_sym_5555 0 (Finset.mem_range.2 (Nat.zero_lt_of_lt l)), ?_⟩
    rw [← Function.iterate_succ_apply' (aux_sym_387 (D.f i))]
    rcases (Nat.succ_le_of_lt (Finset.mem_range.1 aux_sym_5336)).eq_or_lt with r | r
    · rw [r, e, hs _ _ _ fun c0 => v0 i (by simpa only [e, c0, zero_smul] using o n)]
      exact aux_sym_5555 m (Finset.mem_range.2 l)
    · exact aux_sym_5555 _ (Finset.mem_range.2 r)
  obtain ⟨z, hz⟩ := k.choice
  obtain ⟨w, e⟩ := eventually_eq_lem_52 z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ q.1.1)
  refine ⟨w, v.1, v.2, ?_⟩
  filter_upwards [hz, e, eventually_eq_lem_43 D w] with i aux_sym_1323 aux_sym_1492 aux_sym_4257
  rw [aux_sym_4257, aux_sym_1492]
  exact aux_sym_1323.2

end
end AuxNs5267.aux_sym_9861
