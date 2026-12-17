import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero6

noncomputable section

open MvPolynomial aux_sym_4033 aux_sym_7646.GeneralTypeCaseInternal AuxNs5267.aux_sym_2504.J

namespace aux_sym_7646.G

theorem aux_sym_8336.aux_lem_433 {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R}
    (h : IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤) : (⊤ : IntermediateField K R).FG :=
  h ▸ IntermediateField.fg_adjoin_of_finite ((Set.finite_range fun q : Fin N × Fin N => x q.1 / x q.2).subset
    fun _ ⟨i, j, e⟩ => ⟨(i, j), e.symm⟩)

open aux_sym_9435 aux_sym_1518 in
theorem aux_lem_11300 : AuxStruct148 → AuxNs3464 → auxDef_8023 → auxDef_3096 → auxDef_9492 := by
  intro _ aux_sym_5243 aux_sym_741 cr N n r r' K R _ _ _ _ x x' ψ ψ' v v' g ⟨z, D, m, tb, du, m0, aux_sym_5923, ge⟩ aux_sym_10448 O aux_sym_7136
  have f := aux_sym_4243 (aux_sym_8336.aux_lem_433 v.choose_spec.choose_spec.2.2.2) tb du
  obtain ⟨⟨u, c, h⟩, -⟩ := aux_sym_741 N n K R x z D O v f aux_sym_7136
  obtain ⟨⟨u', c', -⟩, -⟩ := aux_sym_741 N n K R x' z D O v' f aux_sym_7136
  obtain ⟨i, hi⟩ := ge O aux_sym_7136
  have aux_sym_3336 := pow_ne_zero m c.2.1
  have k : O.valuation (aux_sym_7980 D u ^ m) ≤ O.valuation (ψ' i) := ((map_pow _ _ _).trans_le
    (pow_le_pow_left' (cr N n K R x' z D O v' f aux_sym_7136 N r x ψ u' u g c' c.1) m)).trans (hi u' c'.1)
  have i0 : ψ' i ≠ 0 := (Valuation.pos_iff _).1 (((Valuation.pos_iff _).2 aux_sym_3336).trans_le k)
  obtain ⟨B, e, d, -⟩ := aux_sym_5243 N K R x O (aux_sym_82 (h m _ (aux_sym_5923 i))) aux_sym_7136
  obtain ⟨B', e', -, -, le⟩ := aux_sym_5243 r' K R ψ' O (Function.ne_iff.2 ⟨i, i0⟩) aux_sym_7136
  have a : ∀ j, ψ' j / aux_sym_7980 D u ^ m ∈ B := fun j => by
    have := h m _ (aux_sym_5923 j)
    rwa [← e] at this
  rw [aux_sym_10448 O aux_sym_7136, ← e, ← e']
  refine (le i i0).2 B d fun j => ?_
  rw [← div_div_div_cancel_right₀ aux_sym_3336, div_eq_mul_inv]
  exact B.mul_mem (a j) ((d _ (a i)).2 ((aux_sym_9242 aux_sym_3336).2 (((aux_sym_3308 aux_sym_3336).1 (d _ (a i)).1).antisymm k)))

end aux_sym_7646.G
