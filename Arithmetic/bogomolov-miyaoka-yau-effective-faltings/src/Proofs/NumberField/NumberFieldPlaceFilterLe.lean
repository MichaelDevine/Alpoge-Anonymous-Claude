import Proofs.General.AuxDefs36

namespace aux_sym_5167.AuxNs2369.aux_sym_126
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter AuxNs409 AuxStruct314

theorem log_sum_le_of_finset_lem_6 {E : Type} [Field E] (v : AbsoluteValue E ℝ) {R : Finset E} {a e : E} (h0 : 0 ∉ R) (h : a ≠ 0 ∧ e ∈ R) :
    Real.log (v (a / e)) ≤ Real.log (v a) + ∑ x ∈ R, Real.posLog (v x⁻¹) := by
  rw [div_eq_mul_inv, map_mul, Real.log_mul (v.ne_zero h.1) (v.ne_zero (inv_ne_zero (ne_of_mem_of_not_mem h.2 h0)))]
  exact add_le_add le_rfl ((le_max_right 0 _).trans
    (Finset.single_le_sum (f := fun x => Real.posLog (v x⁻¹)) (fun _ _ => Real.posLog_nonneg) h.2))

theorem aux_lem_24716 : auxDef_2862 := by
  intro _ E _ _ R α e α' e' h0 h h' hfin
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace E), ∀ v ∉ T, ∀ x ∈ Set.range α' ∪ R, v x = 1 := by
    refine ⟨((hfin.union R.finite_toSet).biUnion fun x hx => FinitePlace.hasFiniteMulSupport (x := x) ?_).toFinset,
      fun v aux_sym_6589 x hx => by_contra fun hn => aux_sym_6589 ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hx hn))⟩
    rcases hx with ⟨v, rfl⟩ | hx
    exacts [(h' v).1, ne_of_mem_of_not_mem hx h0]
  have hs : ∀ f : FinitePlace E → ℝ, (∀ v ∉ T, f v = 0) → ∑ᶠ v, f v = ∑ v ∈ T, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v aux_sym_6589 => by_contra fun hn => aux_sym_6589 (hf v hn)
  have h1 : ∀ x ∈ R, logHeight₁ x =
      ∑ v : InfinitePlace E, v.mult * Real.posLog (v x⁻¹) + ∑ v ∈ T, Real.posLog (v x⁻¹) := fun x hx => by
    rw [← logHeight₁_inv, NumberField.logHeight₁_eq, hs _ fun v aux_sym_6589 => by simp [hT v aux_sym_6589 x (Or.inr hx)]]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, add_add_add_comm,
    hs _ fun v aux_sym_6589 => by simp [hT v aux_sym_6589 _ (Or.inl ⟨v, rfl⟩), hT v aux_sym_6589 _ (Or.inr (h' v).2)],
    hs _ fun v aux_sym_6589 => by simp [hT v aux_sym_6589 _ (Or.inl ⟨v, rfl⟩)], Finset.sum_comm, Finset.sum_comm (s := R),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun v _ => ?_) (Finset.sum_le_sum fun v _ => log_sum_le_of_finset_lem_6 v.1 h0 (h' v))
  rw [← Finset.mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (log_sum_le_of_finset_lem_6 v.1 h0 (h v)) (Nat.cast_nonneg _)

end aux_sym_5167.AuxNs2369.aux_sym_126
