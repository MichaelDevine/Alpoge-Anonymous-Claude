import Proofs.MvPolynomial.MvpolyComplex2
set_option autoImplicit false

namespace aux_sym_7646.C
open Filter aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_7646.E

theorem aux_lem_25375 : AuxStruct259 → derivationSumDef_6 → eventuallyFilterDef_8 := by
  intro o ce ι K _ _ _ p m y τ π top aux_sym_5436 h_step_47251 h
  obtain ⟨q, c, z, Ξ, t, h1, h2, h3⟩ := ce ι K p m y τ π aux_sym_5436 h
  obtain ⟨δ, e2⟩ := (o.aux_sym_7306 ℚ K).2.1 p τ aux_sym_5436
  have aux_sym_1850 : ∀ (O : ValuationSubring K) (x : K), x ≠ 0 → x⁻¹ ∈ O → 1 ≤ O.valuation x := fun O x n a =>
    (inv_le_one₀ ((O.valuation.pos_iff).2 n)).1 ((map_inv₀ O.valuation x).ge.trans ((O.valuation_le_one_iff _).2 a))
  have aux_sym_7635 : ∀ (O : ValuationSubring K), ∀ x ∈ O, 1 ≤ O.valuation (aux_decl_695 x) := fun O x a => by
    unfold aux_decl_695
    split_ifs with n
    · exact (map_one _).ge
    exact aux_sym_1850 O _ (inv_ne_zero n) ((inv_inv x).symm ▸ a)
  have aux_sym_5630 : ∀ (O : ValuationSubring K) h, (∀ i (I : Fin m → Fin p), aux_sym_62 τ i * aux_decl_828 π (t h ∘ I) ∈ O) → (∀ u, Ξ h u ∈ O) → ∀ u, 1 ≤ O.valuation (aux_decl_164 τ π (Ξ h) (t h) u) := by
    rintro O h a b (⟨_ | i, I⟩ | u)
    exacts [aux_sym_7635 O _ (a 0 I), aux_sym_7635 O _ (a i.succ I), aux_sym_7635 O _ (b u)]
  have aux_sym_3836 : ∀ᶠ k in atTop, AuxNs295 k y τ π z Ξ t := (o.fld_1767 Unit _ K c _ _ _ fun O v _ => (h3 O v).imp fun h r k _ => aux_sym_5630 O h r.1 (fun u => (r.2 u).1) k).and
    (o.fld_1767 ι _ K c y _ _ fun O v w => (h3 O v).imp fun h r k => by
      rcases k with k | u
      · exact fun _ => aux_sym_5630 O h r.1 (fun u => (r.2 u).1) k
      intro a
      show 1 ≤ O.valuation (auxDef_6053 _ _)
      unfold auxDef_6053
      split_ifs with n
      · exact (map_one _).ge
      have e := ((r.2 _).2 w).resolve_right (aux_sym_1850 O _ (fun e => n (by simp [e])) a).not_gt
      rcases u with u | u
      · exact e.ge
      · exact ((map_inv₀ _ _).trans ((congrArg _ e).trans inv_one)).ge)
  have aux_sym_7971 := fun t => (o.sized ι K y t).1 (top.ge IntermediateField.mem_top)
  have aux_sym_638 := fun l => ((o.sized _ K τ (z l)).2 (isAlgebraic_algebraMap (⟨z l, (h1 l).2⟩ : IntermediateField.adjoin ℚ (Set.range τ)))).2 δ e2
  filter_upwards [aux_sym_3836, eventually_ge_atTop q, eventually_ge_atTop c, eventually_ge_atTop m, eventually_all.2 fun I => aux_sym_7971 (π I), eventually_all.2 fun a => aux_sym_7971 (τ a),
    eventually_all.2 fun l => (aux_sym_7971 (z l)).and (aux_sym_638 l), eventually_all.2 fun h => (eventually_all.2 fun u => aux_sym_7971 (Ξ h u)).and
      (eventually_all.2 fun a => eventually_all.2 fun b => aux_sym_7971 (t h a b))] with b a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 E
  exact ⟨q, a2, c, a3, m, aux_sym_6438, z, fun l a => δ a (z l), Ξ, t, π, fun P _ w => (aux_sym_5436.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P w,
    h_step_47251, aux_sym_6135, fun a => ⟨aux_sym_5436.ne_zero a, aux_sym_1912 a⟩, fun l => ⟨(h1 l).1, a7 l⟩, fun h => ⟨(aux_sym_10581 h).1, fun a i => ⟨(aux_sym_10581 h).2 a i, (h2 h (δ i) a).symm.trans (e2 i a)⟩⟩, a1⟩

end aux_sym_7646.C
