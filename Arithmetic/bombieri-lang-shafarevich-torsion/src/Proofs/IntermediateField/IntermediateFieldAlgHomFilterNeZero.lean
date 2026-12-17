import Proofs.MvPolynomial.MvpolyMatrixDet56
set_option autoImplicit false

namespace aux_sym_7646.E
open Filter aux_sym_4033 aux_sym_4033.aux_sym_7037

theorem AuxNs249.aux_decl_418 {K : Type} [Field K] {c p : ℕ} (q : Fin c → ℕ) (z : ∀ h, Fin (q h) → K) (t : ∀ h, Fin p → Fin (q h) → K) :
    ∃ (Q : ℕ) (Z : Fin Q → K) (T : Fin c → Fin Q → Fin p → K), (∀ l, ∃ h i, Z l = z h i) ∧ (∀ h l, T h l ≠ 0 → ∃ i, Z l = z h i ∧ T h l = fun a => t h a i) ∧
      ∀ h a (F : K → K), ∑ l, T h l a * F (Z l) = ∑ i, t h a i * F (z h i) := by
  obtain ⟨Q, ⟨ε⟩⟩ := Finite.exists_equiv_fin (Σ h, Fin (q h))
  refine ⟨Q, fun l => z (ε.symm l).1 (ε.symm l).2, fun h l a => if (ε.symm l).1 = h then t (ε.symm l).1 a (ε.symm l).2 else 0, fun l => ⟨_, _, rfl⟩, fun h l n => ?_, fun h a F => ?_⟩
  · by_cases e : (ε.symm l).1 = h
    · subst e
      exact ⟨_, rfl, funext fun a => if_pos rfl⟩
    · exact (n (funext fun a => if_neg e)).elim
  · refine (ε.symm.sum_comp fun x => (if x.1 = h then t x.1 a x.2 else 0) * F (z x.1 x.2)).trans ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single h (fun h' _ n => by simp [n]) (by simp)]
    simp

theorem aux_lem_23866 : AuxStruct3 → AuxStruct338 → AuxNs289 → intermediateFieldEventuallyFilterDef_2 := by
  intro o e ex ι K _ _ _ p m y τ π top aux_sym_5436 h_step_47251 h
  classical
  obtain ⟨q₀, ξ, δ, tb, e1, e2⟩ := ex K p τ (top ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range y)) aux_sym_5436
  choose q z t h1 h2 h3 using fun O : {O : ValuationSubring K // Over ℚ O} => h O.1 O.2
  let g : ∀ O, Fin (p + 1) × (Fin m → Fin (q O)) → K := fun O w => aux_sym_62 τ w.1 * aux_decl_828 π fun s a => t O a (w.2 s)
  obtain ⟨s₁, aux_sym_5336⟩ := o.fld_2861 K _ (Set.range (algebraMap ℚ K)) (fun O => Set.range (g O)) (fun O => Set.finite_range _) fun O u =>
    ⟨⟨O, fun a => u ⟨a, rfl⟩⟩, Set.range_subset_iff.2 fun w => h3 _ w.1 w.2⟩
  obtain ⟨s₂, aux_sym_5555⟩ := o.fld_2861 K _ (Set.range (algebraMap ℚ K) ∪ Set.range y) (fun O => Set.range (g O) ∪ (Set.range (z O) ∪ Set.range fun i => (z O i)⁻¹))
    (fun O => (Set.finite_range _).union ((Set.finite_range _).union (Set.finite_range _))) fun O u => by
      have v := fun i => (h1 ⟨O, fun a => u (.inl ⟨a, rfl⟩)⟩ i).2 fun i => u (.inr ⟨i, rfl⟩)
      exact ⟨⟨O, fun a => u (.inl ⟨a, rfl⟩)⟩, Set.union_subset (Set.range_subset_iff.2 fun w => h3 _ w.1 w.2) (Set.union_subset
        (Set.range_subset_iff.2 fun i => (O.valuation_le_one_iff _).1 (v i).le)
        (Set.range_subset_iff.2 fun i => (O.valuation_le_one_iff _).1 ((map_inv₀ _ _).trans ((congrArg _ (v i)).trans inv_one)).le))⟩
  obtain ⟨c, ε, hε⟩ : ∃ (c : ℕ) (ε : Fin c → {O : ValuationSubring K // Over ℚ O}), ∀ O ∈ s₁ ∪ s₂, ∃ h, ε h = O :=
    ⟨_, fun h => (s₁ ∪ s₂).equivFin.symm h, fun O u => ⟨(s₁ ∪ s₂).equivFin ⟨O, u⟩, by simp⟩⟩
  obtain ⟨Q, Z, T, m1, aux_sym_1112, aux_sym_9946⟩ := AuxNs249.aux_decl_418 (fun h => q (ε h)) (fun h => z (ε h)) fun h => t (ε h)
  have aux_sym_1850 : ∀ (O : ValuationSubring K) (x : K), x ≠ 0 → x⁻¹ ∈ O → 1 ≤ O.valuation x := fun O x n a =>
    (inv_le_one₀ ((O.valuation.pos_iff).2 n)).1 ((map_inv₀ O.valuation x).ge.trans ((O.valuation_le_one_iff _).2 a))
  have aux_sym_5630 : ∀ (O : ValuationSubring K) h, Set.range (g (ε h)) ⊆ O → ∀ u : Option (Fin p) × (Fin m → Fin Q), 1 ≤ O.valuation (aux_decl_695 (u.1.elim 1 τ * aux_decl_828 π (T h ∘ u.2))) := by
    intro O h r u
    unfold aux_decl_695
    split_ifs with n
    · exact (map_one _).ge
    refine aux_sym_1850 O _ (inv_ne_zero n) ?_
    have nz : ∀ s, T h (u.2 s) ≠ 0 := fun s w => n (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun I _ => mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_univ s) (congrFun w _))))
    choose I _ hI using fun s => aux_sym_1112 h _ (nz s)
    obtain ⟨i, aux_sym_1143⟩ : ∃ i, aux_sym_62 τ i = u.1.elim 1 τ := by
      rcases u with ⟨_ | a, _⟩
      exacts [⟨0, rfl⟩, ⟨a.succ, rfl⟩]
    rw [inv_inv, ← aux_sym_1143, show T h ∘ u.2 = fun s a => t (ε h) a (I s) from funext hI]
    exact r ⟨(i, I), rfl⟩
  have z0 : ∀ l, Z l ≠ 0 := fun l => let ⟨h, i, w⟩ := m1 l; w.trans_ne (h1 (ε h) i).1
  have c1 := e.fld_1767 Unit _ K c (fun _ => 0) (fun h (u : Option (Fin p) × (Fin m → Fin Q)) => aux_decl_695 (u.1.elim 1 τ * aux_decl_828 π (T h ∘ u.2))) (fun _ _ => 0) fun O v _ => by
    obtain ⟨j, u, r⟩ := aux_sym_5336 O (Set.range_subset_iff.2 v)
    obtain ⟨h, rfl⟩ := hε j (Finset.mem_union_left _ u)
    exact ⟨h, fun k _ => aux_sym_5630 O h r k⟩
  have c2 := e.fld_1767 ι _ K c y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin Q) => aux_decl_695 (u.1.elim 1 τ * aux_decl_828 π (T h ∘ u.2)))
      fun l : Fin Q ⊕ Fin Q => auxDef_6053 (T h (l.elim id id)) (l.elim Z fun l => (Z l)⁻¹)) (fun _ _ => 0) fun O v w => by
    obtain ⟨j, u, r⟩ := aux_sym_5555 O (Set.union_subset (Set.range_subset_iff.2 v) (Set.range_subset_iff.2 w))
    obtain ⟨h, rfl⟩ := hε j (Finset.mem_union_right _ u)
    refine ⟨h, fun k _ => ?_⟩
    rcases k with k | l
    · exact aux_sym_5630 O h (Set.subset_union_left.trans r) k
    show 1 ≤ O.valuation (auxDef_6053 _ _)
    unfold auxDef_6053
    split_ifs with n
    · exact (map_one _).ge
    obtain ⟨i, aux_sym_1143, -⟩ := aux_sym_1112 h _ n
    rcases l with l | l
    · exact aux_sym_1850 O (Z l) (z0 l) (r (.inr (.inr ⟨i, congrArg _ aux_sym_1143.symm⟩)))
    · exact aux_sym_1850 O (Z l)⁻¹ (inv_ne_zero (z0 l)) (r (.inr (.inl ⟨i, aux_sym_1143.symm.trans (inv_inv _).symm⟩)))
  have aux_sym_7971 := fun t => (e.sized ι K y t).1 (top.ge IntermediateField.mem_top)
  have h_step_55982 := tb.comp_equiv finSumFinEquiv.symm
  have aux_sym_638 := fun l => ((e.sized _ K _ (Z l)).2 (h_step_55982.isAlgebraic_field.isAlgebraic _)).2 (fun a => δ (finSumFinEquiv.symm a)) fun a i =>
    (e2 _ _).trans (if_congr finSumFinEquiv.symm.injective.eq_iff rfl rfl)
  filter_upwards [c1, c2, eventually_ge_atTop (p + q₀), eventually_ge_atTop Q, eventually_ge_atTop c, eventually_ge_atTop m, eventually_all.2 fun I => aux_sym_7971 (π I),
    eventually_all.2 fun i => aux_sym_7971 (ξ i), eventually_all.2 fun l => (aux_sym_7971 (Z l)).and ((aux_sym_638 l).and (eventually_all.2 fun h => eventually_all.2 fun a => aux_sym_7971 (T h l a)))]
    with b a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 aux_sym_6807 E
  refine ⟨_, a3, Q, aux_sym_6438, c, aux_sym_6135, m, aux_sym_1912, fun a => finSumFinEquiv (.inl a), ξ ∘ finSumFinEquiv.symm, Z, fun l a => δ (finSumFinEquiv.symm a) (Z l), T, π,
    fun P _ w => (h_step_55982.1.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P w, finSumFinEquiv.injective.comp Sum.inl_injective,
    funext fun a => (e1 a).symm.trans (congrArg ξ (finSumFinEquiv.symm_apply_apply _).symm), h_step_47251, a7, fun i => ⟨h_step_55982.1.ne_zero i, aux_sym_10581 _⟩, fun l => ⟨z0 l, aux_sym_6807 l⟩, fun h a i => ?_, a1, a2⟩
  refine (aux_sym_9946 h a fun x => δ (finSumFinEquiv.symm i) x / x).trans ((h2 (ε h) _ a).symm.trans ?_)
  rw [← e1, e2]
  exact if_congr finSumFinEquiv.symm_apply_eq rfl rfl

end aux_sym_7646.E
