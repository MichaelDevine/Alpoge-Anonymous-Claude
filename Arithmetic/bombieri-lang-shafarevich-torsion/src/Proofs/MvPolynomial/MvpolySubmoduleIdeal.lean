import Proofs.MvPolynomial.MvpolyPolyLinearMap
set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.MvpolySubmoduleNs9
open MvPolynomial Filter AuxNs5946 aux_sym_10601.A
variable {ι : Type} [Fintype ι] {U Z : Set (ι → ℂ)}

def aux_sym_6371 (Z : Set (ι → ℂ)) : Ideal (aux_sym_360 ι) := ⨅ x ∈ Z, RingHom.ker (eval x)
omit [Fintype ι] in
theorem eval_iff_lem_5 {A : aux_sym_360 ι} : A ∈ aux_sym_6371 Z ↔ ∀ x ∈ Z, eval x A = 0 := by simp only [aux_sym_6371, Ideal.mem_iInf, RingHom.mem_ker]

omit [Fintype ι] in
theorem aux_lem_11576 {b : ℕ} (h : aux_sym_8737 b U Z) : aux_sym_223 U Z := by
  obtain ⟨A, -, e⟩ := h
  exact ⟨Set.range A, e.trans (Set.ext fun x => and_congr_right fun _ => (Set.forall_mem_range (p := fun B => eval x B = 0)).symm)⟩

theorem eventually_filter_lem_10 (h : aux_sym_223 U Z) : ∀ᶠ b in atTop, aux_sym_8737 b U Z := by
  obtain ⟨T, e⟩ := h
  obtain ⟨S, hS⟩ : (Ideal.span T).FG := IsNoetherian.noetherian _
  filter_upwards [eventually_ge_atTop S.card, eventually_ge_atTop (S.sup totalDegree)] with b h1 h2
  refine ⟨fun i => if h : (i : ℕ) < S.card then (S.equivFin.symm ⟨i, h⟩).1 else 0, fun i => ?_, e.trans (Set.ext fun x => and_congr_right fun _ =>
    ⟨fun h i => ?_, fun h A hA => ?_⟩)⟩
  · dsimp only
    split_ifs with h
    · exact (Finset.le_sup (f := totalDegree) (S.equivFin.symm ⟨i, h⟩).2).trans h2
    · simp
  · dsimp only
    split_ifs with h'
    · exact (Ideal.span_le (I := RingHom.ker (eval x))).2 h (hS.le (Ideal.subset_span (S.equivFin.symm ⟨i, h'⟩).2))
    · exact map_zero _
  · refine (Ideal.span_le (I := RingHom.ker (eval x))).2 (fun B hB => ?_) (hS.ge (Ideal.subset_span hA))
    have := h ⟨S.equivFin ⟨B, hB⟩, (S.equivFin ⟨B, hB⟩).2.trans_le h1⟩
    simpa using this

theorem eventually_filter_of_eval_lem (aux_sym_1460 : idealComplexEventuallyDef_2) (op : ∀ x ∈ U, ∃ g : aux_sym_360 ι, eval x g ≠ 0 ∧ ∀ y, eval y g ≠ 0 → y ∈ U) (h : auxDef_7465 U Z) : ∀ᶠ b in atTop, aux_sym_8737 b U Z ∧ auxDef_5201 b Z := by
  refine (eventually_filter_lem_10 h.1).and ?_
  obtain ⟨⟨T, e⟩, ⟨x, hx⟩, pr⟩ := h
  obtain ⟨g, aux_sym_6713, hg⟩ := op x (e.le hx).1
  refine aux_sym_1460 ι (aux_sym_6371 Z) Z ⟨fun t => ?_, fun {A B} m => (pr A B (eval_iff_lem_5.1 m)).imp eval_iff_lem_5.2 eval_iff_lem_5.2⟩ (fun y hy A m => eval_iff_lem_5.1 m y hy)
    (mem_iInf_of_mem g (mem_iInf_of_mem (fun m => aux_sym_6713 (eval_iff_lem_5.1 m x hx)) fun y hy =>
      e.ge ⟨hg y hy.2, fun A hA => hy.1 (eval_iff_lem_5.2 fun z hz => (e.le hz).2 A hA)⟩))
  exact aux_sym_6713 (eval_iff_lem_5.1 (t.ge (Submodule.mem_top (x := g))) x hx)

theorem aux_sym_353 (aux_sym_9101 : complexEvalDef_4) (aux_sym_1460 : idealComplexEventuallyDef_2) : auxDef_5444 := by
  refine fun N M => ⟨fun Y => ⟨fun b h => ⟨⟨aux_lem_11576 h.1, aux_sym_9101 _ b Y h.2.1⟩, h.2.2⟩, fun h => (eventually_filter_of_eval_lem aux_sym_1460 (fun x hx => ?_) h.1).mono fun b c => ⟨c.1, c.2, h.2⟩⟩,
    fun Γ => ⟨fun b h => ⟨⟨aux_lem_11576 h.1, aux_sym_9101 _ b Γ h.2.1⟩, h.2.2⟩, fun h => (eventually_filter_of_eval_lem aux_sym_1460 (fun x hx => ?_) h.1).mono fun b c => ⟨c.1, c.2, h.2⟩⟩,
    fun R h => eventually_filter_lem_10 h⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact ⟨X i, (eval_X i).trans_ne hi, fun y hy => Function.ne_iff.2 ⟨i, (eval_X i).symm.trans_ne hy⟩⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx.2
    refine ⟨X (.inl i) * X (.inr j), ?_, fun y hy => ?_⟩
    · rw [map_mul, eval_X, eval_X]
      exact mul_ne_zero hi hj
    · rw [map_mul, eval_X, eval_X] at hy
      exact ⟨Function.ne_iff.2 ⟨i, left_ne_zero_of_mul hy⟩, Function.ne_iff.2 ⟨j, right_ne_zero_of_mul hy⟩⟩
end aux_sym_4970.MvpolySubmoduleNs9
