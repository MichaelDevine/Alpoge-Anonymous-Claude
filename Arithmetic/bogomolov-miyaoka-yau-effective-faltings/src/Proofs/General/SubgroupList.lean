import Proofs.General.AuxDefs44

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102

section
variable {d : ℕ}

private def listDef_4 (p q : Fin d) (k : ℕ) : List (Fin d) := (List.replicate k [p, q]).flatten

private lemma aux_lem_31667 {p q : Fin d} (h : p ≠ q) (k : ℕ) :
    aux_sym_22 (listDef_4 p q k) ∧ aux_sym_22 (q :: listDef_4 p q k) := by
  induction k with
  | zero => exact ⟨List.IsChain.nil, List.IsChain.singleton _⟩
  | succ k ih =>
    have hs : listDef_4 p q (k + 1) = p :: q :: listDef_4 p q k := by
      simp [listDef_4, List.replicate_succ]
    have h1 : aux_sym_22 (p :: q :: listDef_4 p q k) := List.IsChain.cons_cons h ih.2
    rw [hs]
    exact ⟨h1, List.IsChain.cons_cons (Ne.symm h) h1⟩

private lemma aux_eq_lem_4954 (p q : Fin d) (k : ℕ) :
    aux_sym_133 (listDef_4 p q k) = (gen p * gen q) ^ k := by
  induction k with
  | zero => simp [listDef_4, aux_sym_133]
  | succ k ih =>
    rw [pow_succ', ← ih]
    simp [listDef_4, aux_sym_133, List.replicate_succ, mul_assoc]

private lemma aux_lem_28510 (aux_sym_6672 : AuxNs40) {p q : Fin d} (h : p ≠ q) :
    ¬IsOfFinOrder (gen p * gen q) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, aux_sym_6640⟩
  have hl := (aux_sym_6672 d 1).unique ⟨(aux_lem_31667 h k).1, (aux_eq_lem_4954 p q k).trans aux_sym_6640⟩
    ⟨List.IsChain.nil, by simp [aux_sym_133]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [listDef_4, List.replicate_succ] at hl

end

theorem aux_lem_6090 : auxDef_13586 := by
  intro aux_sym_4681 d V _ _ ε S v p hp q hq hpq hεp h_step_19954 aux_sym_446
  have W := aux_sym_4681.aux_sym_7177 d V ε v
  have hgen : ∀ i, ε i = s(v, v) → auxDef_106 ε v (gen i) = v ∧ aux_sym_310 ε v (gen i) = gen i := by
    intro i hi
    rw [(W.2.2.2.1 i).1, (W.2.2.2.1 i).2, hi]
    simp [AuxNs102.aux_sym_159]
  set x : Order.aux_sym_348 (d + 2) := gen p * gen q with hx
  have hxv : auxDef_106 ε v x = v ∧ aux_sym_310 ε v x = x := by
    rw [hx, ((W.2.2.2.2 (gen p)).1 (gen q)).1, ((W.2.2.2.2 (gen p)).1 (gen q)).2, (hgen p hεp).1,
      (hgen p hεp).2, (hgen q h_step_19954).1, (hgen q h_step_19954).2]
    exact ⟨rfl, rfl⟩
  have aux_sym_5406 : ∀ k : ℕ, auxDef_106 ε v (x ^ k) = v ∧ aux_sym_310 ε v (x ^ k) = x ^ k := by
    intro k
    induction k with
    | zero => simp [W.2.1, W.2.2.1]
    | succ k ih =>
      rw [pow_succ, ((W.2.2.2.2 (x ^ k)).1 x).1, ((W.2.2.2.2 (x ^ k)).1 x).2, ih.1, ih.2, hxv.1, hxv.2]
      exact ⟨rfl, rfl⟩
  have hxS : x ∈ aux_sym_60 S :=
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨p, hp, rfl⟩) (Subgroup.subset_closure ⟨q, hq, rfl⟩)
  obtain ⟨N, hN, hN1⟩ := aux_sym_446
  have h_step_34140 : auxDef_106 ε v (aux_sym_160 S ^ N) = v := by
    rw [← (W.2.2.2.2 (aux_sym_160 S ^ N)).2.1, hN1, W.2.1]
  set f : ℤ → Order.aux_sym_348 (d + 2) := fun n => aux_sym_310 ε v (aux_sym_160 S ^ n) with hf
  have hper : Function.Periodic f N := by
    intro n
    simp only [hf]
    rw [add_comm n, zpow_add, zpow_natCast, ((W.2.2.2.2 (aux_sym_160 S ^ N)).1 _).2, hN1, h_step_34140, one_mul]
  have hsub : Set.range (fun k : ℕ => x ^ k) ⊆ f '' Set.Ico 0 N := by
    rintro _ ⟨k, rfl⟩
    have hoff : ¬aux_sym_10349 ε S v (x ^ k) := fun hoff =>
      ((aux_sym_4681.chain d V ε S v).2 (x ^ k) (Subgroup.pow_mem _ hxS k) hoff).1 ⟨N, hN, hN1⟩
    simp only [aux_sym_10349, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    obtain ⟨m, hm, hfm⟩ := hper.exists_mem_Ico₀ (by exact_mod_cast hN) n
    exact ⟨m, hm, by rw [← hfm, hf]; simp only; rw [← hn, (aux_sym_5406 k).2]⟩
  have hinj : Function.Injective fun k : ℕ => x ^ k :=
    injective_pow_iff_not_isOfFinOrder.2 (aux_lem_28510 aux_sym_4681.normalForm hpq)
  exact Set.infinite_range_of_injective hinj (((Set.finite_Ico 0 (N : ℤ)).image f).subset hsub)

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
