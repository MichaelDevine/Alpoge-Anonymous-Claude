import Proofs.Polynomial.PolyComplexComputable

noncomputable section

namespace aux_sym_5167.aux_sym_7037.AuxNs1850

open V.aux_sym_956 AuxNs5782 Encodable

variable {α : Type} [Primcodable α]

@[reducible] def aux_sym_8606 (E : α → List AuxNs44) (a : α) (c : AuxNs306) : Prop :=
  (∀ p ∈ c.1, ∀ z, ¬aux_sym_9380 E (a, p) z) ∧ (∀ o ∈ c.2, ∀ x, ¬(AuxStruct101 o x ∧ auxDef_258 (E a) x)) ∧
    ∀ x, ¬((∀ p ∈ c.1, ¬AuxStruct101 (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ c.2, ¬AuxStruct101 o x)

@[reducible] def aux_sym_110 : AuxNs2423 ⊕ AuxStruct21 → AuxStruct21 := Sum.elim (fun p => (p.1, p.2.2.2.1)) id

@[reducible] def AuxNs91 (E : α → List AuxNs44) (a : α) : AuxNs2423 ⊕ AuxStruct21 → Prop :=
  Sum.elim (fun p => ∀ z, ¬aux_sym_9380 E (a, p) z) fun o => ∀ x, ¬(AuxStruct101 o x ∧ auxDef_258 (E a) x)

theorem of_computable_list_lem_3 (T : AuxNs210) {E : α → List AuxNs44} (hE : Computable E) :
    REPred fun b : α × AuxNs306 => aux_sym_8606 E b.1 b.2 := by
  have hB := (T.empty _ _ (of_computable_list_lem T hE)).1
  have h_step_54327 : AuxNs344 fun (a : α) x => auxDef_258 (E a) x := ⟨E, hE, fun a x => Iff.rfl⟩
  have h_step_39395 : AuxNs344 fun (q : α × AuxStruct21) x => AuxStruct101 q.2 x ∧ auxDef_258 (E q.1) x :=
    T.fld_2339.and (T.fld_2339.comp (list_lem_6 T).1 Computable.snd Computable.snd)
      (T.fld_2339.comp h_step_54327 Computable.fst Computable.snd)
  have hO := (T.empty _ _ h_step_39395).1
  have h_step_15713 : AuxNs344 fun (q : (α × AuxNs306) × AuxNs2423) x => ¬AuxStruct101 (q.2.1, q.2.2.2.2.1) x :=
    T.fld_2339.comp (list_lem_6 T).2 ((computable_lem_777.comp Computable.snd).pair (computable_lem_518.comp Computable.snd))
      Computable.snd
  have hNO : AuxNs344 fun (q : (α × AuxNs306) × AuxStruct21) x => ¬AuxStruct101 q.2 x :=
    T.fld_2339.comp (list_lem_6 T).2 Computable.snd Computable.snd
  have h_step_8171 : AuxNs344 fun (b : α × AuxNs306) x =>
      (∀ p ∈ b.2.1, ¬AuxStruct101 (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ b.2.2, ¬AuxStruct101 o x :=
    T.fld_2339.and (T.fld_2339.all h_step_15713 (Computable.fst.comp Computable.snd))
      (T.fld_2339.all hNO (Computable.snd.comp Computable.snd))
  have hC := (T.empty _ _ h_step_8171).1
  refine (T.enum.and
    (T.enum.all (P := fun bp : (α × AuxNs306) × AuxNs2423 => ∀ z, ¬aux_sym_9380 E (bp.1.1, bp.2) z)
      (T.enum.comp hB ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Computable.fst.comp Computable.snd))
    (T.enum.and
      (T.enum.all (P := fun aux_sym_5987 : (α × AuxNs306) × AuxStruct21 => ∀ x, ¬(AuxStruct101 aux_sym_5987.2 x ∧ auxDef_258 (E aux_sym_5987.1.1) x))
        (T.enum.comp hO ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.snd.comp Computable.snd)) hC)).of_eq fun b => Iff.rfl

omit [Primcodable α] in
theorem exists_of_list_lem_2 (T : AuxNs210) (hK : listDef_5) (aux_sym_1499 : auxDef_10232) (h_step_21720 : AuxNs2684) (E : α → List AuxNs44)
    (a : α) : ∃ c, aux_sym_8606 E a c := by
  classical
  obtain ⟨G, -, hG⟩ := (list_lem_6 T).2
  have hcov : ∀ x, ∃ s, AuxNs91 E a s ∧ AuxStruct101 (aux_sym_110 s) x := by
    intro x
    by_cases hx : auxDef_258 (E a) x
    · obtain ⟨A, w', r, d, n, hA, hd, h_step_6366⟩ := h_step_21720 (E a) x hx
      refine ⟨Sum.inl (A, w', r, d, n), ?_, And.intro hA hd⟩
      rintro z ⟨⟨hA', hd'⟩, aux_sym_5102, c, hc, aux_sym_8036⟩
      apply aux_sym_8036
      have := h_step_6366 (fun i => z (i + 1)) hA' hd' (z 0) aux_sym_5102 c hc
      rwa [eq_of_complex_lem_185] at this
    · obtain ⟨A, d, hA, hd, hout⟩ := aux_sym_1499 (E a) x hx
      exact ⟨Sum.inr (A, d), fun x' h => hout x' h.1.1 h.1.2 h.2, And.intro hA hd⟩
  let E' : ℕ → List AuxNs44 := fun i =>
    (decode (α := AuxNs2423 ⊕ AuxStruct21) i).elim [] fun s => if AuxNs91 E a s then G (aux_sym_110 s) else []
  have triv : ∀ x, auxDef_258 [] x := fun x => ⟨x, by simp⟩
  have h_step_45028 : ∀ s, AuxNs91 E a s → E' (encode s) = G (aux_sym_110 s) := fun s hs => by
    show Option.elim (decode (α := AuxNs2423 ⊕ AuxStruct21) (encode s)) [] _ = _
    rw [encodek]
    exact ite_eq_left hs
  have h_step_11406 : ∀ i x, ¬auxDef_258 (E' i) x →
      ∃ s, decode (α := AuxNs2423 ⊕ AuxStruct21) i = some s ∧ AuxNs91 E a s ∧ AuxStruct101 (aux_sym_110 s) x := by
    intro i x h
    cases hd : decode (α := AuxNs2423 ⊕ AuxStruct21) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := AuxNs2423 ⊕ AuxStruct21) i) [] _ = _
        rw [hd]
        rfl
      exact (h (e ▸ triv x)).elim
    | some s =>
      by_cases hs : AuxNs91 E a s
      · refine ⟨s, rfl, hs, ?_⟩
        have e : E' i = G (aux_sym_110 s) := by
          show Option.elim (decode (α := AuxNs2423 ⊕ AuxStruct21) i) [] _ = _
          rw [hd]
          exact ite_eq_left hs
        by_contra hn
        exact h (e ▸ (hG _ x).1 hn)
      · have e : E' i = [] := by
          show Option.elim (decode (α := AuxNs2423 ⊕ AuxStruct21) i) [] _ = _
          rw [hd]
          exact ite_eq_right hs
        exact (h (e ▸ triv x)).elim
  have hfin : ∃ N, ∀ x, ∃ i ≤ N, ¬auxDef_258 (E' i) x := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hK E' h
    obtain ⟨s, hs, hxs⟩ := hcov x
    have := hx (encode s)
    rw [h_step_45028 s hs] at this
    exact (hG _ x).2 this hxs
  obtain ⟨N, hN⟩ := hfin
  let L : List (AuxNs2423 ⊕ AuxStruct21) :=
    ((List.range (N + 1)).filterMap fun i => decode (α := AuxNs2423 ⊕ AuxStruct21) i).filter fun s => decide (AuxNs91 E a s)
  have hL : ∀ s ∈ L, AuxNs91 E a s := fun s hs => of_decide_eq_true (List.mem_filter.1 hs).2
  refine ⟨(L.filterMap Sum.getLeft?, L.filterMap Sum.getRight?), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨s, hsL, hs⟩ := List.mem_filterMap.1 hp
    cases s with
    | inl p' => cases hs; exact hL _ hsL
    | inr o => cases hs
  · intro o ho
    obtain ⟨s, hsL, hs⟩ := List.mem_filterMap.1 ho
    cases s with
    | inl p => cases hs
    | inr o' => cases hs; exact hL _ hsL
  · rintro x ⟨h1, h2⟩
    obtain ⟨i, hi, h_step_45126⟩ := hN x
    obtain ⟨s, hd, hs, aux_sym_7472⟩ := h_step_11406 i x h_step_45126
    have hsL : s ∈ L := List.mem_filter.2
      ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi), hd⟩, decide_eq_true hs⟩
    cases s with
    | inl p => exact h1 p (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) aux_sym_7472
    | inr o => exact h2 o (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) aux_sym_7472

end aux_sym_5167.aux_sym_7037.AuxNs1850
