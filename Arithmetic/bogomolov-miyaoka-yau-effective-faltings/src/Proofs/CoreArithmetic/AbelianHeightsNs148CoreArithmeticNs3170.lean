import Proofs.LinearRecurrence.AbelianHeightsNs148CoreArithmetic612

noncomputable section

namespace Arithmetic2.EffectiveForm.AbelianHeightsNs148

open V.SchemeSetting SearchHeights Encodable

variable {α : Type} [Primcodable α]

@[reducible] def CoreArithmeticNs3170 (E : α → List SearchProcedure) (a : α) (c : CoreArithmeticNs156) : Prop :=
  (∀ p ∈ c.1, ∀ z, ¬ArtinGaloisNs2700 E (a, p) z) ∧ (∀ o ∈ c.2, ∀ x, ¬(ArtinGaloisNs846 o x ∧ IsLinearRecurrenceExistsPred2 (E a) x)) ∧
    ∀ x, ¬((∀ p ∈ c.1, ¬ArtinGaloisNs846 (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ c.2, ¬ArtinGaloisNs846 o x)

@[reducible] def sum_eq_lem_20 : CoreArithmeticNs1380 ⊕ CoreArithmeticNs96 → CoreArithmeticNs96 := Sum.elim (fun p => (p.1, p.2.2.2.1)) id

@[reducible] def CoreArithmeticModelNs (E : α → List SearchProcedure) (a : α) : CoreArithmeticNs1380 ⊕ CoreArithmeticNs96 → Prop :=
  Sum.elim (fun p => ∀ z, ¬ArtinGaloisNs2700 E (a, p) z) fun o => ∀ x, ¬(ArtinGaloisNs846 o x ∧ IsLinearRecurrenceExistsPred2 (E a) x)

theorem core_arithmetic_eq_of_computable_lem_72 (T : PolynomialRingsNs54) {E : α → List SearchProcedure} (hE : Computable E) :
    REPred fun b : α × CoreArithmeticNs156 => CoreArithmeticNs3170 E b.1 b.2 := by
  have hB := (T.empty _ _ (linear_recurrence_eq_of_computable_lem_6 T hE)).1
  have h_eq_hyp_9522 : LinearRecurrenceNs10 fun (a : α) x => IsLinearRecurrenceExistsPred2 (E a) x := ⟨E, hE, fun a x => Iff.rfl⟩
  have h_mem_hyp_3058 : LinearRecurrenceNs10 fun (q : α × CoreArithmeticNs96) x => ArtinGaloisNs846 q.2 x ∧ IsLinearRecurrenceExistsPred2 (E q.1) x :=
    T.val_fld_5320.and (T.val_fld_5320.comp (linear_recurrence_eq_zero_lem_32 T).1 Computable.snd Computable.snd)
      (T.val_fld_5320.comp h_eq_hyp_9522 Computable.fst Computable.snd)
  have hO := (T.empty _ _ h_mem_hyp_3058).1
  have h_exp_le_hyp_28 : LinearRecurrenceNs10 fun (q : (α × CoreArithmeticNs156) × CoreArithmeticNs1380) x => ¬ArtinGaloisNs846 (q.2.1, q.2.2.2.2.1) x :=
    T.val_fld_5320.comp (linear_recurrence_eq_zero_lem_32 T).2 ((computable_eq_lem_1158.comp Computable.snd).pair (computable_eq_lem_802.comp Computable.snd))
      Computable.snd
  have hNO : LinearRecurrenceNs10 fun (q : (α × CoreArithmeticNs156) × CoreArithmeticNs96) x => ¬ArtinGaloisNs846 q.2 x :=
    T.val_fld_5320.comp (linear_recurrence_eq_zero_lem_32 T).2 Computable.snd Computable.snd
  have h_step_hyp_9298 : LinearRecurrenceNs10 fun (b : α × CoreArithmeticNs156) x =>
      (∀ p ∈ b.2.1, ¬ArtinGaloisNs846 (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ b.2.2, ¬ArtinGaloisNs846 o x :=
    T.val_fld_5320.and (T.val_fld_5320.all h_exp_le_hyp_28 (Computable.fst.comp Computable.snd))
      (T.val_fld_5320.all hNO (Computable.snd.comp Computable.snd))
  have hC := (T.empty _ _ h_step_hyp_9298).1
  refine (T.enum.and
    (T.enum.all (P := fun bp : (α × CoreArithmeticNs156) × CoreArithmeticNs1380 => ∀ z, ¬ArtinGaloisNs2700 E (bp.1.1, bp.2) z)
      (T.enum.comp hB ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Computable.fst.comp Computable.snd))
    (T.enum.and
      (T.enum.all (P := fun core_arithmetic_eq_lem_13698 : (α × CoreArithmeticNs156) × CoreArithmeticNs96 => ∀ x, ¬(ArtinGaloisNs846 core_arithmetic_eq_lem_13698.2 x ∧ IsLinearRecurrenceExistsPred2 (E core_arithmetic_eq_lem_13698.1.1) x))
        (T.enum.comp hO ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.snd.comp Computable.snd)) hC)).of_eq fun b => Iff.rfl

omit [Primcodable α] in
theorem core_arithmetic_exists_lem_692 (T : PolynomialRingsNs54) (hK : IsArtinGaloisExistsPred18) (artinGaloisDef_254 : IsArtinGaloisExistsPred408) (h_step_hyp_24530 : MatrixLinearNs1024) (E : α → List SearchProcedure)
    (a : α) : ∃ c, CoreArithmeticNs3170 E a c := by
  classical
  obtain ⟨G, -, hG⟩ := (linear_recurrence_eq_zero_lem_32 T).2
  have hcov : ∀ x, ∃ s, CoreArithmeticModelNs E a s ∧ ArtinGaloisNs846 (sum_eq_lem_20 s) x := by
    intro x
    by_cases hx : IsLinearRecurrenceExistsPred2 (E a) x
    · obtain ⟨A, w', r, d, n, hA, hd, h_step_hyp_7254⟩ := h_step_hyp_24530 (E a) x hx
      refine ⟨Sum.inl (A, w', r, d, n), ?_, And.intro hA hd⟩
      rintro z ⟨⟨hA', hd'⟩, witt_subspace_prop_of_mvpoly_poly_lem_138, c, hc, coeff_ne_zero_of_val_lem⟩
      apply coeff_ne_zero_of_val_lem
      have := h_step_hyp_7254 (fun i => z (i + 1)) hA' hd' (z 0) witt_subspace_prop_of_mvpoly_poly_lem_138 c hc
      rwa [core_arithmetic_exists_lem_254] at this
    · obtain ⟨A, d, hA, hd, hout⟩ := artinGaloisDef_254 (E a) x hx
      exact ⟨Sum.inr (A, d), fun x' h => hout x' h.1.1 h.1.2 h.2, And.intro hA hd⟩
  let E' : ℕ → List SearchProcedure := fun i =>
    (decode (α := CoreArithmeticNs1380 ⊕ CoreArithmeticNs96) i).elim [] fun s => if CoreArithmeticModelNs E a s then G (sum_eq_lem_20 s) else []
  have triv : ∀ x, IsLinearRecurrenceExistsPred2 [] x := fun x => ⟨x, by simp⟩
  have h_step_hyp_50848 : ∀ s, CoreArithmeticModelNs E a s → E' (encode s) = G (sum_eq_lem_20 s) := fun s hs => by
    show Option.elim (decode (α := CoreArithmeticNs1380 ⊕ CoreArithmeticNs96) (encode s)) [] _ = _
    rw [encodek]
    exact ite_eq_left hs
  have h_not_hyp_42 : ∀ i x, ¬IsLinearRecurrenceExistsPred2 (E' i) x →
      ∃ s, decode (α := CoreArithmeticNs1380 ⊕ CoreArithmeticNs96) i = some s ∧ CoreArithmeticModelNs E a s ∧ ArtinGaloisNs846 (sum_eq_lem_20 s) x := by
    intro i x h
    cases hd : decode (α := CoreArithmeticNs1380 ⊕ CoreArithmeticNs96) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := CoreArithmeticNs1380 ⊕ CoreArithmeticNs96) i) [] _ = _
        rw [hd]
        rfl
      exact (h (e ▸ triv x)).elim
    | some s =>
      by_cases hs : CoreArithmeticModelNs E a s
      · refine ⟨s, rfl, hs, ?_⟩
        have e : E' i = G (sum_eq_lem_20 s) := by
          show Option.elim (decode (α := CoreArithmeticNs1380 ⊕ CoreArithmeticNs96) i) [] _ = _
          rw [hd]
          exact ite_eq_left hs
        by_contra hn
        exact h (e ▸ (hG _ x).1 hn)
      · have e : E' i = [] := by
          show Option.elim (decode (α := CoreArithmeticNs1380 ⊕ CoreArithmeticNs96) i) [] _ = _
          rw [hd]
          exact ite_eq_right hs
        exact (h (e ▸ triv x)).elim
  have hfin : ∃ N, ∀ x, ∃ i ≤ N, ¬IsLinearRecurrenceExistsPred2 (E' i) x := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hK E' h
    obtain ⟨s, hs, hxs⟩ := hcov x
    have := hx (encode s)
    rw [h_step_hyp_50848 s hs] at this
    exact (hG _ x).2 this hxs
  obtain ⟨N, hN⟩ := hfin
  let L : List (CoreArithmeticNs1380 ⊕ CoreArithmeticNs96) :=
    ((List.range (N + 1)).filterMap fun i => decode (α := CoreArithmeticNs1380 ⊕ CoreArithmeticNs96) i).filter fun s => decide (CoreArithmeticModelNs E a s)
  have hL : ∀ s ∈ L, CoreArithmeticModelNs E a s := fun s hs => of_decide_eq_true (List.mem_filter.1 hs).2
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
    obtain ⟨i, hi, h_coeff_eq_hyp_48⟩ := hN x
    obtain ⟨s, hd, hs, core_arithmetic_prop_lem_2620⟩ := h_not_hyp_42 i x h_coeff_eq_hyp_48
    have hsL : s ∈ L := List.mem_filter.2
      ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi), hd⟩, decide_eq_true hs⟩
    cases s with
    | inl p => exact h1 p (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) core_arithmetic_prop_lem_2620
    | inr o => exact h2 o (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) core_arithmetic_prop_lem_2620

end Arithmetic2.EffectiveForm.AbelianHeightsNs148
