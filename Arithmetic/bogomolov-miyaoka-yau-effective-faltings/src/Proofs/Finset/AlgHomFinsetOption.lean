import Proofs.Finset.FinsetOptionEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def finsetDef_438 {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (E : Finset S.aux_sym_10325) (C : E → AuxNs200 L Ω F) (x : aux_sym_9762 Ω F) :
    Σ i, aux_sym_9762 L (S.finsetDef_117 C i) :=
  if h : ∃ e : E, M.Over x e.1 then S.aux_decl_74 C h.choose ((C h.choose).τ x) else S.aux_sym_6542 C (M.sp x)

def aux_sym_8959 {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (E : Finset S.aux_sym_10325) (C : E → AuxNs200 L Ω F) :
    (Σ i, aux_sym_9762 L (S.finsetDef_117 C i)) → F
  | ⟨.inl i, P⟩ => M.par ⟨i, P⟩
  | ⟨.inr e, P⟩ => if P = (C e).pt none then (C e).z⁻¹
    else (C e).z - algebraMap Ω F (algebraMap L Ω ((Function.surjInv (C e).line.bij.2 P).getD 0))

theorem aux_eq_lem_10438 (S : AuxNs5357 L) {β β' : S.aux_sym_10325} (h : S.aux_sym_2786 β = S.aux_sym_2786 β') : β = β' := by
  rw [← S.aux_sym_5386 β, h, S.aux_sym_5386]

theorem aux_lem_23818 : auxDef_3209 := by
  intro L Ω F _ _ _ _ _ S E C hE I M
  have h_step_17482 : ∀ e : E, Function.Injective (C e).pt := fun e => (C e).line.bij.1
  have h_step_19063 : ∀ e : E, S.aux_sym_2786 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have aux_sym_6565 : ∀ x (e : E) (β : S.aux_sym_10325), M.Over x e.1 → M.Over x β → β = e.1 ∨ S.aux_sym_2786 β = e.1 := by
    intro x e β h h'
    unfold AuxStruct121.Over at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl (h'.symm.trans h)
    · exact Or.inr (h'.symm.trans h)
    · exact Or.inr (by rw [← h', h, S.aux_sym_5386])
    · exact Or.inl (aux_eq_lem_10438 S (h'.symm.trans h))
  have uniq : ∀ x (e e' : E), M.Over x e.1 → M.Over x e'.1 → e = e' := by
    intro x e e' h h'
    rcases aux_sym_6565 x e e'.1 h h' with h2 | h2
    · exact (Subtype.ext h2).symm
    · exact absurd (h2 ▸ e.2) (h_step_19063 e')
  have h_step_38657 : ∀ x (e : E), M.Over x e.1 → finsetDef_438 M E C x = S.aux_decl_74 C e ((C e).τ x) := by
    intro x e h
    have hh : ∃ e : E, M.Over x e.1 := ⟨e, h⟩
    have he : hh.choose = e := uniq x _ _ hh.choose_spec h
    unfold finsetDef_438
    rw [dif_pos hh]
    rw [he]
  have h_step_19300 : ∀ x, (¬∃ e : E, M.Over x e.1) → finsetDef_438 M E C x = S.aux_sym_6542 C (M.sp x) := by
    intro x h
    unfold finsetDef_438
    rw [dif_neg h]
  have h_step_2018 : ∀ e : E, I.aux_sym_2786 (S.aux_decl_74 C e none) = S.aux_sym_6542 C e.1 := by
    intro e; rw [← I.head e, I.aux_sym_5386]
  have h_step_27463 : ∀ e : E, I.aux_sym_2786 (S.aux_decl_74 C e (some 0)) = S.aux_sym_6542 C (S.aux_sym_2786 e.1) := by
    intro e; rw [← I.tail e, I.aux_sym_5386]
  have cases : ∀ β' : Σ i, aux_sym_9762 L (S.finsetDef_117 C i), (∃ β, β' = S.aux_sym_6542 C β) ∨ ∃ e l, β' = S.aux_decl_74 C e l := by
    rintro ⟨i | e, P⟩
    · exact Or.inl ⟨⟨i, P⟩, rfl⟩
    · obtain ⟨l, hl⟩ := (C e).line.bij.2 P
      exact Or.inr ⟨e, l, by rw [AuxNs5357.aux_decl_74, hl]⟩
  have h_step_46251 : ∀ (l : Option L), l = none ∨ l = some 0 ∨ ∃ l', l = some l' ∧ l' ≠ 0 := by
    intro l
    rcases l with _ | l'
    · exact Or.inl rfl
    · by_cases h : l' = 0
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  refine ⟨finsetDef_438 M E C, aux_sym_8959 M E C, ⟨?_, ?_, fun β => rfl, fun e => ?_, fun e l => ?_, ⟨?_, ?_⟩, cases⟩⟩
  ·
    intro β h h' x
    show finsetDef_438 M E C x = S.aux_sym_6542 C β ∨ finsetDef_438 M E C x = I.aux_sym_2786 (S.aux_sym_6542 C β) ↔ _
    rw [I.keep β h h']
    by_cases hx : ∃ e : E, M.Over x e.1
    · obtain ⟨e, he⟩ := hx
      rw [h_step_38657 x e he]
      constructor
      · rintro (h2 | h2)
        · exact absurd h2.symm (ne_of_option_lem_4 S E C _ _ _)
        · exact absurd h2.symm (ne_of_option_lem_4 S E C _ _ _)
      · intro h2
        rcases aux_sym_6565 x e β he h2 with h3 | h3
        · exact absurd (h3 ▸ e.2) h
        · exact absurd (h3 ▸ e.2) h'
    · rw [h_step_19300 x hx]
      constructor
      · rintro (h2 | h2)
        · exact Or.inl (aux_eq_lem_2415 S E C h2)
        · exact Or.inr (aux_eq_lem_2415 S E C h2)
      · rintro (h2 | h2)
        · exact Or.inl (by rw [h2])
        · exact Or.inr (by rw [h2])
  ·
    intro e l x
    show finsetDef_438 M E C x = S.aux_decl_74 C e l ∨ finsetDef_438 M E C x = I.aux_sym_2786 (S.aux_decl_74 C e l) ↔ _
    by_cases hx : ∃ e : E, M.Over x e.1
    · obtain ⟨e', aux_sym_7719⟩ := hx
      rw [h_step_38657 x e' aux_sym_7719]
      constructor
      · intro h2
        have main : S.aux_decl_74 C e' ((C e').τ x) = S.aux_decl_74 C e l → M.Over x e.1 ∧ (C e).τ x = l := by
          intro h3
          obtain ⟨rfl, h4⟩ := eq_of_option_lem_93 S E C h3
          exact ⟨aux_sym_7719, h4⟩
        rcases h2 with h2 | h2
        · exact main h2
        · rcases h_step_46251 l with rfl | rfl | ⟨l', rfl, hl⟩
          · rw [h_step_2018] at h2; exact absurd h2.symm (ne_of_option_lem_4 S E C _ _ _)
          · rw [h_step_27463] at h2; exact absurd h2.symm (ne_of_option_lem_4 S E C _ _ _)
          · rw [I.free e l' hl] at h2; exact main h2
      · rintro ⟨h2, h3⟩
        have := uniq x e' e aux_sym_7719 h2
        subst this
        exact Or.inl (by rw [h3])
    · rw [h_step_19300 x hx]
      constructor
      · intro h2
        exfalso
        rcases h2 with h2 | h2
        · exact ne_of_option_lem_4 S E C _ _ _ h2
        · rcases h_step_46251 l with rfl | rfl | ⟨l', rfl, hl⟩
          · rw [h_step_2018] at h2
            exact hx ⟨e, Or.inl (aux_eq_lem_2415 S E C h2)⟩
          · rw [h_step_27463] at h2
            exact hx ⟨e, Or.inr (aux_eq_lem_2415 S E C h2)⟩
          · rw [I.free e l' hl] at h2
            exact ne_of_option_lem_4 S E C _ _ _ h2
      · rintro ⟨h2, -⟩
        exact absurd ⟨e, h2⟩ hx
  ·
    show (if (C e).pt none = (C e).pt none then (C e).z⁻¹ else _) = _
    rw [if_pos rfl]
  ·
    show (if (C e).pt (some l) = (C e).pt none then (C e).z⁻¹ else _) = _
    have h1 : (C e).pt (some l) ≠ (C e).pt none := fun h => by simpa using h_step_17482 e h
    rw [if_neg h1]
    have h2 : Function.surjInv (C e).line.bij.2 ((C e).pt (some l)) = some l :=
      h_step_17482 e (Function.surjInv_eq (C e).line.bij.2 _)
    rw [h2]
    rfl
  ·
    intro β
    refine (aux_iff_lem_1052 I.auxDef_223 _).trans ?_
    show I.aux_sym_2786 (S.aux_sym_6542 C β) ≠ S.aux_sym_6542 C β ↔ _
    rw [aux_iff_lem_1052]
    by_cases h : β ∈ E
    · rw [I.head ⟨β, h⟩]
      have := (hE β h).1
      rw [aux_iff_lem_1052] at this
      exact ⟨fun _ => this, fun _ h2 => ne_of_option_lem_4 S E C _ _ _ h2.symm⟩
    · by_cases h' : S.aux_sym_2786 β ∈ E
      · have t := I.tail ⟨S.aux_sym_2786 β, h'⟩
        simp only [S.aux_sym_5386] at t
        rw [t]
        have := (hE _ h').1
        rw [aux_iff_lem_1052, S.aux_sym_5386] at this
        exact ⟨fun _ h2 => this h2.symm, fun _ h2 => ne_of_option_lem_4 S E C _ _ _ h2.symm⟩
      · rw [I.keep β h h']
        exact ⟨fun h2 h3 => h2 (by rw [h3]), fun h2 h3 => h2 (aux_eq_lem_2415 S E C h3)⟩
  ·
    intro e l
    refine (aux_iff_lem_1052 I.auxDef_223 _).trans ?_
    show I.aux_sym_2786 (S.aux_decl_74 C e l) ≠ S.aux_decl_74 C e l ↔ _
    rcases h_step_46251 l with rfl | rfl | ⟨l', rfl, hl⟩
    · rw [h_step_2018]
      simp only [true_or, iff_true]
      exact ne_of_option_lem_4 S E C _ _ _
    · rw [h_step_27463]
      simp only [or_true, iff_true]
      exact ne_of_option_lem_4 S E C _ _ _
    · rw [I.free e l' hl]
      simp [hl]

end aux_sym_5167.AuxNs6291.AuxNs2339
