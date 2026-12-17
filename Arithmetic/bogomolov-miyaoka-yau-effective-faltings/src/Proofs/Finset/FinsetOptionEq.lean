import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

def aux_sym_9069 (S : AuxNs5357 L) (E : Finset S.aux_sym_10325) (C : E → AuxNs200 L Ω F) :
    (Σ i, aux_sym_9762 L (S.finsetDef_117 C i)) → Σ i, aux_sym_9762 L (S.finsetDef_117 C i)
  | ⟨.inl i, P⟩ =>
    if h : (⟨i, P⟩ : S.aux_sym_10325) ∈ E then S.aux_decl_74 C ⟨⟨i, P⟩, h⟩ none
    else if h' : S.aux_sym_2786 ⟨i, P⟩ ∈ E then S.aux_decl_74 C ⟨S.aux_sym_2786 ⟨i, P⟩, h'⟩ (some 0)
    else S.aux_sym_6542 C (S.aux_sym_2786 ⟨i, P⟩)
  | ⟨.inr e, P⟩ =>
    if P = (C e).pt none then S.aux_sym_6542 C e.1
    else if P = (C e).pt (some 0) then S.aux_sym_6542 C (S.aux_sym_2786 e.1)
    else ⟨.inr e, P⟩

section
variable (S : AuxNs5357 L) (E : Finset S.aux_sym_10325) (C : E → AuxNs200 L Ω F)

theorem aux_sym_5560 (β : S.aux_sym_10325) : aux_sym_9069 S E C (S.aux_sym_6542 C β) =
    if h : β ∈ E then S.aux_decl_74 C ⟨β, h⟩ none
    else if h' : S.aux_sym_2786 β ∈ E then S.aux_decl_74 C ⟨S.aux_sym_2786 β, h'⟩ (some 0)
    else S.aux_sym_6542 C (S.aux_sym_2786 β) := rfl

theorem aux_sym_9326 (e : E) (l : Option L) : aux_sym_9069 S E C (S.aux_decl_74 C e l) =
    if (C e).pt l = (C e).pt none then S.aux_sym_6542 C e.1
    else if (C e).pt l = (C e).pt (some 0) then S.aux_sym_6542 C (S.aux_sym_2786 e.1)
    else S.aux_decl_74 C e l := rfl

def optionDef_113 : (Σ i, aux_sym_9762 L (S.finsetDef_117 C i)) → Option S.aux_sym_10325
  | ⟨.inl i, P⟩ => some ⟨i, P⟩
  | ⟨.inr _, _⟩ => none

def optionDef_68 : (Σ i, aux_sym_9762 L (S.finsetDef_117 C i)) → Option (Σ e : E, aux_sym_9762 L (C e).K)
  | ⟨.inl _, _⟩ => none
  | ⟨.inr e, P⟩ => some ⟨e, P⟩

theorem aux_eq_lem_2415 {β β' : S.aux_sym_10325} (h : S.aux_sym_6542 C β = S.aux_sym_6542 C β') : β = β' := by
  have := congrArg (optionDef_113 S E C) h
  simpa [optionDef_113, AuxNs5357.aux_sym_6542] using this

theorem eq_of_option_lem_93 {e e' : E} {l l' : Option L} (h : S.aux_decl_74 C e l = S.aux_decl_74 C e' l') : e = e' ∧ l = l' := by
  have h1 := congrArg (optionDef_68 S E C) h
  simp only [optionDef_68, AuxNs5357.aux_decl_74, Option.some.injEq] at h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h1
  exact ⟨rfl, (C e).line.bij.1 (eq_of_heq h2)⟩

theorem ne_of_option_lem_4 (β : S.aux_sym_10325) (e : E) (l : Option L) : S.aux_sym_6542 C β ≠ S.aux_decl_74 C e l := by
  intro h
  have := congrArg (optionDef_113 S E C) h
  simp [optionDef_113, AuxNs5357.aux_sym_6542, AuxNs5357.aux_decl_74] at this

theorem aux_eq_lem_1413 (β : S.aux_sym_10325) : (S.aux_sym_6542 C β).1 = .inl β.1 := rfl
theorem eq_of_option_lem_9 (e : E) (l : Option L) : (S.aux_decl_74 C e l).1 = .inr e := rfl

end

theorem aux_iff_lem_1052 (S : AuxNs5357 L) (β : S.aux_sym_10325) : β ∈ S.aux_decl_114 ↔ S.aux_sym_2786 β ≠ β := by
  simp [AuxNs5357.aux_decl_114]

theorem aux_lem_25758 : auxDef_7026 := by
  intro L Ω F _ _ _ _ S E C hE
  have h_step_17482 : ∀ e : E, Function.Injective (C e).pt := fun e => (C e).line.bij.1
  have aux_sym_1930 : ∀ e : E, (C e).pt (some 0) ≠ (C e).pt none := fun e h => by simpa using h_step_17482 e h
  have h_step_19063 : ∀ e : E, S.aux_sym_2786 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have h_step_9828 : ∀ e : E, aux_sym_9069 S E C (S.aux_decl_74 C e none) = S.aux_sym_6542 C e.1 := by
    intro e; rw [aux_sym_9326]; simp
  have h_step_31867 : ∀ e : E, aux_sym_9069 S E C (S.aux_decl_74 C e (some 0)) = S.aux_sym_6542 C (S.aux_sym_2786 e.1) := by
    intro e; rw [aux_sym_9326]; simp [aux_sym_1930 e]
  have h_step_54667 : ∀ (e : E) l, l ≠ 0 → aux_sym_9069 S E C (S.aux_decl_74 C e (some l)) = S.aux_decl_74 C e (some l) := by
    intro e l hl; rw [aux_sym_9326]
    have h1 : (C e).pt (some l) ≠ (C e).pt none := fun h => by simpa using h_step_17482 e h
    have h2 : (C e).pt (some l) ≠ (C e).pt (some 0) := fun h => hl (by simpa using h_step_17482 e h)
    simp [h1, h2]
  have h_step_7834 : ∀ β (h : β ∈ E), aux_sym_9069 S E C (S.aux_sym_6542 C β) = S.aux_decl_74 C ⟨β, h⟩ none := by
    intro β h; rw [aux_sym_5560]; simp [h]
  have h_step_48134 : ∀ β, β ∉ E → ∀ h' : S.aux_sym_2786 β ∈ E, aux_sym_9069 S E C (S.aux_sym_6542 C β) = S.aux_decl_74 C ⟨S.aux_sym_2786 β, h'⟩ (some 0) := by
    intro β h h'; rw [aux_sym_5560]; simp [h, h']
  have h_step_40591 : ∀ β, β ∉ E → S.aux_sym_2786 β ∉ E → aux_sym_9069 S E C (S.aux_sym_6542 C β) = S.aux_sym_6542 C (S.aux_sym_2786 β) := by
    intro β h h'; rw [aux_sym_5560]; simp [h, h']
  have cases : ∀ β' : Σ i, aux_sym_9762 L (S.finsetDef_117 C i), (∃ β, β' = S.aux_sym_6542 C β) ∨ ∃ e l, β' = S.aux_decl_74 C e l := by
    rintro ⟨i | e, P⟩
    · exact Or.inl ⟨⟨i, P⟩, rfl⟩
    · obtain ⟨l, hl⟩ := (C e).line.bij.2 P
      exact Or.inr ⟨e, l, by rw [AuxNs5357.aux_decl_74, hl]⟩
  have h_step_46251 : ∀ (e : E) (l : Option L), l = none ∨ l = some 0 ∨ ∃ l', l = some l' ∧ l' ≠ 0 := by
    intro e l
    rcases l with _ | l'
    · exact Or.inl rfl
    · by_cases h : l' = 0
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  refine ⟨⟨aux_sym_9069 S E C, ?_, ?_, ?_, h_step_40591, fun e => h_step_7834 e.1 e.2, ?_, h_step_54667⟩⟩
  · intro β'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [h_step_7834 β h, h_step_9828]
      · by_cases h' : S.aux_sym_2786 β ∈ E
        · rw [h_step_48134 β h h', h_step_31867, S.aux_sym_5386]
        · rw [h_step_40591 β h h', h_step_40591 _ h' (by rwa [S.aux_sym_5386]), S.aux_sym_5386]
    · rcases h_step_46251 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [h_step_9828, h_step_7834 e.1 e.2]
      · rw [h_step_31867, h_step_48134 _ (h_step_19063 e) (by rw [S.aux_sym_5386]; exact e.2)]
        simp only [S.aux_sym_5386]
      · rw [h_step_54667 e l' hl, h_step_54667 e l' hl]
  · apply Set.Finite.subset ((S.fin.image (S.aux_sym_6542 C)).union
      (Set.finite_range fun p : E × Bool => S.aux_decl_74 C p.1 (if p.2 then none else some 0)))
    intro β' hβ'
    simp only [Set.mem_setOf_eq] at hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · left
      refine ⟨β, ?_, rfl⟩
      show S.aux_sym_2786 β ≠ β
      intro hb
      by_cases h : β ∈ E
      · exact (hE β h).2 (by rwa [hb])
      · exact hβ' (by rw [h_step_40591 β h (by rwa [hb]), hb])
    · right
      rcases h_step_46251 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · exact ⟨(e, true), rfl⟩
      · exact ⟨(e, false), rfl⟩
      · exact (hβ' (h_step_54667 e l' hl)).elim
  · intro β' hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [h_step_7834 β h, eq_of_option_lem_9, aux_eq_lem_1413]; simp
      · by_cases h' : S.aux_sym_2786 β ∈ E
        · rw [h_step_48134 β h h', eq_of_option_lem_9, aux_eq_lem_1413]; simp
        · rw [h_step_40591 β h h'] at hβ' ⊢
          rw [aux_eq_lem_1413, aux_eq_lem_1413]
          have hb : S.aux_sym_2786 β ≠ β := fun hb => hβ' (by rw [hb])
          have := S.other β hb
          intro h2; exact this (Sum.inl_injective h2)
    · rcases h_step_46251 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [h_step_9828, eq_of_option_lem_9, aux_eq_lem_1413]; simp
      · rw [h_step_31867, eq_of_option_lem_9, aux_eq_lem_1413]; simp
      · exact (hβ' (h_step_54667 e l' hl)).elim
  · intro e
    have := h_step_48134 (S.aux_sym_2786 e.1) (h_step_19063 e) (by rw [S.aux_sym_5386]; exact e.2)
    rw [this]
    simp only [S.aux_sym_5386]

end aux_sym_5167.AuxNs6291.AuxNs2339
