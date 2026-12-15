import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

def absAbsDef_24 (S : MatrixLinearNs2202 L) (E : Finset S.CoreArithmeticNs3758) (C : E → CutOutInWeight L Ω F) :
    (Σ i, Place L (S.IsAbsPropPred22 C i)) → Σ i, Place L (S.IsAbsPropPred22 C i)
  | ⟨.inl i, P⟩ =>
    if h : (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ E then S.coreArithmeticDef_18 C ⟨⟨i, P⟩, h⟩ none
    else if h' : S.matrix_linear_eq_lem_3368 ⟨i, P⟩ ∈ E then S.coreArithmeticDef_18 C ⟨S.matrix_linear_eq_lem_3368 ⟨i, P⟩, h'⟩ (some 0)
    else S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 ⟨i, P⟩)
  | ⟨.inr e, P⟩ =>
    if P = (C e).pt none then S.core_arithmetic_eq_lem_15082 C e.1
    else if P = (C e).pt (some 0) then S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 e.1)
    else ⟨.inr e, P⟩

section
variable (S : MatrixLinearNs2202 L) (E : Finset S.CoreArithmeticNs3758) (C : E → CutOutInWeight L Ω F)

theorem core_arithmetic_mem_lem_644 (β : S.CoreArithmeticNs3758) : absAbsDef_24 S E C (S.core_arithmetic_eq_lem_15082 C β) =
    if h : β ∈ E then S.coreArithmeticDef_18 C ⟨β, h⟩ none
    else if h' : S.matrix_linear_eq_lem_3368 β ∈ E then S.coreArithmeticDef_18 C ⟨S.matrix_linear_eq_lem_3368 β, h'⟩ (some 0)
    else S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 β) := rfl

theorem core_arithmetic_eq_lem_21726 (e : E) (l : Option L) : absAbsDef_24 S E C (S.coreArithmeticDef_18 C e l) =
    if (C e).pt l = (C e).pt none then S.core_arithmetic_eq_lem_15082 C e.1
    else if (C e).pt l = (C e).pt (some 0) then S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 e.1)
    else S.coreArithmeticDef_18 C e l := rfl

def absDef_444 : (Σ i, Place L (S.IsAbsPropPred22 C i)) → Option S.CoreArithmeticNs3758
  | ⟨.inl i, P⟩ => some ⟨i, P⟩
  | ⟨.inr _, _⟩ => none

def absDef_252 : (Σ i, Place L (S.IsAbsPropPred22 C i)) → Option (Σ e : E, Place L (C e).K)
  | ⟨.inl _, _⟩ => none
  | ⟨.inr e, P⟩ => some ⟨e, P⟩

theorem core_arithmetic_eq_lem_3534 {β β' : S.CoreArithmeticNs3758} (h : S.core_arithmetic_eq_lem_15082 C β = S.core_arithmetic_eq_lem_15082 C β') : β = β' := by
  have := congrArg (absDef_444 S E C) h
  simpa [absDef_444, MatrixLinearNs2202.core_arithmetic_eq_lem_15082] using this

theorem core_arithmetic_eq_lem_24032 {e e' : E} {l l' : Option L} (h : S.coreArithmeticDef_18 C e l = S.coreArithmeticDef_18 C e' l') : e = e' ∧ l = l' := by
  have h1 := congrArg (absDef_252 S E C) h
  simp only [absDef_252, MatrixLinearNs2202.coreArithmeticDef_18, Option.some.injEq] at h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h1
  exact ⟨rfl, (C e).line.bij.1 (eq_of_heq h2)⟩

theorem core_arithmetic_ne_lem_236 (β : S.CoreArithmeticNs3758) (e : E) (l : Option L) : S.core_arithmetic_eq_lem_15082 C β ≠ S.coreArithmeticDef_18 C e l := by
  intro h
  have := congrArg (absDef_444 S E C) h
  simp [absDef_444, MatrixLinearNs2202.core_arithmetic_eq_lem_15082, MatrixLinearNs2202.coreArithmeticDef_18] at this

theorem core_arithmetic_eq_lem_2002 (β : S.CoreArithmeticNs3758) : (S.core_arithmetic_eq_lem_15082 C β).1 = .inl β.1 := rfl
theorem core_arithmetic_iff_lem_178 (e : E) (l : Option L) : (S.coreArithmeticDef_18 C e l).1 = .inr e := rfl

end

theorem core_arithmetic_iff_lem_542 (S : MatrixLinearNs2202 L) (β : S.CoreArithmeticNs3758) : β ∈ S.convexMeasureDef_14 ↔ S.matrix_linear_eq_lem_3368 β ≠ β := by
  simp [MatrixLinearNs2202.convexMeasureDef_14]

theorem inj_eq_lem_420 : IsArtinGaloisEqPred1102 := by
  intro L Ω F _ _ _ _ S E C hE
  have h_step_hyp_19746 : ∀ e : E, Function.Injective (C e).pt := fun e => (C e).line.bij.1
  have core_arithmetic_le_lem_1142 : ∀ e : E, (C e).pt (some 0) ≠ (C e).pt none := fun e h => by simpa using h_step_hyp_19746 e h
  have h_eq_hyp_3362 : ∀ e : E, S.matrix_linear_eq_lem_3368 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have h_step_hyp_11190 : ∀ e : E, absAbsDef_24 S E C (S.coreArithmeticDef_18 C e none) = S.core_arithmetic_eq_lem_15082 C e.1 := by
    intro e; rw [core_arithmetic_eq_lem_21726]; simp
  have h_lt_hyp_1284 : ∀ e : E, absAbsDef_24 S E C (S.coreArithmeticDef_18 C e (some 0)) = S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 e.1) := by
    intro e; rw [core_arithmetic_eq_lem_21726]; simp [core_arithmetic_le_lem_1142 e]
  have h_step_hyp_61780 : ∀ (e : E) l, l ≠ 0 → absAbsDef_24 S E C (S.coreArithmeticDef_18 C e (some l)) = S.coreArithmeticDef_18 C e (some l) := by
    intro e l hl; rw [core_arithmetic_eq_lem_21726]
    have h1 : (C e).pt (some l) ≠ (C e).pt none := fun h => by simpa using h_step_hyp_19746 e h
    have h2 : (C e).pt (some l) ≠ (C e).pt (some 0) := fun h => hl (by simpa using h_step_hyp_19746 e h)
    simp [h1, h2]
  have h_step_hyp_8904 : ∀ β (h : β ∈ E), absAbsDef_24 S E C (S.core_arithmetic_eq_lem_15082 C β) = S.coreArithmeticDef_18 C ⟨β, h⟩ none := by
    intro β h; rw [core_arithmetic_mem_lem_644]; simp [h]
  have h_step_hyp_54360 : ∀ β, β ∉ E → ∀ h' : S.matrix_linear_eq_lem_3368 β ∈ E, absAbsDef_24 S E C (S.core_arithmetic_eq_lem_15082 C β) = S.coreArithmeticDef_18 C ⟨S.matrix_linear_eq_lem_3368 β, h'⟩ (some 0) := by
    intro β h h'; rw [core_arithmetic_mem_lem_644]; simp [h, h']
  have h_step_hyp_45984 : ∀ β, β ∉ E → S.matrix_linear_eq_lem_3368 β ∉ E → absAbsDef_24 S E C (S.core_arithmetic_eq_lem_15082 C β) = S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 β) := by
    intro β h h'; rw [core_arithmetic_mem_lem_644]; simp [h, h']
  have cases : ∀ β' : Σ i, Place L (S.IsAbsPropPred22 C i), (∃ β, β' = S.core_arithmetic_eq_lem_15082 C β) ∨ ∃ e l, β' = S.coreArithmeticDef_18 C e l := by
    rintro ⟨i | e, P⟩
    · exact Or.inl ⟨⟨i, P⟩, rfl⟩
    · obtain ⟨l, hl⟩ := (C e).line.bij.2 P
      exact Or.inr ⟨e, l, by rw [MatrixLinearNs2202.coreArithmeticDef_18, hl]⟩
  have h_step_hyp_52254 : ∀ (e : E) (l : Option L), l = none ∨ l = some 0 ∨ ∃ l', l = some l' ∧ l' ≠ 0 := by
    intro e l
    rcases l with _ | l'
    · exact Or.inl rfl
    · by_cases h : l' = 0
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  refine ⟨⟨absAbsDef_24 S E C, ?_, ?_, ?_, h_step_hyp_45984, fun e => h_step_hyp_8904 e.1 e.2, ?_, h_step_hyp_61780⟩⟩
  · intro β'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [h_step_hyp_8904 β h, h_step_hyp_11190]
      · by_cases h' : S.matrix_linear_eq_lem_3368 β ∈ E
        · rw [h_step_hyp_54360 β h h', h_lt_hyp_1284, S.prop_fld_1118]
        · rw [h_step_hyp_45984 β h h', h_step_hyp_45984 _ h' (by rwa [S.prop_fld_1118]), S.prop_fld_1118]
    · rcases h_step_hyp_52254 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [h_step_hyp_11190, h_step_hyp_8904 e.1 e.2]
      · rw [h_lt_hyp_1284, h_step_hyp_54360 _ (h_eq_hyp_3362 e) (by rw [S.prop_fld_1118]; exact e.2)]
        simp only [S.prop_fld_1118]
      · rw [h_step_hyp_61780 e l' hl, h_step_hyp_61780 e l' hl]
  · apply Set.Finite.subset ((S.fin.image (S.core_arithmetic_eq_lem_15082 C)).union
      (Set.finite_range fun p : E × Bool => S.coreArithmeticDef_18 C p.1 (if p.2 then none else some 0)))
    intro β' hβ'
    simp only [Set.mem_setOf_eq] at hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · left
      refine ⟨β, ?_, rfl⟩
      show S.matrix_linear_eq_lem_3368 β ≠ β
      intro hb
      by_cases h : β ∈ E
      · exact (hE β h).2 (by rwa [hb])
      · exact hβ' (by rw [h_step_hyp_45984 β h (by rwa [hb]), hb])
    · right
      rcases h_step_hyp_52254 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · exact ⟨(e, true), rfl⟩
      · exact ⟨(e, false), rfl⟩
      · exact (hβ' (h_step_hyp_61780 e l' hl)).elim
  · intro β' hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [h_step_hyp_8904 β h, core_arithmetic_iff_lem_178, core_arithmetic_eq_lem_2002]; simp
      · by_cases h' : S.matrix_linear_eq_lem_3368 β ∈ E
        · rw [h_step_hyp_54360 β h h', core_arithmetic_iff_lem_178, core_arithmetic_eq_lem_2002]; simp
        · rw [h_step_hyp_45984 β h h'] at hβ' ⊢
          rw [core_arithmetic_eq_lem_2002, core_arithmetic_eq_lem_2002]
          have hb : S.matrix_linear_eq_lem_3368 β ≠ β := fun hb => hβ' (by rw [hb])
          have := S.other β hb
          intro h2; exact this (Sum.inl_injective h2)
    · rcases h_step_hyp_52254 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [h_step_hyp_11190, core_arithmetic_iff_lem_178, core_arithmetic_eq_lem_2002]; simp
      · rw [h_lt_hyp_1284, core_arithmetic_iff_lem_178, core_arithmetic_eq_lem_2002]; simp
      · exact (hβ' (h_step_hyp_61780 e l' hl)).elim
  · intro e
    have := h_step_hyp_54360 (S.matrix_linear_eq_lem_3368 e.1) (h_eq_hyp_3362 e) (by rw [S.prop_fld_1118]; exact e.2)
    rw [this]
    simp only [S.prop_fld_1118]

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
