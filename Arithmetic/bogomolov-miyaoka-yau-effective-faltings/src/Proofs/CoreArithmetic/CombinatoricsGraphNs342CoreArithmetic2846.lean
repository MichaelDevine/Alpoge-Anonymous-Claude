import Proofs.CoreArithmetic.CombinatoricsGraphNs342AbsAbs24

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def coreArithmeticDef_2846 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (E : Finset S.CoreArithmeticNs3758) (C : E → CutOutInWeight L Ω F) (x : Place Ω F) :
    Σ i, Place L (S.IsAbsPropPred22 C i) :=
  if h : ∃ e : E, M.Over x e.1 then S.coreArithmeticDef_18 C h.choose ((C h.choose).τ x) else S.core_arithmetic_eq_lem_15082 C (M.sp x)

def absDef_474 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (E : Finset S.CoreArithmeticNs3758) (C : E → CutOutInWeight L Ω F) :
    (Σ i, Place L (S.IsAbsPropPred22 C i)) → F
  | ⟨.inl i, P⟩ => M.par ⟨i, P⟩
  | ⟨.inr e, P⟩ => if P = (C e).pt none then (C e).z⁻¹
    else (C e).z - algebraMap Ω F (algebraMap L Ω ((Function.surjInv (C e).line.bij.2 P).getD 0))

theorem core_arithmetic_eq_lem_16152 (S : MatrixLinearNs2202 L) {β β' : S.CoreArithmeticNs3758} (h : S.matrix_linear_eq_lem_3368 β = S.matrix_linear_eq_lem_3368 β') : β = β' := by
  rw [← S.prop_fld_1118 β, h, S.prop_fld_1118]

theorem inj_eq_lem_386 : IsArtinGaloisEqPred512 := by
  intro L Ω F _ _ _ _ _ S E C hE I M
  have h_step_hyp_19746 : ∀ e : E, Function.Injective (C e).pt := fun e => (C e).line.bij.1
  have h_eq_hyp_3362 : ∀ e : E, S.matrix_linear_eq_lem_3368 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have core_arithmetic_le_of_exp_norm_lem : ∀ x (e : E) (β : S.CoreArithmeticNs3758), M.Over x e.1 → M.Over x β → β = e.1 ∨ S.matrix_linear_eq_lem_3368 β = e.1 := by
    intro x e β h h'
    unfold ComplexAnalyticNs64.Over at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl (h'.symm.trans h)
    · exact Or.inr (h'.symm.trans h)
    · exact Or.inr (by rw [← h', h, S.prop_fld_1118])
    · exact Or.inl (core_arithmetic_eq_lem_16152 S (h'.symm.trans h))
  have uniq : ∀ x (e e' : E), M.Over x e.1 → M.Over x e'.1 → e = e' := by
    intro x e e' h h'
    rcases core_arithmetic_le_of_exp_norm_lem x e e'.1 h h' with h2 | h2
    · exact (Subtype.ext h2).symm
    · exact absurd (h2 ▸ e.2) (h_eq_hyp_3362 e')
  have h_step_hyp_43752 : ∀ x (e : E), M.Over x e.1 → coreArithmeticDef_2846 M E C x = S.coreArithmeticDef_18 C e ((C e).τ x) := by
    intro x e h
    have hh : ∃ e : E, M.Over x e.1 := ⟨e, h⟩
    have he : hh.choose = e := uniq x _ _ hh.choose_spec h
    unfold coreArithmeticDef_2846
    rw [dif_pos hh]
    rw [he]
  have h_step_hyp_21818 : ∀ x, (¬∃ e : E, M.Over x e.1) → coreArithmeticDef_2846 M E C x = S.core_arithmetic_eq_lem_15082 C (M.sp x) := by
    intro x h
    unfold coreArithmeticDef_2846
    rw [dif_neg h]
  have h_step_hyp_2354 : ∀ e : E, I.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e none) = S.core_arithmetic_eq_lem_15082 C e.1 := by
    intro e; rw [← I.head e, I.prop_fld_1118]
  have h_step_hyp_31124 : ∀ e : E, I.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e (some 0)) = S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 e.1) := by
    intro e; rw [← I.tail e, I.prop_fld_1118]
  have cases : ∀ β' : Σ i, Place L (S.IsAbsPropPred22 C i), (∃ β, β' = S.core_arithmetic_eq_lem_15082 C β) ∨ ∃ e l, β' = S.coreArithmeticDef_18 C e l := by
    rintro ⟨i | e, P⟩
    · exact Or.inl ⟨⟨i, P⟩, rfl⟩
    · obtain ⟨l, hl⟩ := (C e).line.bij.2 P
      exact Or.inr ⟨e, l, by rw [MatrixLinearNs2202.coreArithmeticDef_18, hl]⟩
  have h_step_hyp_52254 : ∀ (l : Option L), l = none ∨ l = some 0 ∨ ∃ l', l = some l' ∧ l' ≠ 0 := by
    intro l
    rcases l with _ | l'
    · exact Or.inl rfl
    · by_cases h : l' = 0
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  refine ⟨coreArithmeticDef_2846 M E C, absDef_474 M E C, ⟨?_, ?_, fun β => rfl, fun e => ?_, fun e l => ?_, ⟨?_, ?_⟩, cases⟩⟩
  ·
    intro β h h' x
    show coreArithmeticDef_2846 M E C x = S.core_arithmetic_eq_lem_15082 C β ∨ coreArithmeticDef_2846 M E C x = I.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β) ↔ _
    rw [I.keep β h h']
    by_cases hx : ∃ e : E, M.Over x e.1
    · obtain ⟨e, he⟩ := hx
      rw [h_step_hyp_43752 x e he]
      constructor
      · rintro (h2 | h2)
        · exact absurd h2.symm (core_arithmetic_ne_lem_236 S E C _ _ _)
        · exact absurd h2.symm (core_arithmetic_ne_lem_236 S E C _ _ _)
      · intro h2
        rcases core_arithmetic_le_of_exp_norm_lem x e β he h2 with h3 | h3
        · exact absurd (h3 ▸ e.2) h
        · exact absurd (h3 ▸ e.2) h'
    · rw [h_step_hyp_21818 x hx]
      constructor
      · rintro (h2 | h2)
        · exact Or.inl (core_arithmetic_eq_lem_3534 S E C h2)
        · exact Or.inr (core_arithmetic_eq_lem_3534 S E C h2)
      · rintro (h2 | h2)
        · exact Or.inl (by rw [h2])
        · exact Or.inr (by rw [h2])
  ·
    intro e l x
    show coreArithmeticDef_2846 M E C x = S.coreArithmeticDef_18 C e l ∨ coreArithmeticDef_2846 M E C x = I.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e l) ↔ _
    by_cases hx : ∃ e : E, M.Over x e.1
    · obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := hx
      rw [h_step_hyp_43752 x e' matrix_linear_eq_zero_lem_1192]
      constructor
      · intro h2
        have main : S.coreArithmeticDef_18 C e' ((C e').τ x) = S.coreArithmeticDef_18 C e l → M.Over x e.1 ∧ (C e).τ x = l := by
          intro h3
          obtain ⟨rfl, h4⟩ := core_arithmetic_eq_lem_24032 S E C h3
          exact ⟨matrix_linear_eq_zero_lem_1192, h4⟩
        rcases h2 with h2 | h2
        · exact main h2
        · rcases h_step_hyp_52254 l with rfl | rfl | ⟨l', rfl, hl⟩
          · rw [h_step_hyp_2354] at h2; exact absurd h2.symm (core_arithmetic_ne_lem_236 S E C _ _ _)
          · rw [h_step_hyp_31124] at h2; exact absurd h2.symm (core_arithmetic_ne_lem_236 S E C _ _ _)
          · rw [I.free e l' hl] at h2; exact main h2
      · rintro ⟨h2, h3⟩
        have := uniq x e' e matrix_linear_eq_zero_lem_1192 h2
        subst this
        exact Or.inl (by rw [h3])
    · rw [h_step_hyp_21818 x hx]
      constructor
      · intro h2
        exfalso
        rcases h2 with h2 | h2
        · exact core_arithmetic_ne_lem_236 S E C _ _ _ h2
        · rcases h_step_hyp_52254 l with rfl | rfl | ⟨l', rfl, hl⟩
          · rw [h_step_hyp_2354] at h2
            exact hx ⟨e, Or.inl (core_arithmetic_eq_lem_3534 S E C h2)⟩
          · rw [h_step_hyp_31124] at h2
            exact hx ⟨e, Or.inr (core_arithmetic_eq_lem_3534 S E C h2)⟩
          · rw [I.free e l' hl] at h2
            exact core_arithmetic_ne_lem_236 S E C _ _ _ h2
      · rintro ⟨h2, -⟩
        exact absurd ⟨e, h2⟩ hx
  ·
    show (if (C e).pt none = (C e).pt none then (C e).z⁻¹ else _) = _
    rw [if_pos rfl]
  ·
    show (if (C e).pt (some l) = (C e).pt none then (C e).z⁻¹ else _) = _
    have h1 : (C e).pt (some l) ≠ (C e).pt none := fun h => by simpa using h_step_hyp_19746 e h
    rw [if_neg h1]
    have h2 : Function.surjInv (C e).line.bij.2 ((C e).pt (some l)) = some l :=
      h_step_hyp_19746 e (Function.surjInv_eq (C e).line.bij.2 _)
    rw [h2]
    rfl
  ·
    intro β
    refine (core_arithmetic_iff_lem_542 I.coreArithmeticDef_86 _).trans ?_
    show I.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β) ≠ S.core_arithmetic_eq_lem_15082 C β ↔ _
    rw [core_arithmetic_iff_lem_542]
    by_cases h : β ∈ E
    · rw [I.head ⟨β, h⟩]
      have := (hE β h).1
      rw [core_arithmetic_iff_lem_542] at this
      exact ⟨fun _ => this, fun _ h2 => core_arithmetic_ne_lem_236 S E C _ _ _ h2.symm⟩
    · by_cases h' : S.matrix_linear_eq_lem_3368 β ∈ E
      · have t := I.tail ⟨S.matrix_linear_eq_lem_3368 β, h'⟩
        simp only [S.prop_fld_1118] at t
        rw [t]
        have := (hE _ h').1
        rw [core_arithmetic_iff_lem_542, S.prop_fld_1118] at this
        exact ⟨fun _ h2 => this h2.symm, fun _ h2 => core_arithmetic_ne_lem_236 S E C _ _ _ h2.symm⟩
      · rw [I.keep β h h']
        exact ⟨fun h2 h3 => h2 (by rw [h3]), fun h2 h3 => h2 (core_arithmetic_eq_lem_3534 S E C h3)⟩
  ·
    intro e l
    refine (core_arithmetic_iff_lem_542 I.coreArithmeticDef_86 _).trans ?_
    show I.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e l) ≠ S.coreArithmeticDef_18 C e l ↔ _
    rcases h_step_hyp_52254 l with rfl | rfl | ⟨l', rfl, hl⟩
    · rw [h_step_hyp_2354]
      simp only [true_or, iff_true]
      exact core_arithmetic_ne_lem_236 S E C _ _ _
    · rw [h_step_hyp_31124]
      simp only [or_true, iff_true]
      exact core_arithmetic_ne_lem_236 S E C _ _ _
    · rw [I.free e l' hl]
      simp [hl]

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
