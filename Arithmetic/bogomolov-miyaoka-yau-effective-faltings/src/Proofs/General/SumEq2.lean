import Proofs.Finset.FinsetOptionEq
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open scoped Classical

theorem sum_eq_lem_762 {α : Type} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) (f : α → ℤ) :
    ∑ᶠ (x) (_ : P x), f x = ∑ᶠ (x) (_ : Q x), f x := by
  have : P = Q := funext fun x => propext (h x)
  rw [this]

theorem aux_lem_842 : auxDef_13319 := by
  intro G K hCS L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE h_step_5210 h_step_21720
  intro β' a e e' h1 h2
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [smul_zero, map_zero] at h1
    exact zero_ne_one h1
  have hg : ∀ i f, ∃ d, M.v i f = b.1 d := fun i => ((K.fld_2024 L Ω F t hB X b).2 S M.toAuxStruct285 hM.toAuxStruct159 i).2.1
  have sc : ∀ i, ∃ d : Ω, M.v i (d • a) = 1 := fun i => by
    obtain ⟨d, -, hd⟩ := hM.toAuxStruct159.aux_lem_4866 (hg i) ha0
    exact ⟨d, hd⟩
  have hsym : ∀ x (β'' : Σ i, aux_sym_9762 L (S.finsetDef_117 C i)),
      (M.aux_sym_374 I sp p).Over x β'' ↔ (M.aux_sym_374 I sp p).Over x (I.aux_sym_2786 β'') := by
    intro x β''
    constructor
    · rintro (h | h)
      · exact Or.inr (h.trans (I.aux_sym_5386 β'').symm)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (h.trans (I.aux_sym_5386 β''))
  have h_step_34996 : ∀ β : S.aux_sym_10325, S.aux_sym_2786 β ∈ S.aux_decl_114 → β ∈ S.aux_decl_114 := fun β hb =>
    (aux_iff_lem_1052 S β).2 (fun h3 => ((aux_iff_lem_1052 S _).1 hb) (by rw [S.aux_sym_5386, h3]))
  rcases h_step_21720.cases β' with ⟨β, rfl⟩ | ⟨e0, l, rfl⟩
  · by_cases h : β ∈ E
    ·
      let e0 : E := ⟨β, h⟩
      have hk : I.aux_sym_2786 (S.aux_sym_6542 C β) = S.aux_decl_74 C e0 none := I.head e0
      have hs : ∀ x, (M.aux_sym_374 I sp p).Over x (S.aux_sym_6542 C β) ↔ M.Over x β ∧ (C e0).τ x = none :=
        fun x => (hsym x _).trans (by rw [hk]; exact h_step_21720.cut e0 none x)
      have hm : (C e0).m (e' • a) = 1 := by
        have h3 : (M.aux_sym_374 I sp p).v (I.aux_sym_2786 (S.aux_sym_6542 C β)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.aux_sym_2786 β).1
      have := hCS L Ω F t hB X b S M hM β (hE β h).1 (c β) (C e0) (h_step_5210 e0) none a e' e d hm h1 hd
      have key : I.auxDef_223.aux_sym_2786 (S.aux_sym_6542 C β) = S.aux_decl_74 C e0 none := hk
      rw [key, sum_eq_lem_762 hs]
      split_ifs with hc
      swap
      · exact absurd ((h_step_21720.nodes.1 β).2 (hE β h).1) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero, add_comm]
      rfl
    · by_cases h' : S.aux_sym_2786 β ∈ E
      ·
        let e0 : E := ⟨S.aux_sym_2786 β, h'⟩
        have hk : I.aux_sym_2786 (S.aux_sym_6542 C β) = S.aux_decl_74 C e0 (some 0) := by
          have t := I.tail e0
          simp only [e0, S.aux_sym_5386] at t
          exact t
        have hs : ∀ x, (M.aux_sym_374 I sp p).Over x (S.aux_sym_6542 C β) ↔ M.Over x (S.aux_sym_2786 β) ∧ (C e0).τ x = some 0 :=
          fun x => (hsym x _).trans (by rw [hk]; exact h_step_21720.cut e0 (some 0) x)
        have hm : (C e0).m (e' • a) = 1 := by
          have h3 : (M.aux_sym_374 I sp p).v (I.aux_sym_2786 (S.aux_sym_6542 C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc (S.aux_sym_2786 β).1
        have h_step_48525 : M.v (S.aux_sym_2786 (S.aux_sym_2786 β)).1 (e • a) = 1 := by rw [S.aux_sym_5386]; exact h1
        have := hCS L Ω F t hB X b S M hM (S.aux_sym_2786 β) (hE _ h').1 (c (S.aux_sym_2786 β)) (C e0) (h_step_5210 e0) (some 0) a e' d e
          hm hd h_step_48525
        have key : I.auxDef_223.aux_sym_2786 (S.aux_sym_6542 C β) = S.aux_decl_74 C e0 (some 0) := hk
        rw [key, sum_eq_lem_762 hs]
        split_ifs with hc
        swap
        · exact absurd ((h_step_21720.nodes.1 β).2 (h_step_34996 β (hE _ h').1)) hc
        rw [this, if_neg (by simp), if_pos rfl, S.aux_sym_5386, add_zero, add_comm]
        rfl
      ·
        have hk := I.keep β h h'
        have h2' : M.v (S.aux_sym_2786 β).1 (e' • a) = 1 := by
          have h3 : (M.aux_sym_374 I sp p).v (I.aux_sym_2786 (S.aux_sym_6542 C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        have := hM.slope β a e e' h1 h2'
        have key : I.auxDef_223.aux_sym_2786 (S.aux_sym_6542 C β) = S.aux_sym_6542 C (S.aux_sym_2786 β) := hk
        rw [key, sum_eq_lem_762 (h_step_21720.keep β h h')]
        split_ifs with hc
        · rw [if_pos ((h_step_21720.nodes.1 β).1 hc)] at this
          exact this
        · rw [if_neg (fun h3 => hc ((h_step_21720.nodes.1 β).2 h3))] at this
          exact this
  ·
    rw [sum_eq_lem_762 (h_step_21720.cut e0 l)]
    rcases l with _ | l'
    · have hk : I.aux_sym_2786 (S.aux_decl_74 C e0 none) = S.aux_sym_6542 C e0.1 := by rw [← I.head e0, I.aux_sym_5386]
      have h2' : M.v e0.1.1 (e' • a) = 1 := by
        have h3 : (M.aux_sym_374 I sp p).v (I.aux_sym_2786 (S.aux_decl_74 C e0 none)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.aux_sym_2786 e0.1).1
      have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c             e0.1) (C e0) (h_step_5210 e0) none a e e' d h1 h2' hd
      have key : I.auxDef_223.aux_sym_2786 (S.aux_decl_74 C e0 none) = S.aux_sym_6542 C e0.1 := hk
      rw [key]
      split_ifs with hc
      swap
      · exact absurd ((h_step_21720.nodes.2 e0 none).2 (Or.inl rfl)) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero]
      rfl
    · by_cases hl : l' = 0
      · subst hl
        have hk : I.aux_sym_2786 (S.aux_decl_74 C e0 (some 0)) = S.aux_sym_6542 C (S.aux_sym_2786 e0.1) := by rw [← I.tail e0, I.aux_sym_5386]
        have h2' : M.v (S.aux_sym_2786 e0.1).1 (e' • a) = 1 := by
          have h3 : (M.aux_sym_374 I sp p).v (I.aux_sym_2786 (S.aux_decl_74 C e0 (some 0))).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc e0.1.1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (h_step_5210 e0) (some 0) a e d e' h1 hd h2'
        have key : I.auxDef_223.aux_sym_2786 (S.aux_decl_74 C e0 (some 0)) = S.aux_sym_6542 C (S.aux_sym_2786 e0.1) := hk
        rw [key]
        split_ifs with hc
        swap
        · exact absurd ((h_step_21720.nodes.2 e0 (some 0)).2 (Or.inr rfl)) hc
        rw [this, if_neg (by simp), if_pos rfl, add_zero]
        rfl
      · have hnn : S.aux_decl_74 C e0 (some l') ∉ I.auxDef_223.aux_decl_114 := fun hn => by
          rcases (h_step_21720.nodes.2 e0 (some l')).1 hn with h3 | h3 <;> simp_all
        obtain ⟨d, hd⟩ := sc e0.1.1
        obtain ⟨d', hd'⟩ := sc (S.aux_sym_2786 e0.1).1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (h_step_5210 e0) (some l') a e d d' h1 hd hd'
        split_ifs with hc
        · exact absurd hc hnn
        rw [this, if_neg (by simp), if_neg (by simpa using hl)]
        simp only [add_zero]
        rfl

end aux_sym_5167.AuxNs6291.AuxNs2339
