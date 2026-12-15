import Proofs.CoreArithmetic.CombinatoricsGraphNs342AbsAbs24
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open scoped Classical

theorem sum_eq_lem_2150 {α : Type} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) (f : α → ℤ) :
    ∑ᶠ (x) (_ : P x), f x = ∑ᶠ (x) (_ : Q x), f x := by
  have : P = Q := funext fun x => propext (h x)
  rw [this]

theorem core_arithmetic_ne_zero_lem_22 : IsArtinGaloisEqPred2114 := by
  intro G K hCS L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE h_step_hyp_5954 h_step_hyp_24530
  intro β' a e e' h1 h2
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [smul_zero, map_zero] at h1
    exact zero_ne_one h1
  have hg : ∀ i f, ∃ d, M.v i f = b.1 d := fun i => ((K.val_fld_4610 L Ω F t hB X b).2 S M.toCoreArithmeticNs3360 hM.toCoreArithmeticNs1792 i).2.1
  have sc : ∀ i, ∃ d : Ω, M.v i (d • a) = 1 := fun i => by
    obtain ⟨d, -, hd⟩ := hM.toCoreArithmeticNs1792.core_arithmetic_lt_of_matrix_lem (hg i) ha0
    exact ⟨d, hd⟩
  have hsym : ∀ x (β'' : Σ i, Place L (S.IsAbsPropPred22 C i)),
      (M.matrix_linear_eq_lem_220 I sp p).Over x β'' ↔ (M.matrix_linear_eq_lem_220 I sp p).Over x (I.matrix_linear_eq_lem_3368 β'') := by
    intro x β''
    constructor
    · rintro (h | h)
      · exact Or.inr (h.trans (I.prop_fld_1118 β'').symm)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (h.trans (I.prop_fld_1118 β''))
  have h_step_hyp_39636 : ∀ β : S.CoreArithmeticNs3758, S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 → β ∈ S.convexMeasureDef_14 := fun β hb =>
    (core_arithmetic_iff_lem_542 S β).2 (fun h3 => ((core_arithmetic_iff_lem_542 S _).1 hb) (by rw [S.prop_fld_1118, h3]))
  rcases h_step_hyp_24530.cases β' with ⟨β, rfl⟩ | ⟨e0, l, rfl⟩
  · by_cases h : β ∈ E
    ·
      let e0 : E := ⟨β, h⟩
      have hk : I.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β) = S.coreArithmeticDef_18 C e0 none := I.head e0
      have hs : ∀ x, (M.matrix_linear_eq_lem_220 I sp p).Over x (S.core_arithmetic_eq_lem_15082 C β) ↔ M.Over x β ∧ (C e0).τ x = none :=
        fun x => (hsym x _).trans (by rw [hk]; exact h_step_hyp_24530.cut e0 none x)
      have hm : (C e0).m (e' • a) = 1 := by
        have h3 : (M.matrix_linear_eq_lem_220 I sp p).v (I.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.matrix_linear_eq_lem_3368 β).1
      have := hCS L Ω F t hB X b S M hM β (hE β h).1 (c β) (C e0) (h_step_hyp_5954 e0) none a e' e d hm h1 hd
      have key : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β) = S.coreArithmeticDef_18 C e0 none := hk
      rw [key, sum_eq_lem_2150 hs]
      split_ifs with hc
      swap
      · exact absurd ((h_step_hyp_24530.nodes.1 β).2 (hE β h).1) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero, add_comm]
      rfl
    · by_cases h' : S.matrix_linear_eq_lem_3368 β ∈ E
      ·
        let e0 : E := ⟨S.matrix_linear_eq_lem_3368 β, h'⟩
        have hk : I.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β) = S.coreArithmeticDef_18 C e0 (some 0) := by
          have t := I.tail e0
          simp only [e0, S.prop_fld_1118] at t
          exact t
        have hs : ∀ x, (M.matrix_linear_eq_lem_220 I sp p).Over x (S.core_arithmetic_eq_lem_15082 C β) ↔ M.Over x (S.matrix_linear_eq_lem_3368 β) ∧ (C e0).τ x = some 0 :=
          fun x => (hsym x _).trans (by rw [hk]; exact h_step_hyp_24530.cut e0 (some 0) x)
        have hm : (C e0).m (e' • a) = 1 := by
          have h3 : (M.matrix_linear_eq_lem_220 I sp p).v (I.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc (S.matrix_linear_eq_lem_3368 β).1
        have h_eq_hyp_8490 : M.v (S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β)).1 (e • a) = 1 := by rw [S.prop_fld_1118]; exact h1
        have := hCS L Ω F t hB X b S M hM (S.matrix_linear_eq_lem_3368 β) (hE _ h').1 (c (S.matrix_linear_eq_lem_3368 β)) (C e0) (h_step_hyp_5954 e0) (some 0) a e' d e
          hm hd h_eq_hyp_8490
        have key : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β) = S.coreArithmeticDef_18 C e0 (some 0) := hk
        rw [key, sum_eq_lem_2150 hs]
        split_ifs with hc
        swap
        · exact absurd ((h_step_hyp_24530.nodes.1 β).2 (h_step_hyp_39636 β (hE _ h').1)) hc
        rw [this, if_neg (by simp), if_pos rfl, S.prop_fld_1118, add_zero, add_comm]
        rfl
      ·
        have hk := I.keep β h h'
        have h2' : M.v (S.matrix_linear_eq_lem_3368 β).1 (e' • a) = 1 := by
          have h3 : (M.matrix_linear_eq_lem_220 I sp p).v (I.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        have := hM.slope β a e e' h1 h2'
        have key : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β) = S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 β) := hk
        rw [key, sum_eq_lem_2150 (h_step_hyp_24530.keep β h h')]
        split_ifs with hc
        · rw [if_pos ((h_step_hyp_24530.nodes.1 β).1 hc)] at this
          exact this
        · rw [if_neg (fun h3 => hc ((h_step_hyp_24530.nodes.1 β).2 h3))] at this
          exact this
  ·
    rw [sum_eq_lem_2150 (h_step_hyp_24530.cut e0 l)]
    rcases l with _ | l'
    · have hk : I.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e0 none) = S.core_arithmetic_eq_lem_15082 C e0.1 := by rw [← I.head e0, I.prop_fld_1118]
      have h2' : M.v e0.1.1 (e' • a) = 1 := by
        have h3 : (M.matrix_linear_eq_lem_220 I sp p).v (I.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e0 none)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.matrix_linear_eq_lem_3368 e0.1).1
      have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c             e0.1) (C e0) (h_step_hyp_5954 e0) none a e e' d h1 h2' hd
      have key : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e0 none) = S.core_arithmetic_eq_lem_15082 C e0.1 := hk
      rw [key]
      split_ifs with hc
      swap
      · exact absurd ((h_step_hyp_24530.nodes.2 e0 none).2 (Or.inl rfl)) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero]
      rfl
    · by_cases hl : l' = 0
      · subst hl
        have hk : I.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e0 (some 0)) = S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 e0.1) := by rw [← I.tail e0, I.prop_fld_1118]
        have h2' : M.v (S.matrix_linear_eq_lem_3368 e0.1).1 (e' • a) = 1 := by
          have h3 : (M.matrix_linear_eq_lem_220 I sp p).v (I.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e0 (some 0))).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc e0.1.1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (h_step_hyp_5954 e0) (some 0) a e d e' h1 hd h2'
        have key : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e0 (some 0)) = S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 e0.1) := hk
        rw [key]
        split_ifs with hc
        swap
        · exact absurd ((h_step_hyp_24530.nodes.2 e0 (some 0)).2 (Or.inr rfl)) hc
        rw [this, if_neg (by simp), if_pos rfl, add_zero]
        rfl
      · have hnn : S.coreArithmeticDef_18 C e0 (some l') ∉ I.coreArithmeticDef_86.convexMeasureDef_14 := fun hn => by
          rcases (h_step_hyp_24530.nodes.2 e0 (some l')).1 hn with h3 | h3 <;> simp_all
        obtain ⟨d, hd⟩ := sc e0.1.1
        obtain ⟨d', hd'⟩ := sc (S.matrix_linear_eq_lem_3368 e0.1).1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (h_step_hyp_5954 e0) (some l') a e d d' h1 hd hd'
        split_ifs with hc
        · exact absurd hc hnn
        rw [this, if_neg (by simp), if_neg (by simpa using hl)]
        simp only [add_zero]
        rfl

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
