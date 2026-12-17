import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_474

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def aux_decl_291 (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (hV : AuxNs1608 b V) :
    ValuationSubring F where
  carrier := {f | ∃ c : Ω, c ≠ 0 ∧ algebraMap Ω F c * f ∈ V}
  mul_mem' := by
    rintro f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    have e : algebraMap Ω F (c * c') * (f * g) =
        (algebraMap Ω F c * f) * (algebraMap Ω F c' * g) := by
      rw [map_mul]; ring
    rw [e]
    exact mul_mem hf hg
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    have key : ∀ (f g : F) (c c' : Ω), c ≠ 0 → c' ≠ 0 → b c ≤ b c' →
        algebraMap Ω F c * f ∈ V → algebraMap Ω F c' * g ∈ V →
          algebraMap Ω F c * (f + g) ∈ V := by
      intro f g c c' hc hc' hle hf hg
      have hq : algebraMap Ω F (c / c') ∈ V := hV _ (by
        rw [map_div₀]
        exact div_le_one_of_le₀ hle (by positivity))
      have e : algebraMap Ω F (c / c') * algebraMap Ω F c' = algebraMap Ω F c := by
        rw [← map_mul, div_mul_cancel₀ c hc']
      have hg' : algebraMap Ω F c * g ∈ V := by
        rw [← e, mul_assoc]
        exact mul_mem hq hg
      rw [mul_add]
      exact add_mem hf hg'
    rintro f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    rcases le_total (b c) (b c') with hle | hle
    · exact ⟨c, hc, key f g c c' hc hc' hle hf hg⟩
    · refine ⟨c', hc', ?_⟩
      rw [add_comm]
      exact key g f c' c hc' hc hle hg hf
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro f ⟨c, hc, hf⟩
    exact ⟨c, hc, by rw [mul_neg]; exact neg_mem hf⟩
  mem_or_inv_mem' := by
    intro f
    rcases V.mem_or_inv_mem f with h | h
    · exact Or.inl ⟨1, one_ne_zero, by simpa using h⟩
    · exact Or.inr ⟨1, one_ne_zero, by simpa using h⟩

def aux_sym_4418 {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (i : S.ι) (b : Valuation Ω ℝ≥0)
    (hM : AuxStruct159 b M.toAuxStruct285) (V : ValuationSubring F) (hle : ∀ f ∈ V, M.v i f ≤ 1) :
    ValuationSubring (S.K i) where
  carrier := M.red i '' (V : Set F)
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, mul_mem hf hg, hM.aux_sym_6601 i f g (hle f hf) (hle g hg)⟩
  one_mem' := ⟨1, V.one_mem, hM.aux_lem_22769 i⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, add_mem hf hg, hM.aux_sym_3771 i f g (hle f hf) (hle g hg)⟩
  zero_mem' := ⟨0, V.zero_mem, hM.aux_eq_zero_lem_566 i⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, neg_mem hf, hM.aux_eq_lem_4339 (hle f hf)⟩
  mem_or_inv_mem' := by
    intro y
    obtain ⟨f, hf1, rfl⟩ := hM.fld_1338 i y
    by_cases h0 : M.red i f = 0
    · exact Or.inl ⟨0, V.zero_mem, by rw [hM.aux_eq_zero_lem_566 i, h0]⟩
    have aux_sym_6589 : M.v i f = 1 := (hM.aux_iff_lem_2068 hf1).2 h0
    rcases V.mem_or_inv_mem f with h | h
    · exact Or.inl ⟨f, h, rfl⟩
    · exact Or.inr ⟨f⁻¹, h, hM.aux_eq_lem_11444 aux_sym_6589⟩

variable [AuxNs699 Ω F] {t : Ω}

theorem aux_mem_lem_1756 (k : AuxStruct41) (h : AuxNs311 L t) (X : Frame Ω F) {b : aux_sym_3292 L t} {S : AuxNs5357 L}
    {M : AuxStruct121 Ω F S} (hM : AuxNs4937 b.1 M) {V : ValuationSubring F} (hV : AuxNs1608 b.1 V)
    (x : aux_sym_9762 Ω F) (hx : ∀ g, x.aux_decl_218 1 g → g ∈ V) : ∀ a ∈ M.AuxStruct4 (M.sp x), a ∈ V := by
  intro a ha
  have hx0 : x.aux_decl_218 0 a := ha.1 x (M.aux_sym_9276 x)
  have h1 := x.alg_hom_lem_99 k.aux_sym_5632 hx0
  have aux_sym_6589 := ((k.aux_sym_21 h X hM).value (M.sp x) a ha).2 x (M.aux_sym_9276 x)
  have hb : b.1 (x.val a) ≤ 1 := (k.aux_lem_516 h b).aux_le_lem_1249 aux_sym_6589
  have e : a = (a - algebraMap Ω F (x.val a)) + algebraMap Ω F (x.val a) := by ring
  rw [e]
  exact add_mem (hx _ h1) (hV _ hb)

theorem aux_mem_lem_124 (k : AuxStruct41) (h : AuxNs311 L t) (X : Frame Ω F) {b : aux_sym_3292 L t} {S : AuxNs5357 L}
    {M : AuxStruct121 Ω F S} (hM : AuxNs4937 b.1 M) {V : ValuationSubring F} (hV : AuxNs1608 b.1 V) (i : S.ι)
    (hle : ∀ f ∈ V, M.v i f ≤ 1) (hlt : ∀ f, M.v i f < 1 → f ∈ V) :
    ∃ β, ∀ a ∈ M.AuxStruct4 β, a ∈ V := by
  have h_step_28709 := hM.toAuxStruct159
  have key : ∀ a, M.v i a ≤ 1 → M.red i a ∈ aux_sym_4418 M i b.1 h_step_28709 V hle → a ∈ V := by
    rintro a ha ⟨f, hf, aux_sym_8343⟩
    have hlt' : M.v i (a - f) < 1 := (h_step_28709.aux_iff_lem_1135 ha (hle f hf)).1 aux_sym_8343.symm
    have := add_mem (hlt _ hlt') hf
    simpa using this
  by_cases hT : aux_sym_4418 M i b.1 h_step_28709 V hle = ⊤
  · obtain ⟨P⟩ : Nonempty (aux_sym_9762 L (S.K i)) := by
      have := k.aux_sym_5632.fld_2430 L (S.K i)
      exact inferInstance
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    rw [hT]
    exact ValuationSubring.mem_top _
  · let P : aux_sym_9762 L (S.K i) := ⟨aux_sym_4418 M i b.1 h_step_28709 V hle,
      fun c => ⟨_, hV _ ((k.aux_lem_516 h b).aux_le_lem_15 c), h_step_28709.aux_sym_4371 i c⟩, hT⟩
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    have h0 := ((k.aux_sym_21 h X hM).value ⟨i, P⟩ a ha).1
    exact (k.aux_sym_5632.aux_sym_1768 L (S.K i) P _).2 h0

end aux_sym_474

theorem aux_sym_474 : auxDef_13202 := by
  intro k hU hR _ L Ω F _ _ _ _ _ _ t h X b S M hM V hV
  by_cases h_step_54887 : ∀ a : Ω, algebraMap Ω F a ∈ V
  · by_cases hT : V = ⊤
    · obtain ⟨i⟩ := S.pos
      obtain ⟨P⟩ : Nonempty (aux_sym_9762 L (S.K i)) := by
        have := k.aux_sym_5632.fld_2430 L (S.K i)
        exact inferInstance
      exact ⟨⟨i, P⟩, fun a _ => hT ▸ ValuationSubring.mem_top a⟩
    · let x : aux_sym_9762 Ω F := ⟨V, h_step_54887, hT⟩
      refine ⟨M.sp x, aux_sym_474.aux_mem_lem_1756 k h X hM hV x fun g hg => ?_⟩
      exact (k.aux_sym_5632.aux_sym_1768 Ω F x g).2 (x.aux_lem_27824 (by norm_num) hg)
  have hiff : ∀ a, algebraMap Ω F a ∈ V ↔ b.1 a ≤ 1 :=
    ((hU L Ω t h F V).2 b hV).resolve_left h_step_54887
  by_cases hW : aux_sym_474.aux_decl_291 b.1 V hV = ⊤
  · have aux_sym_9897 : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V := fun f => by
      have hf : f ∈ aux_sym_474.aux_decl_291 b.1 V hV := hW ▸ ValuationSubring.mem_top f
      obtain ⟨c, hc, hcf⟩ := hf
      exact ⟨c, hc, by rwa [Algebra.smul_def]⟩
    obtain ⟨w, hw1, hw⟩ := hR L Ω F b.1 (k.aux_lem_516 h b) V hiff aux_sym_9897
    obtain ⟨β, hβ⟩ := hM.centre w hw1
    rcases k.loc.inside L Ω F t h X b S M hM β w hw1 hβ with hw' | hw' | ⟨h1, h2⟩
    · rw [hw'] at hw
      exact aux_sym_474.aux_mem_lem_124 k h X hM hV β.1 (fun f hf => (hw f).2 hf) (fun f hf => (hw f).1 hf)
    · rw [hw'] at hw
      exact aux_sym_474.aux_mem_lem_124 k h X hM hV (S.aux_sym_2786 β).1 (fun f hf => (hw f).2 hf)
        (fun f hf => (hw f).1 hf)
    · refine ⟨β, fun a ha => ?_⟩
      obtain ⟨e, he, a', ha', a'', ha'', rfl⟩ := (k.loc.split L Ω F t h X b S M hM β).2 a ha
      refine add_mem (add_mem (hV e he) ?_) ?_
      · apply (hw _).1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hβ a' ha')) h1
      · apply (hw _).1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hβ a'' ha'')) h2
  · have h_step_24889 : ∀ c : Ω, algebraMap Ω F c ∈ aux_sym_474.aux_decl_291 b.1 V hV := by
      intro c
      by_cases hc : c = 0
      · rw [hc, map_zero]
        exact (aux_sym_474.aux_decl_291 b.1 V hV).zero_mem
      · refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        exact V.one_mem
    let x : aux_sym_9762 Ω F := ⟨aux_sym_474.aux_decl_291 b.1 V hV, h_step_24889, hW⟩
    refine ⟨M.sp x, aux_sym_474.aux_mem_lem_1756 k h X hM hV x fun g hg => ?_⟩
    by_contra hg'
    have hg0 : g ≠ 0 := fun e => hg' (e ▸ V.zero_mem)
    have hinv : g⁻¹ ∈ V := (V.mem_or_inv_mem g).resolve_left hg'
    have hx : x.aux_decl_218 0 g⁻¹ := (k.aux_sym_5632.aux_sym_1768 Ω F x _).1 ⟨1, one_ne_zero, by simpa using hinv⟩
    rw [x.aux_iff_lem_967 (inv_ne_zero hg0), x.aux_eq_lem_15486 k.aux_sym_5632.aux_sym_7194 hg0] at hx
    rw [x.aux_iff_lem_967 hg0] at hg
    omega

end aux_sym_5167.AuxNs6225.AuxNs36
