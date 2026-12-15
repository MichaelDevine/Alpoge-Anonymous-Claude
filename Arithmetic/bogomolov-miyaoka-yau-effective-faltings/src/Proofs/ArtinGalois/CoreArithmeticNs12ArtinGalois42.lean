import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs112

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def artinGaloisDef_42 (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (hV : MatrixLinearNs622 b V) :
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

def IsAbsExistsPred156 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (i : S.ι) (b : Valuation Ω ℝ≥0)
    (hM : CoreArithmeticNs1792 b M.toCoreArithmeticNs3360) (V : ValuationSubring F) (hle : ∀ f ∈ V, M.v i f ≤ 1) :
    ValuationSubring (S.K i) where
  carrier := M.red i '' (V : Set F)
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, mul_mem hf hg, hM.zmod_le_lem_74 i f g (hle f hf) (hle g hg)⟩
  one_mem' := ⟨1, V.one_mem, hM.ideal_iff_lem_106 i⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, add_mem hf hg, hM.zmod_le_lem_42 i f g (hle f hf) (hle g hg)⟩
  zero_mem' := ⟨0, V.zero_mem, hM.core_arithmetic_eq_zero_lem_278 i⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, neg_mem hf, hM.core_arithmetic_eq_lem_6620 (hle f hf)⟩
  mem_or_inv_mem' := by
    intro y
    obtain ⟨f, hf1, rfl⟩ := hM.prop_fld_1048 i y
    by_cases h0 : M.red i f = 0
    · exact Or.inl ⟨0, V.zero_mem, by rw [hM.core_arithmetic_eq_zero_lem_278 i, h0]⟩
    have core_arithmetic_eq_lem_15176 : M.v i f = 1 := (hM.core_arithmetic_iff_lem_1046 hf1).2 h0
    rcases V.mem_or_inv_mem f with h | h
    · exact Or.inl ⟨f, h, rfl⟩
    · exact Or.inr ⟨f⁻¹, h, hM.core_arithmetic_ne_zero_lem_542 core_arithmetic_eq_lem_15176⟩

variable [MatrixLinearNs232 Ω F] {t : Ω}

theorem artin_galois_mem_lem_876 (k : ArtinGaloisNs206) (h : CoreArithmeticValuesNs L t) (X : Frame Ω F) {b : ArtinGaloisDefsNs6 L t} {S : MatrixLinearNs2202 L}
    {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b.1 M) {V : ValuationSubring F} (hV : MatrixLinearNs622 b.1 V)
    (x : Place Ω F) (hx : ∀ g, x.suppSumProdDef 1 g → g ∈ V) : ∀ a ∈ M.CoreArithmeticNs16 (M.sp x), a ∈ V := by
  intro a ha
  have hx0 : x.suppSumProdDef 0 a := ha.1 x (M.core_arithmetic_iff_lem_880 x)
  have h1 := x.core_arithmetic_eq_lem_11278 k.polynomial_rings_mem_of_has_deriv_deriv_lem hx0
  have core_arithmetic_eq_lem_15176 := ((k.coreArithmeticDef_8 h X hM).value (M.sp x) a ha).2 x (M.core_arithmetic_iff_lem_880 x)
  have hb : b.1 (x.val a) ≤ 1 := (k.artin_galois_eq_lem_106 h b).core_arithmetic_le_lem_884 core_arithmetic_eq_lem_15176
  have e : a = (a - algebraMap Ω F (x.val a)) + algebraMap Ω F (x.val a) := by ring
  rw [e]
  exact add_mem (hx _ h1) (hV _ hb)

theorem artin_galois_exists_lem_48 (k : ArtinGaloisNs206) (h : CoreArithmeticValuesNs L t) (X : Frame Ω F) {b : ArtinGaloisDefsNs6 L t} {S : MatrixLinearNs2202 L}
    {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b.1 M) {V : ValuationSubring F} (hV : MatrixLinearNs622 b.1 V) (i : S.ι)
    (hle : ∀ f ∈ V, M.v i f ≤ 1) (hlt : ∀ f, M.v i f < 1 → f ∈ V) :
    ∃ β, ∀ a ∈ M.CoreArithmeticNs16 β, a ∈ V := by
  have h_ne_hyp_236 := hM.toCoreArithmeticNs1792
  have key : ∀ a, M.v i a ≤ 1 → M.red i a ∈ IsAbsExistsPred156 M i b.1 h_ne_hyp_236 V hle → a ∈ V := by
    rintro a ha ⟨f, hf, matrix_eq_lem_2288⟩
    have hlt' : M.v i (a - f) < 1 := (h_ne_hyp_236.zmod_iff_lem_40 ha (hle f hf)).1 matrix_eq_lem_2288.symm
    have := add_mem (hlt _ hlt') hf
    simpa using this
  by_cases hT : IsAbsExistsPred156 M i b.1 h_ne_hyp_236 V hle = ⊤
  · obtain ⟨P⟩ : Nonempty (Place L (S.K i)) := by
      have := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5518 L (S.K i)
      exact inferInstance
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    rw [hT]
    exact ValuationSubring.mem_top _
  · let P : Place L (S.K i) := ⟨IsAbsExistsPred156 M i b.1 h_ne_hyp_236 V hle,
      fun c => ⟨_, hV _ ((k.artin_galois_eq_lem_106 h b).abelian_heights_le_lem_6 c), h_ne_hyp_236.val_iff_lem_208 i c⟩, hT⟩
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    have h0 := ((k.coreArithmeticDef_8 h X hM).value ⟨i, P⟩ a ha).1
    exact (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_892 L (S.K i) P _).2 h0

end ArtinGaloisNs112

theorem ArtinGaloisNs112 : IsArtinGaloisEqPred2088 := by
  intro k hU hR _ L Ω F _ _ _ _ _ _ t h X b S M hM V hV
  by_cases h_step_hyp_61992 : ∀ a : Ω, algebraMap Ω F a ∈ V
  · by_cases hT : V = ⊤
    · obtain ⟨i⟩ := S.pos
      obtain ⟨P⟩ : Nonempty (Place L (S.K i)) := by
        have := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5518 L (S.K i)
        exact inferInstance
      exact ⟨⟨i, P⟩, fun a _ => hT ▸ ValuationSubring.mem_top a⟩
    · let x : Place Ω F := ⟨V, h_step_hyp_61992, hT⟩
      refine ⟨M.sp x, ArtinGaloisNs112.artin_galois_mem_lem_876 k h X hM hV x fun g hg => ?_⟩
      exact (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_892 Ω F x g).2 (x.sum_mem_lem_1812 (by norm_num) hg)
  have hiff : ∀ a, algebraMap Ω F a ∈ V ↔ b.1 a ≤ 1 :=
    ((hU L Ω t h F V).2 b hV).resolve_left h_step_hyp_61992
  by_cases hW : ArtinGaloisNs112.artinGaloisDef_42 b.1 V hV = ⊤
  · have mvpoly_poly_supp_mem_lem_114 : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V := fun f => by
      have hf : f ∈ ArtinGaloisNs112.artinGaloisDef_42 b.1 V hV := hW ▸ ValuationSubring.mem_top f
      obtain ⟨c, hc, hcf⟩ := hf
      exact ⟨c, hc, by rwa [Algebra.smul_def]⟩
    obtain ⟨w, hw1, hw⟩ := hR L Ω F b.1 (k.artin_galois_eq_lem_106 h b) V hiff mvpoly_poly_supp_mem_lem_114
    obtain ⟨β, hβ⟩ := hM.centre w hw1
    rcases k.loc.inside L Ω F t h X b S M hM β w hw1 hβ with hw' | hw' | ⟨h1, h2⟩
    · rw [hw'] at hw
      exact ArtinGaloisNs112.artin_galois_exists_lem_48 k h X hM hV β.1 (fun f hf => (hw f).2 hf) (fun f hf => (hw f).1 hf)
    · rw [hw'] at hw
      exact ArtinGaloisNs112.artin_galois_exists_lem_48 k h X hM hV (S.matrix_linear_eq_lem_3368 β).1 (fun f hf => (hw f).2 hf)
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
  · have h_step_hyp_28150 : ∀ c : Ω, algebraMap Ω F c ∈ ArtinGaloisNs112.artinGaloisDef_42 b.1 V hV := by
      intro c
      by_cases hc : c = 0
      · rw [hc, map_zero]
        exact (ArtinGaloisNs112.artinGaloisDef_42 b.1 V hV).zero_mem
      · refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        exact V.one_mem
    let x : Place Ω F := ⟨ArtinGaloisNs112.artinGaloisDef_42 b.1 V hV, h_step_hyp_28150, hW⟩
    refine ⟨M.sp x, ArtinGaloisNs112.artin_galois_mem_lem_876 k h X hM hV x fun g hg => ?_⟩
    by_contra hg'
    have hg0 : g ≠ 0 := fun e => hg' (e ▸ V.zero_mem)
    have hinv : g⁻¹ ∈ V := (V.mem_or_inv_mem g).resolve_left hg'
    have hx : x.suppSumProdDef 0 g⁻¹ := (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_892 Ω F x _).1 ⟨1, one_ne_zero, by simpa using hinv⟩
    rw [x.matrix_linear_iff_lem_570 (inv_ne_zero hg0), x.artin_galois_eq_lem_9850 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 hg0] at hx
    rw [x.matrix_linear_iff_lem_570 hg0] at hg
    omega

end Arithmetic2.Parshin.CoreArithmeticNs12
