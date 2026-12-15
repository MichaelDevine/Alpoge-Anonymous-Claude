import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : MatrixLinearNs2202 L} {V : CoreArithmeticNs3360 F S} {β : S.CoreArithmeticNs3758}

theorem artin_galois_eq_lem_1008 (hV : CoreArithmeticNs1792 b V) {a : F} (h : V.v β.1 a < 1) : V.PolynomialRingsNs2168 β a :=
  ⟨h.le, Or.inl ((hV.core_arithmetic_eq_zero_lem_196 _ _ h.le).2 h)⟩

theorem artin_galois_iff_lem_214 {a : F} (h : V.PolynomialRingsNs2168 β a) : V.MatrixLinearNs2330 a β := β.2.sum_mem_lem_1812 (by norm_num) h.2

theorem polynomial_rings_iff_lem_258 (hC : LinearRecurrenceNs64) {a : F} : V.PolynomialRingsNs2168 β a ↔ V.v β.1 a ≤ 1 ∧ V.MatrixLinearNs2330 a β ∧ V.ev β a = 0 :=
  ⟨fun h => ⟨h.1, artin_galois_iff_lem_214 h, (β.2.matrix_linear_iff_lem_4 hC (artin_galois_iff_lem_214 h)).2 h.2⟩,
    fun h => ⟨h.1, (β.2.matrix_linear_iff_lem_4 hC h.2.1).1 h.2.2⟩⟩

theorem artin_galois_prop_lem_2024 (hC : LinearRecurrenceNs64) (hV : CoreArithmeticNs1792 b V) {a a' : F} (h : V.PolynomialRingsNs2168 β a) (h' : V.PolynomialRingsNs2168 β a') :
    V.PolynomialRingsNs2168 β (a + a') :=
  ⟨hV.core_arithmetic_le_lem_6336 h.1 h'.1, by rw [hV.zmod_le_lem_42 _ _ _ h.1 h'.1]; exact hC.artinGaloisDef_482 _ _ _ _ _ _ h.2 h'.2⟩

theorem artin_galois_prop_lem_588 (hC : LinearRecurrenceNs64) (hV : CoreArithmeticNs1792 b V) {a a' : F} (h : V.PolynomialRingsNs2168 β a) (h' : V.PolynomialRingsNs2168 β a') :
    V.PolynomialRingsNs2168 β (a - a') :=
  ⟨hV.core_arithmetic_le_lem_5036 h.1 h'.1, by rw [hV.core_arithmetic_eq_lem_7778 h.1 h'.1]; exact β.2.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 h.2 h'.2⟩

theorem artin_galois_prop_lem_1614 (hC : LinearRecurrenceNs64) (hV : CoreArithmeticNs1792 b V) {a a' : F} (h : V.PolynomialRingsNs2168 β a) (h1 : V.v β.1 a' ≤ 1)
    (h2 : V.MatrixLinearNs2330 a' β) : V.PolynomialRingsNs2168 β (a * a') :=
  ⟨hV.core_arithmetic_le_lem_4136 h.1 h1, by rw [hV.zmod_le_lem_74 _ _ _ h.1 h1]; simpa using β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 h.2 h2⟩

theorem artin_galois_le_lem_2196 (hC : LinearRecurrenceNs64) (hb : CoreArithmeticCountNs L b) (hV : CoreArithmeticNs1792 b V) {c : Ω} (hc : b c ≤ 1) :
    V.v β.1 (algebraMap Ω F c) ≤ 1 ∧ V.MatrixLinearNs2330 (algebraMap Ω F c) β := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  refine ⟨by rwa [hV.ext], ?_⟩
  unfold CoreArithmeticNs3360.MatrixLinearNs2330
  rw [hV.core_arithmetic_eq_lem_18132 (hb.abelian_heights_le_lem_6 l) hl]
  exact β.2.artin_galois_eq_lem_1500 hC.val_fld_270 l

theorem matrix_linear_prop_lem_726 (hC : LinearRecurrenceNs64) (hV : CoreArithmeticNs1792 b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.MatrixLinearNs2330 a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.MatrixLinearNs2330 a' β) : V.v β.1 (a + a') ≤ 1 ∧ V.MatrixLinearNs2330 (a + a') β :=
  ⟨hV.core_arithmetic_le_lem_6336 h.1 h'.1, by
    unfold CoreArithmeticNs3360.MatrixLinearNs2330; rw [hV.zmod_le_lem_42 _ _ _ h.1 h'.1]; exact hC.artinGaloisDef_482 _ _ _ _ _ _ h.2 h'.2⟩

theorem matrix_linear_prop_lem_2382 (hC : LinearRecurrenceNs64) (hV : CoreArithmeticNs1792 b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.MatrixLinearNs2330 a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.MatrixLinearNs2330 a' β) : V.v β.1 (a * a') ≤ 1 ∧ V.MatrixLinearNs2330 (a * a') β :=
  ⟨hV.core_arithmetic_le_lem_4136 h.1 h'.1, by
    unfold CoreArithmeticNs3360.MatrixLinearNs2330; rw [hV.zmod_le_lem_74 _ _ _ h.1 h'.1]; simpa using β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 h.2 h'.2⟩

theorem artin_galois_iff_lem_546 (hC : LinearRecurrenceNs64) (hb : CoreArithmeticCountNs L b) (hV : CoreArithmeticNs1792 b V) {c : Ω} :
    V.PolynomialRingsNs2168 β (algebraMap Ω F c) ↔ b c < 1 := by
  refine ⟨fun h => ?_, fun h => artin_galois_eq_lem_1008 hV (by rwa [hV.ext])⟩
  obtain ⟨l, hl⟩ := hb.residue c (by simpa [hV.ext] using h.1)
  have h2 := h.2
  rw [hV.core_arithmetic_eq_lem_18132 (hb.abelian_heights_le_lem_6 l) hl] at h2
  simpa [β.2.abs_eq_zero_lem_240 hC.val_fld_270 h2] using hl

theorem artin_galois_eq_lem_3334 (hC : LinearRecurrenceNs64) (hb : CoreArithmeticCountNs L b) (hV : CoreArithmeticNs1792 b V) : ¬V.PolynomialRingsNs2168 β 1 := by
  simpa using (artin_galois_iff_lem_546 (β := β) (c := 1) hC hb hV).not

theorem matrix_linear_ne_zero_lem_680 (hC : LinearRecurrenceNs64) (hV : CoreArithmeticNs1792 b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.MatrixLinearNs2330 a β) (h' : ¬V.PolynomialRingsNs2168 β a) :
    a ≠ 0 ∧ V.v β.1 a = 1 ∧ V.v β.1 a⁻¹ ≤ 1 ∧ V.MatrixLinearNs2330 a⁻¹ β := by
  have h1 : V.v β.1 a = 1 := le_antisymm h.1 (not_lt.1 fun hh => h' (artin_galois_eq_lem_1008 hV hh))
  have h0 : V.red β.1 a ≠ 0 := (hV.core_arithmetic_iff_lem_1046 h.1).1 h1
  refine ⟨by rintro rfl; simp at h1, h1, by simp [h1], ?_⟩
  unfold CoreArithmeticNs3360.MatrixLinearNs2330
  rw [hV.core_arithmetic_ne_zero_lem_542 h1]
  refine β.2.core_arithmetic_ne_zero_lem_790 hC h0 ?_
  have h2 := (β.2.matrix_linear_iff_lem_570 h0).1 h.2
  have h3 : ¬(1 ≤ β.2.nat_deg_exists_lem (V.red β.1 a)) := fun hh => h' ⟨h.1, Or.inr hh⟩
  omega

theorem artin_galois_ne_zero_lem_738 (hC : LinearRecurrenceNs64) (hV : CoreArithmeticNs1792 b V) {a : F} (h : V.v β.1 a = 1) (h' : ¬V.MatrixLinearNs2330 a β) : V.PolynomialRingsNs2168 β a⁻¹ := by
  have h0 : V.red β.1 a ≠ 0 := (hV.core_arithmetic_iff_lem_1046 h.le).1 h
  refine ⟨by simp [h], Or.inr ?_⟩
  rw [hV.core_arithmetic_ne_zero_lem_542 h, β.2.artin_galois_eq_lem_9850 hC.val_eq_lem_308 h0]
  have : ¬(0 ≤ β.2.nat_deg_exists_lem (V.red β.1 a)) := fun hh => h' (Or.inr hh)
  omega

theorem artin_galois_prop_lem_2846 (hC : LinearRecurrenceNs64) (hb : CoreArithmeticCountNs L b) (hV : CoreArithmeticNs1792 b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.MatrixLinearNs2330 a β) :
    V.PolynomialRingsNs2168 β (a - IsAbelianHeightsLePred24 Ω (V.ev β a)) := by
  have h1 : V.v β.1 (IsAbelianHeightsLePred24 Ω (V.ev β a) : F) ≤ 1 := by rw [hV.ext]; exact hb.abelian_heights_le_lem_6 _
  refine ⟨hV.core_arithmetic_le_lem_5036 h.1 h1, ?_⟩
  rw [hV.core_arithmetic_eq_lem_7778 h.1 h1, hV.val_iff_lem_208]
  exact β.2.core_arithmetic_eq_lem_11278 hC h.2

theorem artin_galois_iff_lem_786 (hC : LinearRecurrenceNs64) (hb : CoreArithmeticCountNs L b) (hV : CoreArithmeticNs1792 b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.MatrixLinearNs2330 a β)
    (c : Ω) : V.PolynomialRingsNs2168 β (a - algebraMap Ω F c) ↔ b (c - algebraMap L Ω (V.ev β a)) < 1 := by
  rw [← artin_galois_iff_lem_546 (β := β) hC hb hV, map_sub]
  have h1 := artin_galois_prop_lem_2846 hC hb hV h
  exact ⟨fun h2 => by simpa using artin_galois_prop_lem_588 hC hV h1 h2, fun h2 => by simpa using artin_galois_prop_lem_588 hC hV h1 h2⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
