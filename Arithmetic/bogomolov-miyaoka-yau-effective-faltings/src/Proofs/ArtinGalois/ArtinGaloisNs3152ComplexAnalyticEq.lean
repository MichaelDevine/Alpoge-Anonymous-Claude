import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : MatrixLinearNs2202 L} {V : CoreArithmeticNs3360 F S} {β : S.CoreArithmeticNs3758} {x : F}

private def co (x : F) (e c : Ω) : F := (x - algebraMap Ω F e) / algebraMap Ω F c

private theorem complex_analytic_eq_lem_226 (e a a' : Ω) : matrix_linear_eq_lem_10600 x e (e + a' - a) = co x e (a' - a) := by
  have : e + a' - a - e = a' - a := by ring
  rw [matrix_linear_eq_lem_10600, this, co]

private theorem matrix_linear_eq_lem_14124 (e e' c : Ω) : co x e c - algebraMap Ω F ((e' - e) / c) = co x e' c := by
  simp only [co, map_div₀, map_sub]
  ring

private theorem core_arithmetic_eq_lem_21162 (e c : Ω) : co x e c = c⁻¹ • (x - algebraMap Ω F e) := by
  rw [co, Algebra.smul_def, map_inv₀, div_eq_inv_mul]

private theorem artin_galois_eq_lem_4510 (hV : CoreArithmeticNs1792 b V) (i : S.ι) (e c : Ω) :
    V.v i (co x e c) = V.v i (x - algebraMap Ω F e) / b c := by rw [co, map_div₀, hV.ext]

private theorem size {w : Valuation F ℝ≥0} {a c : Ω} (hc : 0 < b c) (h : ArtinGaloisNs1820 b w (co x a c)) (e : Ω) :
    w (x - algebraMap Ω F e) = max (b c) (b (e - a)) := by
  have h1 := (h ((e - a) / c)).2
  rw [matrix_linear_eq_lem_14124, co, map_div₀, (h c).1, div_eq_iff hc.ne', max_mul, one_mul, map_div₀, div_mul_cancel₀ _ hc.ne'] at h1
  exact h1

private theorem core_arithmetic_eq_zero_lem_372 (hC : LinearRecurrenceNs64) (hb : CoreArithmeticCountNs L b) (hV : CoreArithmeticNs1792 b V) {e c : Ω} (hc : 0 < b c)
    (h : V.PolynomialRingsNs2168 β (co x e c)) (e' : Ω) : V.PolynomialRingsNs2168 β (co x e' c) ↔ b (e' - e) < b c := by
  rw [← div_lt_one₀ hc, ← map_div₀, ← artin_galois_iff_lem_546 (β := β) hC hb hV, ← matrix_linear_eq_lem_14124 e e']
  exact ⟨fun h2 => by simpa using artin_galois_prop_lem_588 hC hV h h2, fun h2 => artin_galois_prop_lem_588 hC hV h h2⟩

private theorem artin_galois_prop_lem_1578 (hV : CoreArithmeticNs1792 b V) {e c : Ω} (h : V.v β.1 (x - algebraMap Ω F e) < b c) :
    V.PolynomialRingsNs2168 β (co x e c) :=
  artin_galois_eq_lem_1008 hV (by rw [artin_galois_eq_lem_4510 hV]; exact (div_lt_one₀ (zero_le.trans_lt h)).2 h)

private theorem artin_galois_ne_zero_lem_356 (hV : CoreArithmeticNs1792 b V) (k : V.ArtinGaloisNs206 b) {e c : Ω} (hc : 0 < b c) (h : V.PolynomialRingsNs2168 β (co x e c))
    (h1 : V.v β.1 (x - algebraMap Ω F e) = b c) : V.idealIdealDef Ω β (x - algebraMap Ω F e) ≠ 0 := by
  have h2 : V.v β.1 (co x e c) = 1 := by rw [artin_galois_eq_lem_4510 hV, h1, div_self hc.ne']
  have h3 := (β.2.matrix_linear_iff_lem_570 ((hV.core_arithmetic_iff_lem_1046 h2.le).1 h2)).1 h.2
  rw [core_arithmetic_eq_lem_21162] at h2 h3
  rw [k.matrix_linear_eq_of_ideal_lem_72 β _ _ h2]
  omega

private theorem artin_galois_not_lem_64 (hC : LinearRecurrenceNs64) (hb : CoreArithmeticCountNs L b) (hV : CoreArithmeticNs1792 b V) {a e c c' : Ω} (hc : 0 < b c)
    (hx : x - algebraMap Ω F a ≠ 0) (h : V.PolynomialRingsNs2168 β (co x a c)⁻¹) (he : b (e - a) ≤ b c) (hc' : b c' = b c)
    (hr : V.v β.1 (co x e c') ≤ 1 ∧ V.MatrixLinearNs2330 (co x e c') β) : False := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hc1 : c' ≠ 0 := by rintro rfl; simp [← hc'] at hc
  have h1 := matrix_linear_prop_lem_726 hC hV (matrix_linear_prop_lem_2382 hC hV hr (artin_galois_le_lem_2196 (c := c' / c) hC hb hV (by simp [hc', hc.ne'])))
    (artin_galois_le_lem_2196 (c := (e - a) / c) hC hb hV (by rw [map_div₀]; exact (div_le_one₀ hc).2 he))
  have e1 : co x e c' * algebraMap Ω F (c' / c) + algebraMap Ω F ((e - a) / c) = co x a c := by
    have : algebraMap Ω F c' ≠ 0 := by simpa using hc1
    simp only [co, map_div₀, map_sub]
    field_simp
    ring
  rw [e1] at h1
  have h2 := artin_galois_prop_lem_1614 hC hV h h1.1 h1.2
  rw [inv_mul_cancel₀ (show co x a c ≠ 0 from div_ne_zero hx (by simpa using hc0))] at h2
  exact artin_galois_eq_lem_3334 hC hb hV h2

private theorem artin_galois_lt_lem_368 (hC : LinearRecurrenceNs64) (hb : CoreArithmeticCountNs L b) (hV : CoreArithmeticNs1792 b V) {a a₂ c₂ : Ω}
    (hx : x - algebraMap Ω F a₂ ≠ 0) (h : V.PolynomialRingsNs2168 β (co x a₂ c₂)⁻¹)
    (h1 : V.v β.1 (x - algebraMap Ω F a) < b (a₂ - a)) : b c₂ < b (a₂ - a) := by
  have h0 : 0 < b (a₂ - a) := zero_le.trans_lt h1
  have h2 := artin_galois_prop_lem_1578 hV h1
  have h3 := matrix_linear_prop_lem_726 hC hV ⟨h2.1, artin_galois_iff_lem_214 h2⟩ (artin_galois_le_lem_2196 (c := -((a₂ - a) / (a₂ - a))) hC hb hV (by simp [h0.ne']))
  rw [map_neg, ← sub_eq_add_neg, matrix_linear_eq_lem_14124] at h3
  have h4 := artin_galois_prop_lem_1614 hC hV h h3.1 h3.2
  have e1 : (co x a₂ c₂)⁻¹ * co x a₂ (a₂ - a) = algebraMap Ω F (c₂ / (a₂ - a)) := by
    simp only [co, map_div₀, inv_div]
    rw [div_mul_div_cancel₀ hx]
  rwa [e1, artin_galois_iff_lem_546 hC hb hV, map_div₀, div_lt_one₀ h0] at h4

end

theorem artin_galois_eq_lem_7560 : IsArtinGaloisEqPred212 := by
  intro hC hG hK h_card_hyp_78 h_le_hyp_5486 L Ω F _ _ _ _ _ _ b S V hb hV X B f β hT hβ
  have ch := h_card_hyp_78 L Ω F b S V hb hV f hT.full
  have k := hK L Ω F b S V hb hV
  have tr := h_le_hyp_5486 L Ω F b S V hb hV X B f hT
  simp only [complex_analytic_eq_lem_226] at tr
  have hx : ∀ c, X.x - algebraMap Ω F c ≠ 0 := fun c h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  choose π hπ hz using hT.vert
  have pos : ∀ ρ ∈ B.offDiag, 0 < b (ρ.2 - ρ.1) := fun ρ hρ => by
    simpa [pos_iff_ne_zero] using sub_ne_zero.2 (Finset.mem_offDiag.1 hρ).2.2.symm
  have hg : ∀ i, ArtinGaloisNs1820 b (V.v i) (co X.x (π i).1 ((π i).2 - (π i).1)) := fun i => by
    have := k.prop_fld_1822 i
    rwa [hz i] at this
  have sz := fun i => size (pos _ (hπ i)) (hg i)
  have mem : ∀ i, (π i).1 ∈ B := fun i => (Finset.mem_offDiag.1 (hπ i)).1
  have pair : ∀ a ∈ B, ∀ a' ∈ B, 0 < b (a' - a) → (a, a') ∈ B.offDiag := fun a ha a' ha' h =>
    Finset.mem_offDiag.2 ⟨ha, ha', by rintro (rfl : a = a'); simp at h⟩
  have polynomial_rings_ne_of_card_lem : ∀ γ : S.CoreArithmeticNs3758, ¬V.PolynomialRingsNs2168 γ (co X.x (π γ.1).1 ((π γ.1).2 - (π γ.1).1))⁻¹ → ∃ e,
      b (e - (π γ.1).1) ≤ b ((π γ.1).2 - (π γ.1).1) ∧ V.PolynomialRingsNs2168 γ (co X.x e ((π γ.1).2 - (π γ.1).1)) := fun γ h => by
    have h1 := ((hG L Ω F b hb _ _).2 (hg γ.1)).1
    have h2 := artin_galois_prop_lem_2846 hC hb hV ⟨h1.le, by_contra fun hh => h (artin_galois_ne_zero_lem_738 hC hV h1 hh)⟩
    have h0 : (π γ.1).2 - (π γ.1).1 ≠ 0 := by simpa [pos_iff_ne_zero] using pos _ (hπ γ.1)
    generalize V.ev γ _ = l at h2
    refine ⟨(π γ.1).1 + algebraMap L Ω l * ((π γ.1).2 - (π γ.1).1), ?_, ?_⟩
    · rw [add_sub_cancel_left, map_mul]
      exact mul_le_of_le_one_left zero_le (hb.abelian_heights_le_lem_6 l)
    · rwa [← matrix_linear_eq_lem_14124 (π γ.1).1, add_sub_cancel_left, mul_div_cancel_right₀ _ h0]
  by_cases h1 : ∃ y, V.ConvexMeasureGenNs b f β y ∧ y.suppSumProdDef 0 X.x ∧ y.val X.x ∈ B
  · obtain ⟨y, hy, hyx, h_mem_hyp_1420⟩ := h1
    refine ⟨y.val X.x, fun γ hγ => ?_, fun y' hy' hyx' h_mem_hyp_2998 => by_contra fun coeff_ne_zero_of_val_lem => ?_⟩
    · have hy2 := (ch.linear_recurrence_iff_lem_94 β γ y hy).2 hγ
      rcases le_or_gt (b (y.val X.x - (π γ.1).1)) (b ((π γ.1).2 - (π γ.1).1)) with h | h
      · exact artin_galois_ne_zero_lem_356 hV k (pos _ (hπ _)) ((tr _ (hπ _) γ).2 y _ hy2 hyx rfl h_mem_hyp_1420 h) (by rw [sz, max_eq_left h])
      · have h0 := zero_le.trans_lt h
        have h2 := (tr _ (pair _ (mem _) _ h_mem_hyp_1420 h0) γ).2 y _ hy2 hyx rfl h_mem_hyp_1420 le_rfl
        exact absurd ((core_arithmetic_eq_zero_lem_372 hC hb hV h0 (artin_galois_prop_lem_1578 hV (by simpa [sz] using h)) _).1 h2) (lt_irrefl _)
    · have h0 : 0 < b (y'.val X.x - y.val X.x) := by simpa [pos_iff_ne_zero] using sub_ne_zero.2 coeff_ne_zero_of_val_lem
      have h2 := (tr _ (pair _ h_mem_hyp_1420 _ h_mem_hyp_2998 h0) β).2
      exact absurd ((core_arithmetic_eq_zero_lem_372 hC hb hV h0 (h2 y _ hy hyx rfl h_mem_hyp_1420 (by simp)) _).1 (h2 y' _ hy' hyx' rfl h_mem_hyp_2998 le_rfl))
        (lt_irrefl _)
  suffices ∃ a : Ω, ∀ γ, V.CoreArithmeticNs3992 Ω f β γ → V.idealIdealDef Ω γ (X.x - algebraMap Ω F a) ≠ 0 from
    this.imp fun a h => ⟨h, fun y h2 h3 h4 => absurd ⟨y, h2, h3, h4⟩ h1⟩
  by_cases h2 : ∃ g, V.CoreArithmeticNs3992 Ω f β g ∧ V.PolynomialRingsNs2168 g (co X.x (π g.1).1 ((π g.1).2 - (π g.1).1))⁻¹
  · obtain ⟨g, hg1, hg2⟩ := h2
    refine ⟨(π g.1).1, fun γ hγ => ?_⟩
    have convexMeasureDef_662 := core_arithmetic_prop_lem_946 (core_arithmetic_eq_lem_10634 hγ) hg1
    have p1 := pos _ (hπ γ.1)
    by_cases h3 : V.PolynomialRingsNs2168 γ (co X.x (π γ.1).1 ((π γ.1).2 - (π γ.1).1))⁻¹
    · rcases le_or_gt (b ((π g.1).1 - (π γ.1).1)) (b ((π γ.1).2 - (π γ.1).1)) with h | h
      · have h4 : V.v γ.1 (co X.x (π g.1).1 ((π γ.1).2 - (π γ.1).1)) = 1 := by
          rw [artin_galois_eq_lem_4510 hV, sz, max_eq_left h, div_self p1.ne']
        intro h5
        refine artin_galois_not_lem_64 hC hb hV p1 (hx _) h3 h rfl ⟨h4.le, Or.inr ?_⟩
        rw [core_arithmetic_eq_lem_21162] at h4 ⊢
        rw [← k.matrix_linear_eq_of_ideal_lem_72 γ _ _ h4, h5]
      · have h0 := zero_le.trans_lt h
        have h4 : V.v γ.1 (X.x - algebraMap Ω F (π γ.1).1) < b ((π g.1).1 - (π γ.1).1) := by simpa [sz] using h
        have h5 := artin_galois_lt_lem_368 hC hb hV (hx _) (((tr _ (hπ g.1) g).1 γ (core_arithmetic_eq_lem_10634 convexMeasureDef_662)).1 hg2) h4
        have core_arithmetic_eq_lem_23628 := ((tr _ (pair _ (mem _) _ (mem _) h0) γ).1 g convexMeasureDef_662).2 _ (by simp) (artin_galois_prop_lem_1578 hV h4)
        exact absurd ((core_arithmetic_eq_zero_lem_372 hC hb hV h0 core_arithmetic_eq_lem_23628 _).1 (artin_galois_prop_lem_1578 hV (by simpa [sz] using h5))) (lt_irrefl _)
    · obtain ⟨e, he, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_ne_of_card_lem γ h3
      have h4 := ((tr _ (hπ γ.1) γ).1 g convexMeasureDef_662).2 e he core_arithmetic_eq_lem_15176
      have h5 := h4.1
      rw [artin_galois_eq_lem_4510 hV, div_le_one₀ p1, sz, max_le_iff] at h5
      have core_arithmetic_eq_lem_23628 : b ((π g.1).1 - e) < b ((π γ.1).2 - (π γ.1).1) := by
        rcases h5.1.lt_or_eq with h | h
        · exact (core_arithmetic_eq_zero_lem_372 hC hb hV p1 h4 _).1 (artin_galois_prop_lem_1578 hV (by simpa [sz] using h))
        · exact (artin_galois_not_lem_64 hC hb hV (pos _ (hπ g.1)) (hx _) hg2 (h ▸ h5.2) h.symm ⟨h4.1, artin_galois_iff_lem_214 h4⟩).elim
      refine artin_galois_ne_zero_lem_356 hV k p1 ((core_arithmetic_eq_zero_lem_372 hC hb hV p1 core_arithmetic_eq_lem_15176 _).2 core_arithmetic_eq_lem_23628) ?_
      rw [sz, max_eq_left]
      simpa using b.map_add_le core_arithmetic_eq_lem_23628.le he
  · obtain ⟨e, he, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_ne_of_card_lem β fun h => h2 ⟨β, core_arithmetic_eq_lem_23088 V hβ, h⟩
    refine ⟨e, fun γ hγ => ?_⟩
    obtain ⟨e', matrix_linear_eq_zero_lem_1192, hv'⟩ := polynomial_rings_ne_of_card_lem γ fun h => h2 ⟨γ, hγ, h⟩
    have h3 := ((tr _ (hπ β.1) β).1 γ hγ).2 e he core_arithmetic_eq_lem_15176
    have h4 := (((tr _ (hπ γ.1) γ).1 β (core_arithmetic_eq_lem_10634 hγ)).2 e' matrix_linear_eq_zero_lem_1192 hv').1
    have h5 := h3.1
    rw [artin_galois_eq_lem_4510 hV, div_le_one₀ (pos _ (hπ _))] at h4 h5
    refine artin_galois_ne_zero_lem_356 hV k (pos _ (hπ _)) h3 (le_antisymm h5 ?_)
    rw [sz] at h4 ⊢
    exact ((le_max_left _ _).trans h4).trans (le_max_left _ _)

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
