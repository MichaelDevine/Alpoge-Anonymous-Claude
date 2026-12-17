import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : AuxNs5357 L} {V : AuxStruct285 F S} {β : S.aux_sym_10325} {x : F}

private def co (x : F) (e c : Ω) : F := (x - algebraMap Ω F e) / algebraMap Ω F c

private theorem aux_sym_2649 (e a a' : Ω) : aux_sym_8326 x e (e + a' - a) = co x e (a' - a) := by
  have : e + a' - a - e = a' - a := by ring
  rw [aux_sym_8326, this, co]

private theorem aux_eq_lem_16635 (e e' c : Ω) : co x e c - algebraMap Ω F ((e' - e) / c) = co x e' c := by
  simp only [co, map_div₀, map_sub]
  ring

private theorem aux_eq_lem_13620 (e c : Ω) : co x e c = c⁻¹ • (x - algebraMap Ω F e) := by
  rw [co, Algebra.smul_def, map_inv₀, div_eq_inv_mul]

private theorem alg_hom_eq_lem_169 (hV : AuxStruct159 b V) (i : S.ι) (e c : Ω) :
    V.v i (co x e c) = V.v i (x - algebraMap Ω F e) / b c := by rw [co, map_div₀, hV.ext]

private theorem size {w : Valuation F ℝ≥0} {a c : Ω} (hc : 0 < b c) (h : AuxNs4021 b w (co x a c)) (e : Ω) :
    w (x - algebraMap Ω F e) = max (b c) (b (e - a)) := by
  have h1 := (h ((e - a) / c)).2
  rw [aux_eq_lem_16635, co, map_div₀, (h c).1, div_eq_iff hc.ne', max_mul, one_mul, map_div₀, div_mul_cancel₀ _ hc.ne'] at h1
  exact h1

private theorem aux_iff_lem_732 (hC : AuxNs2638) (hb : AuxNs2722 L b) (hV : AuxStruct159 b V) {e c : Ω} (hc : 0 < b c)
    (h : V.AuxNs6466 β (co x e c)) (e' : Ω) : V.AuxNs6466 β (co x e' c) ↔ b (e' - e) < b c := by
  rw [← div_lt_one₀ hc, ← map_div₀, ← alg_hom_iff_lem_44 (β := β) hC hb hV, ← aux_eq_lem_16635 e e']
  exact ⟨fun h2 => by simpa using aux_lem_6051 hC hV h h2, fun h2 => aux_lem_6051 hC hV h h2⟩

private theorem of_alg_hom_lem_116 (hV : AuxStruct159 b V) {e c : Ω} (h : V.v β.1 (x - algebraMap Ω F e) < b c) :
    V.AuxNs6466 β (co x e c) :=
  aux_lem_3412 hV (by rw [alg_hom_eq_lem_169 hV]; exact (div_lt_one₀ (zero_le.trans_lt h)).2 h)

private theorem alg_hom_ne_zero_lem_22 (hV : AuxStruct159 b V) (k : V.AuxStruct41 b) {e c : Ω} (hc : 0 < b c) (h : V.AuxNs6466 β (co x e c))
    (h1 : V.v β.1 (x - algebraMap Ω F e) = b c) : V.aux_sym_120 Ω β (x - algebraMap Ω F e) ≠ 0 := by
  have h2 : V.v β.1 (co x e c) = 1 := by rw [alg_hom_eq_lem_169 hV, h1, div_self hc.ne']
  have h3 := (β.2.aux_iff_lem_967 ((hV.aux_iff_lem_2068 h2.le).1 h2)).1 h.2
  rw [aux_eq_lem_13620] at h2 h3
  rw [k.aux_sym_7887 β _ _ h2]
  omega

private theorem of_alg_hom_lem_201 (hC : AuxNs2638) (hb : AuxNs2722 L b) (hV : AuxStruct159 b V) {a e c c' : Ω} (hc : 0 < b c)
    (hx : x - algebraMap Ω F a ≠ 0) (h : V.AuxNs6466 β (co x a c)⁻¹) (he : b (e - a) ≤ b c) (hc' : b c' = b c)
    (hr : V.v β.1 (co x e c') ≤ 1 ∧ V.aux_sym_8954 (co x e c') β) : False := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hc1 : c' ≠ 0 := by rintro rfl; simp [← hc'] at hc
  have h1 := aux_lem_9901 hC hV (aux_lem_30819 hC hV hr (alg_hom_le_lem_30 (c := c' / c) hC hb hV (by simp [hc', hc.ne'])))
    (alg_hom_le_lem_30 (c := (e - a) / c) hC hb hV (by rw [map_div₀]; exact (div_le_one₀ hc).2 he))
  have e1 : co x e c' * algebraMap Ω F (c' / c) + algebraMap Ω F ((e - a) / c) = co x a c := by
    have : algebraMap Ω F c' ≠ 0 := by simpa using hc1
    simp only [co, map_div₀, map_sub]
    field_simp
    ring
  rw [e1] at h1
  have h2 := aux_lem_16572 hC hV h h1.1 h1.2
  rw [inv_mul_cancel₀ (show co x a c ≠ 0 from div_ne_zero hx (by simpa using hc0))] at h2
  exact aux_lem_10898 hC hb hV h2

private theorem lt_of_alg_hom_lem_16 (hC : AuxNs2638) (hb : AuxNs2722 L b) (hV : AuxStruct159 b V) {a a₂ c₂ : Ω}
    (hx : x - algebraMap Ω F a₂ ≠ 0) (h : V.AuxNs6466 β (co x a₂ c₂)⁻¹)
    (h1 : V.v β.1 (x - algebraMap Ω F a) < b (a₂ - a)) : b c₂ < b (a₂ - a) := by
  have h0 : 0 < b (a₂ - a) := zero_le.trans_lt h1
  have h2 := of_alg_hom_lem_116 hV h1
  have h3 := aux_lem_9901 hC hV ⟨h2.1, aux_lem_9417 h2⟩ (alg_hom_le_lem_30 (c := -((a₂ - a) / (a₂ - a))) hC hb hV (by simp [h0.ne']))
  rw [map_neg, ← sub_eq_add_neg, aux_eq_lem_16635] at h3
  have h4 := aux_lem_16572 hC hV h h3.1 h3.2
  have e1 : (co x a₂ c₂)⁻¹ * co x a₂ (a₂ - a) = algebraMap Ω F (c₂ / (a₂ - a)) := by
    simp only [co, map_div₀, inv_div]
    rw [div_mul_div_cancel₀ hx]
  rwa [e1, alg_hom_iff_lem_44 hC hb hV, map_div₀, div_lt_one₀ h0] at h4

end

theorem aux_lem_24143 : auxDef_1554 := by
  intro hC hG hK h_step_24630 h_step_19766 L Ω F _ _ _ _ _ _ b S V hb hV X B f β hT hβ
  have ch := h_step_24630 L Ω F b S V hb hV f hT.full
  have k := hK L Ω F b S V hb hV
  have tr := h_step_19766 L Ω F b S V hb hV X B f hT
  simp only [aux_sym_2649] at tr
  have hx : ∀ c, X.x - algebraMap Ω F c ≠ 0 := fun c h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  choose π hπ hz using hT.vert
  have pos : ∀ ρ ∈ B.offDiag, 0 < b (ρ.2 - ρ.1) := fun ρ hρ => by
    simpa [pos_iff_ne_zero] using sub_ne_zero.2 (Finset.mem_offDiag.1 hρ).2.2.symm
  have hg : ∀ i, AuxNs4021 b (V.v i) (co X.x (π i).1 ((π i).2 - (π i).1)) := fun i => by
    have := k.fld_2311 i
    rwa [hz i] at this
  have sz := fun i => size (pos _ (hπ i)) (hg i)
  have mem : ∀ i, (π i).1 ∈ B := fun i => (Finset.mem_offDiag.1 (hπ i)).1
  have pair : ∀ a ∈ B, ∀ a' ∈ B, 0 < b (a' - a) → (a, a') ∈ B.offDiag := fun a ha a' ha' h =>
    Finset.mem_offDiag.2 ⟨ha, ha', by rintro (rfl : a = a'); simp at h⟩
  have aux_sym_8619 : ∀ γ : S.aux_sym_10325, ¬V.AuxNs6466 γ (co X.x (π γ.1).1 ((π γ.1).2 - (π γ.1).1))⁻¹ → ∃ e,
      b (e - (π γ.1).1) ≤ b ((π γ.1).2 - (π γ.1).1) ∧ V.AuxNs6466 γ (co X.x e ((π γ.1).2 - (π γ.1).1)) := fun γ h => by
    have h1 := ((hG L Ω F b hb _ _).2 (hg γ.1)).1
    have h2 := aux_lem_30433 hC hb hV ⟨h1.le, by_contra fun hh => h (aux_lem_27851 hC hV h1 hh)⟩
    have h0 : (π γ.1).2 - (π γ.1).1 ≠ 0 := by simpa [pos_iff_ne_zero] using pos _ (hπ γ.1)
    generalize V.ev γ _ = l at h2
    refine ⟨(π γ.1).1 + algebraMap L Ω l * ((π γ.1).2 - (π γ.1).1), ?_, ?_⟩
    · rw [add_sub_cancel_left, map_mul]
      exact mul_le_of_le_one_left zero_le (hb.aux_le_lem_15 l)
    · rwa [← aux_eq_lem_16635 (π γ.1).1, add_sub_cancel_left, mul_div_cancel_right₀ _ h0]
  by_cases h1 : ∃ y, V.aux_sym_995 b f β y ∧ y.aux_decl_218 0 X.x ∧ y.val X.x ∈ B
  · obtain ⟨y, hy, hyx, h_step_17361⟩ := h1
    refine ⟨y.val X.x, fun γ hγ => ?_, fun y' hy' hyx' h_step_38771 => by_contra fun aux_sym_8036 => ?_⟩
    · have hy2 := (ch.aux_sym_9434 β γ y hy).2 hγ
      rcases le_or_gt (b (y.val X.x - (π γ.1).1)) (b ((π γ.1).2 - (π γ.1).1)) with h | h
      · exact alg_hom_ne_zero_lem_22 hV k (pos _ (hπ _)) ((tr _ (hπ _) γ).2 y _ hy2 hyx rfl h_step_17361 h) (by rw [sz, max_eq_left h])
      · have h0 := zero_le.trans_lt h
        have h2 := (tr _ (pair _ (mem _) _ h_step_17361 h0) γ).2 y _ hy2 hyx rfl h_step_17361 le_rfl
        exact absurd ((aux_iff_lem_732 hC hb hV h0 (of_alg_hom_lem_116 hV (by simpa [sz] using h)) _).1 h2) (lt_irrefl _)
    · have h0 : 0 < b (y'.val X.x - y.val X.x) := by simpa [pos_iff_ne_zero] using sub_ne_zero.2 aux_sym_8036
      have h2 := (tr _ (pair _ h_step_17361 _ h_step_38771 h0) β).2
      exact absurd ((aux_iff_lem_732 hC hb hV h0 (h2 y _ hy hyx rfl h_step_17361 (by simp)) _).1 (h2 y' _ hy' hyx' rfl h_step_38771 le_rfl))
        (lt_irrefl _)
  suffices ∃ a : Ω, ∀ γ, V.AuxNs6868 Ω f β γ → V.aux_sym_120 Ω γ (X.x - algebraMap Ω F a) ≠ 0 from
    this.imp fun a h => ⟨h, fun y h2 h3 h4 => absurd ⟨y, h2, h3, h4⟩ h1⟩
  by_cases h2 : ∃ g, V.AuxNs6868 Ω f β g ∧ V.AuxNs6466 g (co X.x (π g.1).1 ((π g.1).2 - (π g.1).1))⁻¹
  · obtain ⟨g, hg1, hg2⟩ := h2
    refine ⟨(π g.1).1, fun γ hγ => ?_⟩
    have aux_sym_8265 := aux_lem_8169 (aux_lem_13780 hγ) hg1
    have p1 := pos _ (hπ γ.1)
    by_cases h3 : V.AuxNs6466 γ (co X.x (π γ.1).1 ((π γ.1).2 - (π γ.1).1))⁻¹
    · rcases le_or_gt (b ((π g.1).1 - (π γ.1).1)) (b ((π γ.1).2 - (π γ.1).1)) with h | h
      · have h4 : V.v γ.1 (co X.x (π g.1).1 ((π γ.1).2 - (π γ.1).1)) = 1 := by
          rw [alg_hom_eq_lem_169 hV, sz, max_eq_left h, div_self p1.ne']
        intro h5
        refine of_alg_hom_lem_201 hC hb hV p1 (hx _) h3 h rfl ⟨h4.le, Or.inr ?_⟩
        rw [aux_eq_lem_13620] at h4 ⊢
        rw [← k.aux_sym_7887 γ _ _ h4, h5]
      · have h0 := zero_le.trans_lt h
        have h4 : V.v γ.1 (X.x - algebraMap Ω F (π γ.1).1) < b ((π g.1).1 - (π γ.1).1) := by simpa [sz] using h
        have h5 := lt_of_alg_hom_lem_16 hC hb hV (hx _) (((tr _ (hπ g.1) g).1 γ (aux_lem_13780 aux_sym_8265)).1 hg2) h4
        have aux_sym_10106 := ((tr _ (pair _ (mem _) _ (mem _) h0) γ).1 g aux_sym_8265).2 _ (by simp) (of_alg_hom_lem_116 hV h4)
        exact absurd ((aux_iff_lem_732 hC hb hV h0 aux_sym_10106 _).1 (of_alg_hom_lem_116 hV (by simpa [sz] using h5))) (lt_irrefl _)
    · obtain ⟨e, he, aux_sym_6589⟩ := aux_sym_8619 γ h3
      have h4 := ((tr _ (hπ γ.1) γ).1 g aux_sym_8265).2 e he aux_sym_6589
      have h5 := h4.1
      rw [alg_hom_eq_lem_169 hV, div_le_one₀ p1, sz, max_le_iff] at h5
      have aux_sym_10106 : b ((π g.1).1 - e) < b ((π γ.1).2 - (π γ.1).1) := by
        rcases h5.1.lt_or_eq with h | h
        · exact (aux_iff_lem_732 hC hb hV p1 h4 _).1 (of_alg_hom_lem_116 hV (by simpa [sz] using h))
        · exact (of_alg_hom_lem_201 hC hb hV (pos _ (hπ g.1)) (hx _) hg2 (h ▸ h5.2) h.symm ⟨h4.1, aux_lem_9417 h4⟩).elim
      refine alg_hom_ne_zero_lem_22 hV k p1 ((aux_iff_lem_732 hC hb hV p1 aux_sym_6589 _).2 aux_sym_10106) ?_
      rw [sz, max_eq_left]
      simpa using b.map_add_le aux_sym_10106.le he
  · obtain ⟨e, he, aux_sym_6589⟩ := aux_sym_8619 β fun h => h2 ⟨β, aux_lem_29850 V hβ, h⟩
    refine ⟨e, fun γ hγ => ?_⟩
    obtain ⟨e', aux_sym_7719, hv'⟩ := aux_sym_8619 γ fun h => h2 ⟨γ, hγ, h⟩
    have h3 := ((tr _ (hπ β.1) β).1 γ hγ).2 e he aux_sym_6589
    have h4 := (((tr _ (hπ γ.1) γ).1 β (aux_lem_13780 hγ)).2 e' aux_sym_7719 hv').1
    have h5 := h3.1
    rw [alg_hom_eq_lem_169 hV, div_le_one₀ (pos _ (hπ _))] at h4 h5
    refine alg_hom_ne_zero_lem_22 hV k (pos _ (hπ _)) h3 (le_antisymm h5 ?_)
    rw [sz] at h4 ⊢
    exact ((le_max_left _ _).trans h4).trans (le_max_left _ _)

end aux_sym_5167.AuxNs6291.AuxNs6813
