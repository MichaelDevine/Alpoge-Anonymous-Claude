import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

private theorem aux_sym_378 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hR : GaloisFinrankAlgHomStruct L t) (b : aux_sym_3292 L t) {c : Ω}
    (hc : c ≠ 0) (ξ : Ω) : ∀ᶠ l in Filter.cofinite, b.1 (algebraMap L Ω l * c - ξ) = max (b.1 c) (b.1 ξ) := by
  rcases le_or_gt (b.1 ξ) (b.1 c) with h | h
  · obtain ⟨l₀, h₀⟩ := hR.residue b (ξ / c) (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
    filter_upwards [Filter.eventually_cofinite_ne l₀] with l hl
    have e : algebraMap L Ω l * c - ξ = c * (algebraMap L Ω (l - l₀) - (ξ / c - algebraMap L Ω l₀)) := by
      rw [map_sub]
      field_simp
      ring
    have h1 := b.aux_eq_lem_84 (sub_ne_zero.2 hl)
    rw [e, map_mul, Valuation.map_sub_eq_of_lt_left _ (h₀.trans_eq h1.symm), h1, mul_one, max_eq_left h]
  · refine Filter.Eventually.of_forall fun l => ?_
    rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right]
    rw [map_mul]
    exact (mul_le_of_le_one_left' (b.alg_hom_le_lem l)).trans_lt h

theorem aux_lem_19949 : auxDef_4752 := by
  intro G h_step_46992 hF L Ω F _ _ _ _ _ _ t hB X b S M hM β c hc hmid
  have cl := G.aux_sym_5632
  have := hB.aux_lem_595
  have ex : ∀ l : L, ∃ x, l ≠ 0 → M.Over x β ∧ x.val (M.par β) = algebraMap L Ω l * c := fun l => by
    by_cases hl : l = 0
    · exact ⟨(cl.fld_2430 Ω F).nonempty.some, fun h => absurd hl h⟩
    · obtain ⟨x, hx, -⟩ := (h_step_46992 L Ω F t hB X b S M hM β).2.1 (algebraMap L Ω l * c) (by
        unfold AuxStruct121.aux_sym_7899
        rwa [map_mul, b.aux_eq_lem_84 hl, one_mul])
      exact ⟨x, fun _ => hx⟩
  choose P hP using ex
  refine ⟨P, hP, fun a ha => ?_⟩
  let aux_sym_8606 : F → Prop := fun a => a ≠ 0 ∧ ∃ s ≠ 0, ∀ᶠ l in Filter.cofinite, (P l).aux_sym_61 a = 0 ∧ b.1 ((P l).val a) = s
  have mk : ∀ a s, s ≠ 0 → (∀ᶠ l in Filter.cofinite, (P l).aux_decl_218 0 a ∧ b.1 ((P l).val a) = s) → aux_sym_8606 a := by
    intro a s hs h
    have ha : a ≠ 0 := by
      rintro rfl
      obtain ⟨l, h1, h2⟩ := h.exists
      rw [((P l).aux_iff_lem_8 cl h1).2 (Or.inl rfl), map_zero] at h2
      exact hs h2.symm
    exact ⟨ha, s, hs, h.mono fun l h =>
      ⟨((P l).aux_iff_lem_31 cl ha h.1).1 fun h0 => hs (by simpa [h0] using h.2.symm),
      h.2⟩⟩
  have mul : ∀ a a', aux_sym_8606 a → aux_sym_8606 a' → aux_sym_8606 (a * a') := by
    rintro a a' ⟨ha, s, hs, h⟩ ⟨ha', s', hs', h'⟩
    refine ⟨mul_ne_zero ha ha', s * s', mul_ne_zero hs hs', ?_⟩
    filter_upwards [h, h'] with l h h'
    rw [cl.aux_sym_7194 _ _ _ _ _ ha ha', (P l).aux_lem_585 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926 (Or.inr h.1.ge)
      (Or.inr h'.1.ge), map_mul, h.1, h'.1, h.2, h'.2]
    exact ⟨rfl, rfl⟩
  have pow : ∀ a (n : ℤ), aux_sym_8606 a → aux_sym_8606 (a ^ n) := by
    rintro a n ⟨ha, s, hs, h⟩
    refine ⟨zpow_ne_zero _ ha, s ^ n, zpow_ne_zero _ hs, h.mono fun l h => ?_⟩
    rw [(P l).aux_eq_lem_11419 cl.aux_sym_7194 ha, (P l).aux_eq_lem_201 cl ha h.1, map_zpow₀, h.1, h.2]
    exact ⟨mul_zero _, rfl⟩
  have const : ∀ e : Ω, e ≠ 0 → aux_sym_8606 (algebraMap Ω F e) := fun e he => mk _ (b.1 e) (by simpa using he)
    (.of_forall fun l => ⟨(P l).aux_sym_1816 cl.fld_124 e,
      by rw [(P l).alg_hom_eq_lem_71 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926]⟩)
  have line : ∀ ξ, aux_sym_8606 (M.par β - algebraMap Ω F ξ) := fun ξ => mk _ (max (b.1 c) (b.1 ξ)) (by simp [hc]) (by
    filter_upwards [aux_sym_378 (G.fld_761.mean L Ω t hB) b hc ξ, Filter.eventually_cofinite_ne 0] with l h hl
    have h1 := (hM.par β).1.1 _ (hP l hl).1
    have h2 := (P l).aux_sym_1816 cl.fld_124 ξ
    rw [(P l).aux_lem_432 cl h1 h2, (hP l hl).2, (P l).alg_hom_eq_lem_71 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926]
    exact ⟨(P l).aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120 h1 h2, h⟩)
  obtain ⟨e, k, m, u, he, -, -, hu, rfl, -⟩ := hF L Ω F t hB X b S M hM β a ha
  rw [Algebra.smul_def]
  refine (mul _ _ (const e he) (mul _ _ (mul _ _ (pow _ _ (by simpa using line 0))
    (Finset.prod_induction _ aux_sym_8606 mul (by simpa using const 1 one_ne_zero) fun ξ _ => pow _ _ (line ξ)))
    ⟨hu.aux_sym_356, 1, one_ne_zero, ?_⟩)).2
  filter_upwards [Filter.eventually_cofinite_ne 0] with l hl
  exact (hu.1 _ (hP l hl).1).imp_right (AuxNs270.eq_of_valuation_nnreal_lem_24 _)

end aux_sym_5167.AuxNs6291.aux_sym_141
