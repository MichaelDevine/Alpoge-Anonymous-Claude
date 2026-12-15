import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

private theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hR : ArtinGaloisStruct332 L t) (b : ArtinGaloisDefsNs6 L t) {c : Ω}
    (hc : c ≠ 0) (ξ : Ω) : ∀ᶠ l in Filter.cofinite, b.1 (algebraMap L Ω l * c - ξ) = max (b.1 c) (b.1 ξ) := by
  rcases le_or_gt (b.1 ξ) (b.1 c) with h | h
  · obtain ⟨l₀, h₀⟩ := hR.residue b (ξ / c) (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
    filter_upwards [Filter.eventually_cofinite_ne l₀] with l hl
    have e : algebraMap L Ω l * c - ξ = c * (algebraMap L Ω (l - l₀) - (ξ / c - algebraMap L Ω l₀)) := by
      rw [map_sub]
      field_simp
      ring
    have h1 := b.core_arithmetic_le_lem_50 (sub_ne_zero.2 hl)
    rw [e, map_mul, Valuation.map_sub_eq_of_lt_left _ (h₀.trans_eq h1.symm), h1, mul_one, max_eq_left h]
  · refine Filter.Eventually.of_forall fun l => ?_
    rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right]
    rw [map_mul]
    exact (mul_le_of_le_one_left' (b.artin_galois_exists_lem_4 l)).trans_lt h

theorem core_arithmetic_eq_lem_15460 : IsWittSubspaceEqPred564 := by
  intro G h_eq_hyp_8192 hF L Ω F _ _ _ _ _ _ t hB X b S M hM β c hc hmid
  have cl := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have := hB.core_arithmetic_eq_lem_294
  have ex : ∀ l : L, ∃ x, l ≠ 0 → M.Over x β ∧ x.val (M.par β) = algebraMap L Ω l * c := fun l => by
    by_cases hl : l = 0
    · exact ⟨(cl.val_fld_5518 Ω F).nonempty.some, fun h => absurd hl h⟩
    · obtain ⟨x, hx, -⟩ := (h_eq_hyp_8192 L Ω F t hB X b S M hM β).2.1 (algebraMap L Ω l * c) (by
        unfold ComplexAnalyticNs64.CoreArithmeticNs2922
        rwa [map_mul, b.core_arithmetic_le_lem_50 hl, one_mul])
      exact ⟨x, fun _ => hx⟩
  choose P hP using ex
  refine ⟨P, hP, fun a ha => ?_⟩
  let CoreArithmeticNs3170 : F → Prop := fun a => a ≠ 0 ∧ ∃ s ≠ 0, ∀ᶠ l in Filter.cofinite, (P l).nat_deg_exists_lem a = 0 ∧ b.1 ((P l).val a) = s
  have mk : ∀ a s, s ≠ 0 → (∀ᶠ l in Filter.cofinite, (P l).suppSumProdDef 0 a ∧ b.1 ((P l).val a) = s) → CoreArithmeticNs3170 a := by
    intro a s hs h
    have ha : a ≠ 0 := by
      rintro rfl
      obtain ⟨l, h1, h2⟩ := h.exists
      rw [((P l).matrix_linear_iff_lem_4 cl h1).2 (Or.inl rfl), map_zero] at h2
      exact hs h2.symm
    exact ⟨ha, s, hs, h.mono fun l h =>
      ⟨((P l).core_arithmetic_iff_lem_16 cl ha h.1).1 fun h0 => hs (by simpa [h0] using h.2.symm),
      h.2⟩⟩
  have mul : ∀ a a', CoreArithmeticNs3170 a → CoreArithmeticNs3170 a' → CoreArithmeticNs3170 (a * a') := by
    rintro a a' ⟨ha, s, hs, h⟩ ⟨ha', s', hs', h'⟩
    refine ⟨mul_ne_zero ha ha', s * s', mul_ne_zero hs hs', ?_⟩
    filter_upwards [h, h'] with l h h'
    rw [cl.val_eq_lem_308 _ _ _ _ _ ha ha', (P l).artin_galois_mem_lem_24 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816 (Or.inr h.1.ge)
      (Or.inr h'.1.ge), map_mul, h.1, h'.1, h.2, h'.2]
    exact ⟨rfl, rfl⟩
  have pow : ∀ a (n : ℤ), CoreArithmeticNs3170 a → CoreArithmeticNs3170 (a ^ n) := by
    rintro a n ⟨ha, s, hs, h⟩
    refine ⟨zpow_ne_zero _ ha, s ^ n, zpow_ne_zero _ hs, h.mono fun l h => ?_⟩
    rw [(P l).artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 ha, (P l).val_lt_lem_6 cl ha h.1, map_zpow₀, h.1, h.2]
    exact ⟨mul_zero _, rfl⟩
  have const : ∀ e : Ω, e ≠ 0 → CoreArithmeticNs3170 (algebraMap Ω F e) := fun e he => mk _ (b.1 e) (by simpa using he)
    (.of_forall fun l => ⟨(P l).artin_galois_eq_lem_1500 cl.val_fld_270 e,
      by rw [(P l).val_iff_lem_102 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816]⟩)
  have line : ∀ ξ, CoreArithmeticNs3170 (M.par β - algebraMap Ω F ξ) := fun ξ => mk _ (max (b.1 c) (b.1 ξ)) (by simp [hc]) (by
    filter_upwards [matrix_linear_prop_of_mvpoly_poly_lem_16 (G.val_fld_1726.mean L Ω t hB) b hc ξ, Filter.eventually_cofinite_ne 0] with l h hl
    have h1 := (hM.par β).1.1 _ (hP l hl).1
    have h2 := (P l).artin_galois_eq_lem_1500 cl.val_fld_270 ξ
    rw [(P l).artin_galois_mem_lem_14 cl h1 h2, (hP l hl).2, (P l).val_iff_lem_102 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816]
    exact ⟨(P l).matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482 h1 h2, h⟩)
  obtain ⟨e, k, m, u, he, -, -, hu, rfl, -⟩ := hF L Ω F t hB X b S M hM β a ha
  rw [Algebra.smul_def]
  refine (mul _ _ (const e he) (mul _ _ (mul _ _ (pow _ _ (by simpa using line 0))
    (Finset.prod_induction _ CoreArithmeticNs3170 mul (by simpa using const 1 one_ne_zero) fun ξ _ => pow _ _ (line ξ)))
    ⟨hu.matrix_linear_ne_zero_lem_18, 1, one_ne_zero, ?_⟩)).2
  filter_upwards [Filter.eventually_cofinite_ne 0] with l hl
  exact (hu.1 _ (hP l hl).1).imp_right (CombinatoricsGraphDenseNs.combinatorics_graph_eq_lem_4692 _)

end Arithmetic2.CoreArithmeticNs3662.Local2
