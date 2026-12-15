import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.Parshin.CoreArithmeticNs48.TensorLiouvilleLimitNs

open CoreArithmeticNs3662 Filter

section Limit

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k}
  {Φ : ∀ i, F₀ → F i}

def tensorLiouvilleDef_192 (hΦ : TensorLiouvilleNs154 (U : Filter I) Φ) (Q : ∀ i, Place k (F i)) : ValuationSubring F₀ where
  carrier := {f | ∀ᶠ i in U, Φ i f ∈ (Q i).R}
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.mul a b] with i h1 h2 h3
    rw [h3]
    exact mul_mem h1 h2
  one_mem' := by
    filter_upwards [hΦ.one] with i h1
    rw [h1]
    exact one_mem _
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.add a b] with i h1 h2 h3
    rw [h3]
    exact add_mem h1 h2
  zero_mem' := by
    filter_upwards [hΦ.mvpoly_poly_eq_lem_20] with i h1
    rw [h1]
    exact zero_mem _
  neg_mem' {a} ha := by
    filter_upwards [ha, hΦ.mvpoly_poly_eq_lem_14 a] with i h1 h2
    rw [h2]
    exact neg_mem h1
  mem_or_inv_mem' a := by
    by_contra h
    rw [not_or] at h
    have h1 : ∀ᶠ i in U, Φ i a ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.1
    have h2 : ∀ᶠ i in U, Φ i a⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.2
    have h3 : ∀ᶠ i in (U : Filter I), False := by
      filter_upwards [h1, h2, hΦ.core_arithmetic_eq_lem_90 a] with i g1 g2 coreArithmeticDef_2204
      rw [coreArithmeticDef_2204] at g2
      exact ((Q i).R.mem_or_inv_mem (Φ i a)).elim g1 g2
    exact h3.exists.elim fun _ h => h

theorem tensor_liouville_prop_lem_188 (hL : MatrixLinearNs2860 U φ Φ) (Q : ∀ i, Place k (F i)) :
    WittSubspaceNs64 U Φ Q ∨ ∃ P : Place k₀ F₀, IsTendstoCoeffEventuallyPred U Φ Q P := by
  by_cases h : tensorLiouvilleDef_192 U hL.hom Q = ⊤
  · left
    intro f
    have hf : f ∈ tensorLiouvilleDef_192 U hL.hom Q := h ▸ ValuationSubring.mem_top f
    exact hf
  · right
    refine ⟨⟨tensorLiouvilleDef_192 U hL.hom Q, fun c => ?_, h⟩, fun f => Iff.rfl⟩
    show ∀ᶠ i in (U : Filter I), _
    filter_upwards [hL.comm c] with i hi
    rw [hi]
    exact (Q i).prop_fld_770 _

end Limit

theorem tensor_liouville_eq_zero_lem_58 (L : LinearRecurrenceNs64) {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K]
    (P : Place k K) {a : K} (ha : ¬P.suppSumProdDef 0 a) : P.val a = 0 := by
  unfold Place.val
  split_ifs with hc0
  · obtain ⟨c, hc⟩ := hc0
    exfalso
    apply ha
    have h : a = (a - algebraMap k K c) + algebraMap k K c := by ring
    rw [h]
    exact L.artinGaloisDef_482 k K P 0 _ _ (P.sum_mem_lem_1812 (by norm_num) hc) (P.artin_galois_eq_lem_1500 L.val_fld_270 c)
  · rfl

section IsTendstoCoeffEventuallyPred

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [MatrixLinearNs232 k₀ F₀]
  [∀ i, MatrixLinearNs232 k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (L : LinearRecurrenceNs64) (hL : MatrixLinearNs2860 U φ Φ)
  {Q : ∀ i, Place k (F i)} {P : Place k₀ F₀} (hT : IsTendstoCoeffEventuallyPred U Φ Q P)
include L hL hT

theorem artin_galois_eq_zero_lem_626 {u : F₀} (hu : P.nat_deg_exists_lem u = 0) (hu0 : u ≠ 0) : ∀ᶠ i in U, (Q i).nat_deg_exists_lem (Φ i u) = 0 := by
  have h1 : u ∈ P.R := (L.val_fld_892 k₀ F₀ P u).mpr (Or.inr hu.ge)
  have h2 : u⁻¹ ∈ P.R := (L.val_fld_892 k₀ F₀ P u⁻¹).mpr (Or.inr (by rw [P.artin_galois_eq_lem_9850 L.val_eq_lem_308 hu0, hu]; rfl))
  filter_upwards [(hT u).mp h1, (hT u⁻¹).mp h2, hL.hom.core_arithmetic_eq_lem_90 u, hL.hom.matrix_linear_ne_zero_lem_18 hu0] with i g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278
  rw [coreArithmeticDef_2204] at g2
  have e1 := ((Q i).matrix_linear_iff_lem_570 artin_galois_eq_lem_10278).mp ((L.val_fld_892 k (F i) (Q i) _).mp g1)
  have e2 := ((Q i).matrix_linear_iff_lem_570 (inv_ne_zero artin_galois_eq_lem_10278)).mp ((L.val_fld_892 k (F i) (Q i) _).mp g2)
  rw [(Q i).artin_galois_eq_lem_9850 L.val_eq_lem_308 artin_galois_eq_lem_10278] at e2
  omega

theorem tensor_liouville_eventually_lem_56 : ∀ᶠ i in U, 0 < (Q i).nat_deg_exists_lem (Φ i P.polynomial_rings_exists_lem_18) := by
  have hz := P.matrix_linear_exists_lem_1188 L.val_fld_3306
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 L.val_fld_3306
  have h1 : P.polynomial_rings_exists_lem_18 ∈ P.R := (L.val_fld_892 k₀ F₀ P _).mpr (Or.inr (by rw [hz]; norm_num))
  have h2 : P.polynomial_rings_exists_lem_18⁻¹ ∉ P.R := by
    rw [L.val_fld_892 k₀ F₀ P, P.matrix_linear_iff_lem_570 (inv_ne_zero h_step_hyp_21172), P.artin_galois_eq_lem_9850 L.val_eq_lem_308 h_step_hyp_21172, hz]
    norm_num
  have h3 : ∀ᶠ i in U, Φ i P.polynomial_rings_exists_lem_18⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h2 ((hT _).mpr h)
  filter_upwards [h3, hL.hom.core_arithmetic_eq_lem_90 P.polynomial_rings_exists_lem_18, hL.hom.matrix_linear_ne_zero_lem_18 h_step_hyp_21172] with i g1 g2 coreArithmeticDef_2204
  rw [g2, L.val_fld_892 k (F i) (Q i), (Q i).matrix_linear_iff_lem_570 (inv_ne_zero coreArithmeticDef_2204), (Q i).artin_galois_eq_lem_9850 L.val_eq_lem_308 coreArithmeticDef_2204] at g1
  omega

theorem card_eq_lem_2 (f : F₀) : ∀ᶠ i in U, (Q i).nat_deg_exists_lem (Φ i f) = P.nat_deg_exists_lem f * (Q i).nat_deg_exists_lem (Φ i P.polynomial_rings_exists_lem_18) := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.mvpoly_poly_eq_lem_20] with i hi
    rw [hf, hi, (Q i).artin_galois_eq_zero_lem_4, P.artin_galois_eq_zero_lem_4, zero_mul]
  set z := P.polynomial_rings_exists_lem_18
  have hz := P.matrix_linear_exists_lem_1188 L.val_fld_3306
  have h_step_hyp_21172 : z ≠ 0 := P.matrix_linear_ne_zero_lem_230 L.val_fld_3306
  set n := P.nat_deg_exists_lem f
  have h_mem_hyp_3560 : z ^ (-n) ≠ 0 := zpow_ne_zero _ h_step_hyp_21172
  have hu0 : f * z ^ (-n) ≠ 0 := mul_ne_zero hf h_mem_hyp_3560
  have hu : P.nat_deg_exists_lem (f * z ^ (-n)) = 0 := by
    rw [L.val_eq_lem_308 k₀ F₀ P _ _ hf h_mem_hyp_3560, P.artin_galois_eq_zero_lem_668 L.val_eq_lem_308 h_step_hyp_21172, hz]
    ring
  have hfu : f = f * z ^ (-n) * z ^ n := by
    rw [mul_assoc, ← zpow_add₀ h_step_hyp_21172, neg_add_cancel, zpow_zero, mul_one]
  filter_upwards [artin_galois_eq_zero_lem_626 U L hL hT hu hu0, hL.hom.mul (f * z ^ (-n)) (z ^ n), hL.hom.matrix_linear_eq_lem_194 z n,
    hL.hom.matrix_linear_ne_zero_lem_18 hu0, hL.hom.matrix_linear_ne_zero_lem_18 h_step_hyp_21172] with i g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364
  rw [hfu, g2, coreArithmeticDef_2204, L.val_eq_lem_308 k (F i) (Q i) _ _ artin_galois_eq_lem_10278 (zpow_ne_zero _ artin_galois_eq_lem_1364), g1,
    (Q i).artin_galois_eq_zero_lem_668 L.val_eq_lem_308 artin_galois_eq_lem_1364, zero_add]

theorem matrix_linear_eq_lem_226 (f : F₀) : ∀ᶠ i in U, (Q i).val (Φ i f) = φ i (P.val f) := by
  by_cases hf : P.suppSumProdDef 0 f
  · set c := P.val f
    set g := f - algebraMap k₀ F₀ c
    have hg : P.suppSumProdDef 1 g := P.matrix_linear_prop_lem_254 L.val_fld_4816 hf
    filter_upwards [card_eq_lem_2 U L hL hT g, tensor_liouville_eventually_lem_56 U L hL hT, hL.hom.core_arithmetic_prop_lem_12 f (algebraMap k₀ F₀ c),
      hL.comm c, hL.hom.matrix_linear_iff_lem_8 g] with i g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364
    apply (Q i).matrix_linear_eq_lem_226 L.val_eq_lem_308 L.artinGaloisDef_482 L.val_fld_270 L.val_fld_4816
    rw [← artin_galois_eq_lem_10278, ← coreArithmeticDef_2204]
    rcases hg with hg | hg
    · exact Or.inl (artin_galois_eq_lem_1364.mpr hg)
    · right
      rw [g1]
      nlinarith
  · have h1 : f ∉ P.R := fun h => hf ((L.val_fld_892 k₀ F₀ P f).mp h)
    have h2 : ∀ᶠ i in U, Φ i f ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h1 ((hT f).mpr h)
    filter_upwards [h2, hL.const.mvpoly_poly_eq_lem_20] with i g1 g2
    rw [tensor_liouville_eq_zero_lem_58 L P hf, g2]
    exact tensor_liouville_eq_zero_lem_58 L (Q i) fun h => g1 ((L.val_fld_892 k (F i) (Q i) _).mpr h)

end IsTendstoCoeffEventuallyPred

end TensorLiouvilleLimitNs

open TensorLiouvilleLimitNs in
theorem tensor_liouville_eq_lem_950 : IsMatrixLinearEqPred1900 := by
  intro L I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL Q
  refine ⟨tensor_liouville_prop_lem_188 U hL Q, fun P hT f => ?_⟩
  filter_upwards [tensor_liouville_eventually_lem_56 U L hL hT, card_eq_lem_2 U L hL hT f, matrix_linear_eq_lem_226 U L hL hT f] with i h1 h2 h3
  exact ⟨h1, h2, h3⟩

end Arithmetic2.Parshin.CoreArithmeticNs48
