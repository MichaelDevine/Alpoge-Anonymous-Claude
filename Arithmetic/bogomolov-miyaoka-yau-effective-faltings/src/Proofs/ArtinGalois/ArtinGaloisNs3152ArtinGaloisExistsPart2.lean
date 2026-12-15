import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

section ArtinGaloisNs1996

variable {k E : Type} [Field k] [Field E] [Algebra k E] [MatrixLinearNs232 k E]

private theorem artin_galois_exists_lem_270 {α : Type} (D : α →₀ ℤ)
    (h : (D.sum fun _ n => max 0 (-n)) = 1) :
    ∃ P, max 0 (-D P) = 1 ∧ ∀ Q, Q ≠ P → max 0 (-D Q) = 0 := by
  unfold Finsupp.sum at h
  have hnn : ∀ x, 0 ≤ max 0 (-D x) := fun x => le_max_left _ _
  obtain ⟨P, hP, hP0⟩ : ∃ P ∈ D.support, max 0 (-D P) ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at h
    exact zero_ne_one h
  have hle : max 0 (-D P) ≤ 1 := h ▸ Finset.single_le_sum (fun x _ => hnn x) hP
  refine ⟨P, le_antisymm hle (by have := hnn P; omega), fun Q hQ => ?_⟩
  by_cases hQs : Q ∈ D.support
  · have hsub : ({Q, P} : Finset α) ⊆ D.support := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hnn x)
    rw [Finset.sum_pair hQ, h] at h2
    have := hnn Q
    have := hnn P
    omega
  · rw [Finsupp.notMem_support_iff.1 hQs]
    simp

private theorem artin_galois_lt_lem_558 (hC : LinearRecurrenceNs64) {t : E} (ht : ∀ c : k, t⁻¹ ≠ algebraMap k E c)
    (hgen : k⟮t⁻¹⟯ = ⊤) : ∃ P : Place k E, P.nat_deg_exists_lem t = 1 ∧ ∀ Q : Place k E, 0 < Q.nat_deg_exists_lem t → Q = P := by
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    intro h
    apply ht 0
    simp [h]
  obtain ⟨_, IsPolyCoeffNatDegLePred6⟩ := hC.artinGaloisDef_748 k E t⁻¹ ht
  rw [hgen, IntermediateField.finrank_top, Nat.cast_one] at IsPolyCoeffNatDegLePred6
  obtain ⟨P, hP, hQ⟩ := artin_galois_exists_lem_270 _ IsPolyCoeffNatDegLePred6
  have zmodDef_48 : ∀ Q : Place k E, CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k t⁻¹ Q = -Q.nat_deg_exists_lem t := fun Q => by
    rw [Arithmetic2.CoreArithmeticNs3662.supp_eq_lem hC.val_fld_6160 (inv_ne_zero matrix_linear_exists_lem_1318), Q.artin_galois_eq_lem_9850 hC.val_eq_lem_308 matrix_linear_exists_lem_1318]
  refine ⟨P, ?_, fun Q h_ne_zero_hyp_604 => ?_⟩
  · rw [zmodDef_48, neg_neg] at hP
    omega
  · by_contra coeff_ne_zero_of_val_lem
    have := hQ Q coeff_ne_zero_of_val_lem
    rw [zmodDef_48, neg_neg] at this
    omega

private theorem artin_galois_iff_lem_184 (hC : LinearRecurrenceNs64) (P : Place k E) {y : E} (hy : y ≠ 0) :
    0 < P.nat_deg_exists_lem y ↔ y ∈ P.R ∧ y⁻¹ ∉ P.R := by
  rw [hC.val_fld_892 k E P, hC.val_fld_892 k E P, P.matrix_linear_iff_lem_570 hy, P.matrix_linear_iff_lem_570 (inv_ne_zero hy),
    P.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hy]
  omega

omit [MatrixLinearNs232 k E] in
private theorem artin_galois_mem_lem_244 (P : Place k E) {g : E} (hg : g ∈ P.R) (r : k[X]) :
    aeval g r ∈ P.R := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (P.prop_fld_770 a) (pow_mem hg n)

private theorem artin_galois_eq_lem_2790 (hC : LinearRecurrenceNs64) (P : Place k E) {g : E} {c : k}
    (hg : P.nat_deg_exists_lem (g - algebraMap k E c) = 1) {r : k[X]} (hr : aeval g r ≠ 0) :
    P.nat_deg_exists_lem (aeval g r) = r.rootMultiplicity c := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  obtain ⟨s, hs, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr0 c
  have h_cont_hyp_224 : g - algebraMap k E c ≠ 0 := by
    intro h
    rw [h, Place.artin_galois_eq_zero_lem_4] at hg
    exact zero_ne_one hg
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : s.eval c ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  obtain ⟨u, hu⟩ := X_sub_C_dvd_sub_C_eval (p := s) (a := c)
  have h_eq_hyp_9244 : g ∈ P.R := by
    have h1 : g - algebraMap k E c ∈ P.R := (hC.val_fld_892 k E P _).2 (Or.inr (by rw [hg]; norm_num))
    simpa using add_mem h1 (P.prop_fld_770 c)
  have hsplit : aeval g s = algebraMap k E (s.eval c) + (g - algebraMap k E c) * aeval g u := by
    have := congrArg (aeval g) hu
    simp only [map_sub, aeval_C, map_mul, aeval_X] at this
    rw [← this]
    ring
  have h_step_hyp_23690 : aeval g r = (g - algebraMap k E c) ^ r.rootMultiplicity c * aeval g s := by
    conv_lhs => rw [hs]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  have hs0 : aeval g s ≠ 0 := by
    intro h
    apply hr
    rw [h_step_hyp_23690, h, mul_zero]
  have h_step_hyp_4978 : P.nat_deg_exists_lem (aeval g s) = 0 := by
    have hy : P.suppSumProdDef 1 ((g - algebraMap k E c) * aeval g u) := by
      have := P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (Or.inr hg.ge : P.suppSumProdDef 1 (g - algebraMap k E c))
        ((hC.val_fld_892 k E P _).1 (artin_galois_mem_lem_244 P h_eq_hyp_9244 u))
      simpa using this
    have h0 : P.suppSumProdDef 0 (aeval g s) := by
      rw [hsplit]
      exact hC.artinGaloisDef_482 k E P 0 _ _ (P.artin_galois_eq_lem_1500 hC.val_fld_270 _) (P.sum_mem_lem_1812 (by norm_num) hy)
    rw [P.matrix_linear_iff_lem_570 hs0] at h0
    by_contra coeff_ne_zero_of_val_lem
    have h1 : P.suppSumProdDef 1 (aeval g s) := (P.matrix_linear_iff_lem_570 hs0).2 (by omega)
    have h2 := P.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 h1 hy
    rw [hsplit, add_sub_cancel_right] at h2
    exact matrix_linear_eq_of_mvpoly_poly_lem_12 (P.abs_eq_zero_lem_240 hC.val_fld_270 h2)
  rw [h_step_hyp_23690, hC.val_eq_lem_308 k E P _ _ (pow_ne_zero _ h_cont_hyp_224) hs0, P.artin_galois_eq_lem_18 hC.val_eq_lem_308 h_cont_hyp_224, hg, h_step_hyp_4978]
  ring

private theorem artin_galois_iff_lem_600 (hC : LinearRecurrenceNs64) {f : E} (c : k) (x : Place k E)
    (hfc : f - algebraMap k E c ≠ 0) :
    (x.suppSumProdDef 0 f ∧ x.val f = c) ↔ 0 < x.nat_deg_exists_lem (f - algebraMap k E c) := by
  constructor
  · rintro ⟨h0, rfl⟩
    have := x.matrix_linear_prop_lem_254 hC.val_fld_4816 h0
    rw [x.matrix_linear_iff_lem_570 hfc] at this
    omega
  · intro h
    have h1 : x.suppSumProdDef 1 (f - algebraMap k E c) := Or.inr (by omega)
    refine ⟨?_, x.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 h1⟩
    have := hC.artinGaloisDef_482 k E x 0 _ _ (x.sum_mem_lem_1812 (by norm_num) h1) (x.artin_galois_eq_lem_1500 hC.val_fld_270 c)
    simpa using this

omit [MatrixLinearNs232 k E] in
private theorem artin_galois_eq_lem_8898 (f : E) : k⟮AdjoinSimple.gen k f⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h := IntermediateField.adjoin_map k {AdjoinSimple.gen k f} (k⟮f⟯).val
  have core_arithmetic_eq_lem_15176 : (k⟮f⟯).val (AdjoinSimple.gen k f) = f := AdjoinSimple.coe_gen k f
  rw [Set.image_singleton, core_arithmetic_eq_lem_15176] at h
  have hx : (x : E) ∈ IntermediateField.map (k⟮f⟯).val k⟮AdjoinSimple.gen k f⟯ := by
    rw [h]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  rwa [show y = x from Subtype.ext hyx] at hy

end ArtinGaloisNs1996

theorem artin_galois_eq_lem_4790 : IsArtinGaloisEqPred568 := by
  intro hC k F _ _ _ _ f a p q hf ha hq hpq
  have matrix_linear_mem_lem_1702 : Transcendental k f := core_arithmetic_eq_lem_23400 hf
  have hbot : k⟮f⟯ ≠ ⊥ := by
    intro h
    rw [adjoin_simple_eq_bot_iff, IntermediateField.mem_bot] at h
    obtain ⟨c, hc⟩ := h
    exact hf c hc.symm
  obtain ⟨hKc, hfin⟩ := hC.val_fld_4124 k F k⟮f⟯ hbot
  have := hKc
  have := hfin
  set g := AdjoinSimple.gen k f with h_step_hyp_44526
  have hgf : algebraMap k⟮f⟯ F g = f := AdjoinSimple.algebraMap_gen k f
  have mvpoly_poly_coeff_eq_lem_106 : ∀ r : k[X], algebraMap k⟮f⟯ F (aeval g r) = aeval f r := fun r => by
    rw [← aeval_algebraMap_apply, hgf]
  have h_step_hyp_23690 : ∀ r : k[X], r ≠ 0 → aeval g r ≠ 0 := fun r hr h =>
    matrix_linear_mem_lem_1702 ⟨r, hr, by rw [← mvpoly_poly_coeff_eq_lem_106, h, map_zero]⟩
  set N := Algebra.norm k⟮f⟯ a with h_step_hyp_12946
  have val_fld_4070 : N ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hK : N * aeval g q = aeval g p := by
    apply (algebraMap k⟮f⟯ F).injective
    rw [map_mul, mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106]
    exact hpq
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hK
    exact mul_ne_zero val_fld_4070 (h_step_hyp_23690 q hq) hK
  refine ⟨hp, fun c => ?_⟩
  set t : k⟮f⟯ := g - algebraMap k k⟮f⟯ c with h_step_hyp_29808
  have htF : algebraMap k⟮f⟯ F t = f - algebraMap k F c := by
    rw [h_step_hyp_29808, map_sub, hgf, ← IsScalarTower.algebraMap_apply]
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    intro h
    apply hf c
    have := congrArg (algebraMap k⟮f⟯ F) h
    rw [htF, map_zero] at this
    exact sub_eq_zero.1 this
  have h_step_hyp_8450 : ∀ e : k, t⁻¹ ≠ algebraMap k k⟮f⟯ e := by
    intro e he
    apply hf (e⁻¹ + c)
    have h1 : t = algebraMap k k⟮f⟯ e⁻¹ := by rw [map_inv₀, ← he, inv_inv]
    have := congrArg (algebraMap k⟮f⟯ F) h1
    rw [htF, ← IsScalarTower.algebraMap_apply] at this
    rw [map_add, ← this]
    ring
  have hgen : k⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← artin_galois_eq_lem_8898 f, adjoin_simple_le_iff]
    have hg' : AdjoinSimple.gen k f = (t⁻¹)⁻¹ + algebraMap k k⟮f⟯ c := by
      rw [inv_inv, h_step_hyp_29808, sub_add_cancel]
    rw [hg']
    exact add_mem (inv_mem (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ c)
  obtain ⟨P, hP1, h_val_hyp_196⟩ := artin_galois_lt_lem_558 hC h_step_hyp_8450 hgen
  have hfc : f - algebraMap k F c ≠ 0 := by
    rw [← htF]
    exact (_root_.map_ne_zero _).2 matrix_linear_exists_lem_1318
  have h_diff_on_diff_eventually_hyp : ∀ x : Place k F, (x.suppSumProdDef 0 f ∧ x.val f = c) ↔ x.IsPolynomialRingsLePred k⟮f⟯ = P := by
    intro x
    rw [artin_galois_iff_lem_600 hC c x hfc, artin_galois_iff_lem_184 hC x hfc, ← htF, ← map_inv₀]
    have hiff : 0 < (x.IsPolynomialRingsLePred k⟮f⟯).nat_deg_exists_lem t ↔ x.IsPolynomialRingsLePred k⟮f⟯ = P :=
      ⟨h_val_hyp_196 _, fun h => by rw [h, hP1]; norm_num⟩
    rw [← hiff, artin_galois_iff_lem_184 hC _ matrix_linear_exists_lem_1318]
    exact Iff.rfl
  obtain ⟨S, hS, h_le_hyp_12420⟩ := hC.val_fld_1322 k k⟮f⟯ F P a ha
  have hsum :=
    sum_mem_lem_402 (fun x : Place k F => x.suppSumProdDef 0 f ∧ x.val f = c) (fun x => x.nat_deg_exists_lem a) S
      (fun x hx _ => (hS x).1 ((h_diff_on_diff_eventually_hyp x).1 hx))
  have h_eq_hyp_1016 : ∑ x ∈ S with (x.suppSumProdDef 0 f ∧ x.val f = c), x.nat_deg_exists_lem a = ∑ Q ∈ S, Q.nat_deg_exists_lem a :=
    Finset.sum_filter_of_ne fun x hx _ => (h_diff_on_diff_eventually_hyp x).2 ((hS x).2 hx)
  rw [hsum]
  refine (?_ : _ = ∑ Q ∈ S, Q.nat_deg_exists_lem a).trans ?_
  · convert h_eq_hyp_1016 using 2
    ext x
    simp only [Finset.mem_filter]
  rw [← h_le_hyp_12420, ← h_step_hyp_12946]
  have h_step_hyp_29500 : P.nat_deg_exists_lem (g - algebraMap k k⟮f⟯ c) = 1 := hP1
  have h1 := hC.val_eq_lem_308 k k⟮f⟯ P N (aeval g q) val_fld_4070 (h_step_hyp_23690 q hq)
  rw [hK, artin_galois_eq_lem_2790 hC P h_step_hyp_29500 (h_step_hyp_23690 p hp), artin_galois_eq_lem_2790 hC P h_step_hyp_29500 (h_step_hyp_23690 q hq)] at h1
  omega

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
