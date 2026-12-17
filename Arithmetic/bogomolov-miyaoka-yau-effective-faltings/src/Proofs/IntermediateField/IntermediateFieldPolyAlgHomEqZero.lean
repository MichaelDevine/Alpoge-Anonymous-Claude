import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

section AuxNs4317

variable {k E : Type} [Field k] [Field E] [Algebra k E] [AuxNs699 k E]

private theorem eq_zero_of_sum_lem_9 {α : Type} (D : α →₀ ℤ)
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

private theorem lt_of_alg_hom_lem_23 (hC : AuxNs2638) {t : E} (ht : ∀ c : k, t⁻¹ ≠ algebraMap k E c)
    (hgen : k⟮t⁻¹⟯ = ⊤) : ∃ P : aux_sym_9762 k E, P.aux_sym_61 t = 1 ∧ ∀ Q : aux_sym_9762 k E, 0 < Q.aux_sym_61 t → Q = P := by
  have aux_sym_9449 : t ≠ 0 := by
    intro h
    apply ht 0
    simp [h]
  obtain ⟨_, aux_sym_8921⟩ := hC.aux_sym_5160 k E t⁻¹ ht
  rw [hgen, IntermediateField.finrank_top, Nat.cast_one] at aux_sym_8921
  obtain ⟨P, hP, hQ⟩ := eq_zero_of_sum_lem_9 _ aux_sym_8921
  have aux_sym_1515 : ∀ Q : aux_sym_9762 k E, AuxNs6291.aux_decl_448 k t⁻¹ Q = -Q.aux_sym_61 t := fun Q => by
    rw [aux_sym_5167.AuxNs6291.aux_sym_171 hC.fld_2726 (inv_ne_zero aux_sym_9449), Q.aux_eq_lem_15486 hC.aux_sym_7194 aux_sym_9449]
  refine ⟨P, ?_, fun Q h_step_17208 => ?_⟩
  · rw [aux_sym_1515, neg_neg] at hP
    omega
  · by_contra aux_sym_8036
    have := hQ Q aux_sym_8036
    rw [aux_sym_1515, neg_neg] at this
    omega

private theorem aux_iff_lem_568 (hC : AuxNs2638) (P : aux_sym_9762 k E) {y : E} (hy : y ≠ 0) :
    0 < P.aux_sym_61 y ↔ y ∈ P.R ∧ y⁻¹ ∉ P.R := by
  rw [hC.aux_sym_1768 k E P, hC.aux_sym_1768 k E P, P.aux_iff_lem_967 hy, P.aux_iff_lem_967 (inv_ne_zero hy),
    P.aux_eq_lem_15486 hC.aux_sym_7194 hy]
  omega

omit [AuxNs699 k E] in
private theorem aeval_mem_of_poly_lem_4 (P : aux_sym_9762 k E) {g : E} (hg : g ∈ P.R) (r : k[X]) :
    aeval g r ∈ P.R := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (P.alg_hom_fld_13 a) (pow_mem hg n)

private theorem aeval_eq_of_poly_alg_hom_lem_7 (hC : AuxNs2638) (P : aux_sym_9762 k E) {g : E} {c : k}
    (hg : P.aux_sym_61 (g - algebraMap k E c) = 1) {r : k[X]} (hr : aeval g r ≠ 0) :
    P.aux_sym_61 (aeval g r) = r.rootMultiplicity c := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  obtain ⟨s, hs, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr0 c
  have h_step_45141 : g - algebraMap k E c ≠ 0 := by
    intro h
    rw [h, aux_sym_9762.aux_sym_210] at hg
    exact zero_ne_one hg
  have aux_sym_398 : s.eval c ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  obtain ⟨u, hu⟩ := X_sub_C_dvd_sub_C_eval (p := s) (a := c)
  have h_step_52882 : g ∈ P.R := by
    have h1 : g - algebraMap k E c ∈ P.R := (hC.aux_sym_1768 k E P _).2 (Or.inr (by rw [hg]; norm_num))
    simpa using add_mem h1 (P.alg_hom_fld_13 c)
  have hsplit : aeval g s = algebraMap k E (s.eval c) + (g - algebraMap k E c) * aeval g u := by
    have := congrArg (aeval g) hu
    simp only [map_sub, aeval_C, map_mul, aeval_X] at this
    rw [← this]
    ring
  have h_step_20985 : aeval g r = (g - algebraMap k E c) ^ r.rootMultiplicity c * aeval g s := by
    conv_lhs => rw [hs]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  have hs0 : aeval g s ≠ 0 := by
    intro h
    apply hr
    rw [h_step_20985, h, mul_zero]
  have h_step_4388 : P.aux_sym_61 (aeval g s) = 0 := by
    have hy : P.aux_decl_218 1 ((g - algebraMap k E c) * aeval g u) := by
      have := P.aux_sym_1014 hC.aux_sym_7194 (Or.inr hg.ge : P.aux_decl_218 1 (g - algebraMap k E c))
        ((hC.aux_sym_1768 k E P _).1 (aeval_mem_of_poly_lem_4 P h_step_52882 u))
      simpa using this
    have h0 : P.aux_decl_218 0 (aeval g s) := by
      rw [hsplit]
      exact hC.aux_sym_3120 k E P 0 _ _ (P.aux_sym_1816 hC.fld_124 _) (P.aux_lem_27824 (by norm_num) hy)
    rw [P.aux_iff_lem_967 hs0] at h0
    by_contra aux_sym_8036
    have h1 : P.aux_decl_218 1 (aeval g s) := (P.aux_iff_lem_967 hs0).2 (by omega)
    have h2 := P.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 h1 hy
    rw [hsplit, add_sub_cancel_right] at h2
    exact aux_sym_398 (P.eq_zero_of_alg_hom_lem_28 hC.fld_124 h2)
  rw [h_step_20985, hC.aux_sym_7194 k E P _ _ (pow_ne_zero _ h_step_45141) hs0, P.aux_lem_108 hC.aux_sym_7194 h_step_45141, hg, h_step_4388]
  ring

private theorem alg_hom_iff_lem_48 (hC : AuxNs2638) {f : E} (c : k) (x : aux_sym_9762 k E)
    (hfc : f - algebraMap k E c ≠ 0) :
    (x.aux_decl_218 0 f ∧ x.val f = c) ↔ 0 < x.aux_sym_61 (f - algebraMap k E c) := by
  constructor
  · rintro ⟨h0, rfl⟩
    have := x.aux_sym_1310 hC.aux_sym_7926 h0
    rw [x.aux_iff_lem_967 hfc] at this
    omega
  · intro h
    have h1 : x.aux_decl_218 1 (f - algebraMap k E c) := Or.inr (by omega)
    refine ⟨?_, x.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 h1⟩
    have := hC.aux_sym_3120 k E x 0 _ _ (x.aux_lem_27824 (by norm_num) h1) (x.aux_sym_1816 hC.fld_124 c)
    simpa using this

omit [AuxNs699 k E] in
private theorem aux_eq_lem_14002 (f : E) : k⟮AdjoinSimple.gen k f⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h := IntermediateField.adjoin_map k {AdjoinSimple.gen k f} (k⟮f⟯).val
  have aux_sym_6589 : (k⟮f⟯).val (AdjoinSimple.gen k f) = f := AdjoinSimple.coe_gen k f
  rw [Set.image_singleton, aux_sym_6589] at h
  have hx : (x : E) ∈ IntermediateField.map (k⟮f⟯).val k⟮AdjoinSimple.gen k f⟯ := by
    rw [h]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  rwa [show y = x from Subtype.ext hyx] at hy

end AuxNs4317

theorem aux_lem_15560 : auxDef_3473 := by
  intro hC k F _ _ _ _ f a p q hf ha hq hpq
  have aux_sym_6778 : Transcendental k f := of_alg_hom_lem_203 hf
  have hbot : k⟮f⟯ ≠ ⊥ := by
    intro h
    rw [adjoin_simple_eq_bot_iff, IntermediateField.mem_bot] at h
    obtain ⟨c, hc⟩ := h
    exact hf c hc.symm
  obtain ⟨hKc, hfin⟩ := hC.fld_1821 k F k⟮f⟯ hbot
  have := hKc
  have := hfin
  set g := AdjoinSimple.gen k f with h_step_39327
  have hgf : algebraMap k⟮f⟯ F g = f := AdjoinSimple.algebraMap_gen k f
  have aux_sym_5060 : ∀ r : k[X], algebraMap k⟮f⟯ F (aeval g r) = aeval f r := fun r => by
    rw [← aeval_algebraMap_apply, hgf]
  have h_step_20985 : ∀ r : k[X], r ≠ 0 → aeval g r ≠ 0 := fun r hr h =>
    aux_sym_6778 ⟨r, hr, by rw [← aux_sym_5060, h, map_zero]⟩
  set N := Algebra.norm k⟮f⟯ a with h_step_11421
  have aux_sym_6804 : N ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hK : N * aeval g q = aeval g p := by
    apply (algebraMap k⟮f⟯ F).injective
    rw [map_mul, aux_sym_5060, aux_sym_5060]
    exact hpq
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hK
    exact mul_ne_zero aux_sym_6804 (h_step_20985 q hq) hK
  refine ⟨hp, fun c => ?_⟩
  set t : k⟮f⟯ := g - algebraMap k k⟮f⟯ c with h_step_26333
  have htF : algebraMap k⟮f⟯ F t = f - algebraMap k F c := by
    rw [h_step_26333, map_sub, hgf, ← IsScalarTower.algebraMap_apply]
  have aux_sym_9449 : t ≠ 0 := by
    intro h
    apply hf c
    have := congrArg (algebraMap k⟮f⟯ F) h
    rw [htF, map_zero] at this
    exact sub_eq_zero.1 this
  have h_step_7440 : ∀ e : k, t⁻¹ ≠ algebraMap k k⟮f⟯ e := by
    intro e he
    apply hf (e⁻¹ + c)
    have h1 : t = algebraMap k k⟮f⟯ e⁻¹ := by rw [map_inv₀, ← he, inv_inv]
    have := congrArg (algebraMap k⟮f⟯ F) h1
    rw [htF, ← IsScalarTower.algebraMap_apply] at this
    rw [map_add, ← this]
    ring
  have hgen : k⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← aux_eq_lem_14002 f, adjoin_simple_le_iff]
    have hg' : AdjoinSimple.gen k f = (t⁻¹)⁻¹ + algebraMap k k⟮f⟯ c := by
      rw [inv_inv, h_step_26333, sub_add_cancel]
    rw [hg']
    exact add_mem (inv_mem (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ c)
  obtain ⟨P, hP1, h_step_32599⟩ := lt_of_alg_hom_lem_23 hC h_step_7440 hgen
  have hfc : f - algebraMap k F c ≠ 0 := by
    rw [← htF]
    exact (_root_.map_ne_zero _).2 aux_sym_9449
  have h_step_28198 : ∀ x : aux_sym_9762 k F, (x.aux_decl_218 0 f ∧ x.val f = c) ↔ x.aux_sym_277 k⟮f⟯ = P := by
    intro x
    rw [alg_hom_iff_lem_48 hC c x hfc, aux_iff_lem_568 hC x hfc, ← htF, ← map_inv₀]
    have hiff : 0 < (x.aux_sym_277 k⟮f⟯).aux_sym_61 t ↔ x.aux_sym_277 k⟮f⟯ = P :=
      ⟨h_step_32599 _, fun h => by rw [h, hP1]; norm_num⟩
    rw [← hiff, aux_iff_lem_568 hC _ aux_sym_9449]
    exact Iff.rfl
  obtain ⟨S, hS, h_step_44574⟩ := hC.fld_606 k k⟮f⟯ F P a ha
  have hsum :=
    sum_eq_of_finset_lem_29 (fun x : aux_sym_9762 k F => x.aux_decl_218 0 f ∧ x.val f = c) (fun x => x.aux_sym_61 a) S
      (fun x hx _ => (hS x).1 ((h_step_28198 x).1 hx))
  have h_step_5932 : ∑ x ∈ S with (x.aux_decl_218 0 f ∧ x.val f = c), x.aux_sym_61 a = ∑ Q ∈ S, Q.aux_sym_61 a :=
    Finset.sum_filter_of_ne fun x hx _ => (h_step_28198 x).2 ((hS x).2 hx)
  rw [hsum]
  refine (?_ : _ = ∑ Q ∈ S, Q.aux_sym_61 a).trans ?_
  · convert h_step_5932 using 2
    ext x
    simp only [Finset.mem_filter]
  rw [← h_step_44574, ← h_step_11421]
  have h_step_26073 : P.aux_sym_61 (g - algebraMap k k⟮f⟯ c) = 1 := hP1
  have h1 := hC.aux_sym_7194 k k⟮f⟯ P N (aeval g q) aux_sym_6804 (h_step_20985 q hq)
  rw [hK, aeval_eq_of_poly_alg_hom_lem_7 hC P h_step_26073 (h_step_20985 p hp), aeval_eq_of_poly_alg_hom_lem_7 hC P h_step_26073 (h_step_20985 q hq)] at h1
  omega

end aux_sym_5167.AuxNs6291.AuxNs6813
