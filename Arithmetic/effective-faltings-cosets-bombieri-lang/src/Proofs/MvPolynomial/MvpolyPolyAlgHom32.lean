module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLt2
public import Proofs.MvPolynomial.MvpolyAlgHomFinset14

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs6077.MvpolyAlgHomNs10

namespace AuxNs3505

variable {K τ : Type} [Field K]

def aux_sym_9076 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ H).map (aeval y).toRingHom

theorem aeval_eval_eq_of_mvpoly_lem_18 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) (a : K) :
    (aux_sym_9076 y H).eval a = aeval (fun o : Option τ => o.elim a y) H := by
  induction H using MvPolynomial.induction_on with
  | C n => simp [aux_sym_9076, optionEquivLeft_C]
  | add p q hp hq =>
    simp only [aux_sym_9076, map_add, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p o hp =>
    simp only [aux_sym_9076, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem ne_zero_of_mvpoly_option_lem_5 [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial (Option τ) ℤ}
    (hH : H ≠ 0) : aux_sym_9076 y H ≠ 0 := by
  have h0 : optionEquivLeft ℤ τ H ≠ 0 := fun h =>
    hH ((optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ τ H).coeff k ≠ 0 := by
    by_contra h
    push_neg at h
    exact h0 (Polynomial.ext fun k => by rw [h k, Polynomial.coeff_zero])
  intro hs
  apply hk
  have h1 : aeval y ((optionEquivLeft ℤ τ H).coeff k) = 0 := by
    have := congrArg (fun p => Polynomial.coeff p k) hs
    simpa [aux_sym_9076, Polynomial.coeff_map] using this
  rw [← aeval_map_algebraMap ℚ] at h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hy.eq_zero_of_aeval_eq_zero _ h1, map_zero])

open Classical in
def finsetOptionIUnionDef [Fintype τ] (y : τ → K) (g : ℕ) : Finset K :=
  ((mvpolyFinsetSumDef_17 (Option τ) g).filter fun H => H ≠ 0 ∧ aux_sym_388 g H).biUnion fun H => (aux_sym_9076 y H).roots.toFinset

theorem aux_mem_lem_121 [CharZero K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {a : K}
    (ha : aux_sym_9536 g y a) : a ∈ finsetOptionIUnionDef y g := by
  classical
  obtain ⟨H, h_step_8519, h_step_53716, h_step_35348⟩ := ha
  unfold finsetOptionIUnionDef
  refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨mem_of_mvpoly_lem_4 h_step_53716, h_step_8519, h_step_53716⟩, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (ne_zero_of_mvpoly_option_lem_5 hy h_step_8519), Polynomial.IsRoot, aeval_eval_eq_of_mvpoly_lem_18]
  exact h_step_35348

theorem aux_lem_23744 [Fintype τ] {y : τ → K} {g : ℕ} {a : K} (ha : a ∈ finsetOptionIUnionDef y g) : aux_sym_9536 g y a := by
  classical
  unfold finsetOptionIUnionDef at ha
  obtain ⟨H, hH, ha⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨-, h_step_8519, h_step_53716⟩ := Finset.mem_filter.1 hH
  rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot, aeval_eval_eq_of_mvpoly_lem_18] at ha
  exact ⟨H, h_step_8519, h_step_53716, ha.2⟩

theorem card_le_lem_100 [Fintype τ] (y : τ → K) (g : ℕ) :
    (finsetOptionIUnionDef y g).card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
  classical
  unfold finsetOptionIUnionDef
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ H ∈ (mvpolyFinsetSumDef_17 (Option τ) g).filter (fun H => H ≠ 0 ∧ aux_sym_388 g H), (aux_sym_9076 y H).roots.toFinset.card
      ≤ ∑ _H ∈ (mvpolyFinsetSumDef_17 (Option τ) g).filter (fun H => H ≠ 0 ∧ aux_sym_388 g H), g := by
        refine Finset.sum_le_sum fun H hH => ?_
        have h_step_53716 := (Finset.mem_filter.1 hH).2.2
        refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
        refine Polynomial.natDegree_map_le.trans ?_
        rw [natDegree_optionEquivLeft]
        exact (degreeOf_le_totalDegree H none).trans h_step_53716.1
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
        rw [Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
        simpa using card_le_lem_266 (σ := Option τ) (e := g)

end AuxNs3505

open AuxNs3505 AuxNs1261 in
theorem aux_lem_6257 : AuxNs3505 := by
  classical
  intro G G' aux_sym_5952 hT E g ι _ w hw hgen
  have hG := aux_sym_5952.1
  have h_step_53332 : AuxNs32.AuxNs263 G := hT.1
  have two_le : ∀ x, 2 * x + 2 ≤ G x := fun x => by
    have h1 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 x
    nlinarith
  set S := finsetOptionIUnionDef E.y g with hS
  set 𝒢 := S ∪ S.image (fun x : E.K => x⁻¹) with h𝒢
  have hgm : g ≤ G^[5] g := (Nat.le_add_right g 5).trans (aux_le_lem_9459 hG g 5)
  have h_step_40784 : G g ≤ G^[5] g := by simpa using aux_le_lem_5421 hG g (show 1 ≤ 5 by norm_num)
  have hcard : 𝒢.card ≤ G^[5] g := by
    have h1 : S.card ≤ G^[4] g := by
      refine (card_le_lem_100 E.y g).trans ((aux_le_lem_514 hG g _).trans ?_)
      rw [show G^[4] g = G^[3] (G g) from Function.iterate_succ_apply G 3 g]
      refine (hG.1.iterate 3) ?_
      have := hw.1
      have := two_le g
      omega
    have h2 : 2 * G^[4] g ≤ G^[5] g := by
      have := two_le (G^[4] g)
      rw [show G^[5] g = G (G^[4] g) from Function.iterate_succ_apply' G 4 g]
      omega
    calc 𝒢.card ≤ S.card + (S.image fun x : E.K => x⁻¹).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ G^[5] g := by omega
  have h_step_44751 : ∀ x ∈ 𝒢, aux_sym_9536 (G^[5] g) E.y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact aux_sym_10705 (aux_lem_23744 hx) hgm
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have aux_sym_8854 := aux_lem_23744 ha
      exact aux_sym_10705 (h_step_53332.1 E g a a aux_sym_8854 aux_sym_8854).2.2.2.1 h_step_40784
  have h_step_31256 : E.AuxStruct302 (G^[5] g) w := ⟨hw.1.trans hgm, hw.2.1.trans hgm, fun l => aux_sym_10705 (hw.2.2 l) hgm⟩
  obtain ⟨h, h_step_28942, aux_sym_8602, aux_sym_2202⟩ := hT.2.2.1 E (G^[5] g) ι w 𝒢 h_step_31256 hgen ⟨hcard, h_step_44751⟩
  have aux_sym_9153 : G (G^[5] g) ≤ G' g := by
    have := aux_le_lem_10398 aux_sym_5952 g (n := 6) (by norm_num)
    rwa [Function.iterate_succ_apply'] at this
  refine ⟨h, aux_sym_6714 h_step_28942 aux_sym_9153, aux_sym_8602, fun F _ w' hs hw' => ?_⟩
  obtain ⟨z, h_step_50332, hzw⟩ := aux_sym_2202 F w' hs hw'
  refine ⟨z, fun a ha => ?_, fun l => (hzw l).2⟩
  have haS : a ∈ S := aux_mem_lem_121 E.indep ha
  have h_step_43564 : a ∈ z.A := h_step_50332 a (Finset.mem_union_left _ haS)
  refine ⟨h_step_43564, fun h0 aux_sym_6589 => ?_⟩
  have h_step_2835 : a⁻¹ ∈ z.A := h_step_50332 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ haS))
  have hφ : z.φ ⟨a, h_step_43564⟩ * z.φ ⟨a⁻¹, h_step_2835⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have hva : z.val a = z.φ ⟨a, h_step_43564⟩ := by simp [aux_sym_5167.V.AuxStruct13.val, h_step_43564]
  rw [hva] at aux_sym_6589
  rw [aux_sym_6589, zero_mul] at hφ
  exact zero_ne_one hφ

end AuxNs3019.AuxNs3294
