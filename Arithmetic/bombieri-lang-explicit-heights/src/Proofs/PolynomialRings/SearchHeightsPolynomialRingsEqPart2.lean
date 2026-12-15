import Proofs.PolynomialRings.SearchHeightsPolynomialRingsEq

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial V.SchemeSetting Encodable PolynomialRingsComputabilityNs

namespace PolynomialRingsNs2246

variable {α β : Type} [Primcodable α] [Primcodable β] (D : ComputableStruct8)
include D

theorem polynomial_rings_eq_lem_332 (val_fld_4704 : IsMvpolyPolyDerivIffPred) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : LinearRecurrenceNs8 φ) (hψ : LinearRecurrenceNs8 ψ) :
    SchemesCurvesNs14 fun a x => φ a x = ψ a x := by
  have h2 := linear_recurrence_eq_lem_540 D hφ hψ
  refine ⟨polynomial_rings_prop_lem_1352 (matrix_linear_prop_of_matrix_lem D h2 (l := fun _ => [true, false]) (Computable.const _)
      (linear_recurrence_eq_zero_of_mvpoly_poly_lem_2 D val_fld_4704 (X 3 - X 1))) fun a x => ?_,
    polynomial_rings_prop_lem_1352 (matrix_linear_prop_of_matrix_lem D h2 (l := fun _ => [true, false]) (Computable.const _)
      (linear_recurrence_eq_zero_of_mvpoly_poly_lem_4 D val_fld_4704 (X 3 - X 1))) fun a x => ?_⟩
  · simp only [map_sub, aeval_X, linear_recurrence_eq_lem_694, zmod_exists_lem_20, sub_eq_zero]
    exact convex_measure_exists_of_zmod_lem_4 (G := fun u v => u = v)
  · simp only [map_sub, aeval_X, linear_recurrence_eq_lem_694, zmod_exists_lem_20, sub_eq_zero]
    exact convex_measure_exists_of_zmod_lem_4 (G := fun u v => ¬ u = v)

omit D in
theorem polynomial_rings_eq_lem_250 {R : α → (ℕ → ℂ) → Prop} (hR : SchemesCurvesNs14 R) : SchemesCurvesNs14 fun a x => ¬ R a x :=
  ⟨hR.2, polynomial_rings_prop_lem_1352 hR.1 fun _ _ => not_not.symm⟩

theorem polynomial_rings_eq_lem_1620 {R S : α → (ℕ → ℂ) → Prop} (hR : SchemesCurvesNs14 R) (hS : SchemesCurvesNs14 S) :
    SchemesCurvesNs14 fun a x => R a x ∧ S a x :=
  ⟨D.and hR.1 hS.1, polynomial_rings_prop_lem_1352 (D.or hR.2 hS.2) fun _ _ => not_and_or.symm⟩

theorem polynomial_rings_eq_lem_5936 {R S : α → (ℕ → ℂ) → Prop} (hR : SchemesCurvesNs14 R) (hS : SchemesCurvesNs14 S) :
    SchemesCurvesNs14 fun a x => R a x ∨ S a x :=
  ⟨D.or hR.1 hS.1, polynomial_rings_prop_lem_1352 (D.and hR.2 hS.2) fun _ _ => not_or.symm⟩

theorem polynomial_rings_exists_of_computable_lem {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : SchemesCurvesNs14 R) (hl : Computable l) :
    (SchemesCurvesNs14 fun a x => ∀ b ∈ l a, R (a, b) x) ∧ SchemesCurvesNs14 fun a x => ∃ b ∈ l a, R (a, b) x :=
  ⟨⟨D.all hR.1 hl, polynomial_rings_prop_lem_1352 (D.any hR.2 hl) fun _ _ => by simp⟩,
    ⟨D.any hR.1 hl, polynomial_rings_prop_lem_1352 (D.all hR.2 hl) fun _ _ => by simp⟩⟩

theorem polynomial_rings_exists_of_computable_lem_2 {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (hR : SchemesCurvesNs14 R) (hn : Computable n) :
    (SchemesCurvesNs14 fun a x => ∀ i < n a, R (a, i) x) ∧ SchemesCurvesNs14 fun a x => ∃ i < n a, R (a, i) x := by
  obtain ⟨h1, h2⟩ := polynomial_rings_exists_of_computable_lem D hR (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_14 hn)
  exact ⟨⟨polynomial_rings_prop_lem_1352 h1.1 fun _ _ => by simp, polynomial_rings_prop_lem_1352 h1.2 fun _ _ => by simp⟩,
    ⟨polynomial_rings_prop_lem_1352 h2.1 fun _ _ => by simp, polynomial_rings_prop_lem_1352 h2.2 fun _ _ => by simp⟩⟩

theorem polynomial_rings_exists_lem_284 {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {R : α × β → (ℕ → ℂ) → Prop}
    (he : IsComputableExistsPred12 e) (hR : LinearRecurrenceNs10 R) :
    (LinearRecurrenceNs10 fun a x => ∀ i, R (a, e a i) x) ∧ LinearRecurrenceNs10 fun a x => ∃ i, R (a, e a i) x := by
  obtain ⟨L, hL, h_step_hyp_41426⟩ := he
  have hmem : ∀ a b, b ∈ L a ↔ ∃ i, e a i = b := fun a b => by
    rw [← Multiset.mem_coe, h_step_hyp_41426]
    simp
  refine ⟨polynomial_rings_prop_lem_1352 (D.all hR hL) fun a x => ?_, polynomial_rings_prop_lem_1352 (D.any hR hL) fun a x => ?_⟩
  · simp only [hmem, forall_exists_index, forall_apply_eq_imp_iff]
  · simp only [hmem, exists_exists_eq_and]

end PolynomialRingsNs2246

theorem polynomial_rings_eq_lem_6710 : PolynomialRingsNs2246 := fun val_fld_4704 CoreArithmeticNs2082 D =>
  { comp := fun hφ hf core_arithmetic_eq_lem_15176 => PolynomialRingsNs2246.linear_recurrence_eq_of_computable_lem_32 D hφ hf core_arithmetic_eq_lem_15176
    var := fun hf => PolynomialRingsNs2246.polynomial_rings_eq_of_computable_lem_14 D CoreArithmeticNs2082 hf
    int := fun hf => PolynomialRingsNs2246.polynomial_rings_eq_of_computable_lem_8 D CoreArithmeticNs2082 hf
    val := fun hc hφ => PolynomialRingsNs2246.polynomial_rings_eq_of_computable_lem_6 D CoreArithmeticNs2082 hc hφ
    add := fun hφ hψ => PolynomialRingsNs2246.polynomial_rings_eq_lem_6388 D val_fld_4704 hφ hψ
    sub := fun hφ hψ => PolynomialRingsNs2246.polynomial_rings_eq_lem_7382 D val_fld_4704 hφ hψ
    mul := fun hφ hψ => PolynomialRingsNs2246.polynomial_rings_eq_lem_334 D val_fld_4704 hφ hψ
    div := fun hφ hψ => PolynomialRingsNs2246.polynomial_rings_eq_lem_4244 D val_fld_4704 hφ hψ
    pow := fun hφ hn => PolynomialRingsNs2246.polynomial_rings_eq_of_computable_lem_18 D CoreArithmeticNs2082 hφ hn
    ite := fun hb hφ hψ => PolynomialRingsNs2246.linear_recurrence_eq_of_computable_lem_30 D hb hφ hψ
    cons := fun hφ hψ => PolynomialRingsNs2246.polynomial_rings_eq_lem_5750 D hφ hψ
    pick := fun hT hψ => PolynomialRingsNs2246.polynomial_rings_eq_of_computable_lem_22 D CoreArithmeticNs2082 hT hψ
    sum := fun hφ hl => PolynomialRingsNs2246.polynomial_rings_eq_of_computable_lem_20 D hφ hl
    prod := fun hφ hl => PolynomialRingsNs2246.polynomial_rings_eq_of_computable_lem_26 D hφ hl
    det := fun hn hφ => PolynomialRingsNs2246.matrix_det_eq_of_computable_lem D CoreArithmeticNs2082 hn hφ
    IsCoreArithmeticMemPred22 := fun he hφ => PolynomialRingsNs2246.sum_prod_eq_lem_48 D he hφ
    eq := fun hφ hψ => PolynomialRingsNs2246.polynomial_rings_eq_lem_332 D val_fld_4704 hφ hψ
    not := fun hR => PolynomialRingsNs2246.polynomial_rings_eq_lem_250 hR
    and := fun hR hS => PolynomialRingsNs2246.polynomial_rings_eq_lem_1620 D hR hS
    or := fun hR hS => PolynomialRingsNs2246.polynomial_rings_eq_lem_5936 D hR hS
    computable_fld_4 := fun hR hl => PolynomialRingsNs2246.polynomial_rings_exists_of_computable_lem D hR hl
    below := fun hR hn => PolynomialRingsNs2246.polynomial_rings_exists_of_computable_lem_2 D hR hn
    prop_fld_978 := fun he hR => PolynomialRingsNs2246.polynomial_rings_exists_lem_284 D he hR }

end Arithmetic2.SearchHeights
