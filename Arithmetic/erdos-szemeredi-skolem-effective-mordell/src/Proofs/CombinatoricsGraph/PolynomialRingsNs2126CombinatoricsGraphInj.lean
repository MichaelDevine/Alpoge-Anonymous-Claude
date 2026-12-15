module
public import Proofs.PolynomialRings.PolynomialRingsNs2126PolynomialRings1170

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.PolynomialRingsNs2126
open Dual

theorem combinatorics_graph_prop_of_inj_lem_10 {R₁ R₂ A : Type} [CommRing R₁] [CommRing R₂] [CommRing A] [Algebra R₁ A]
    [Algebra R₂ A] (φ : R₁ →+* R₂) (hφ : Function.Injective φ) (hc : ∀ r, algebraMap R₂ A (φ r) = algebraMap R₁ A r)
    {x : A} (h : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hx
  convert hx using 2
  ext r
  exact hc r

theorem artin_galois_prop_lem_802 {κ : Type} [Field κ] {M M' : Subfield κ} (h : M ≤ M') {x : κ} (hx : IsAlgebraic M x) :
    IsAlgebraic M' x :=
  combinatorics_graph_prop_of_inj_lem_10 (Subfield.inclusion h) (fun a b e => Subtype.ext (congrArg (fun y : M' => (y : κ)) e :))
    (fun _ => rfl) hx

private theorem ncard_lt_of_inj_lem {κ : Type} {g : ℕ} (U : Fin g → κ) (hU : ¬Function.Injective U) :
    (Set.range U).encard < g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  have hcard : (Finset.univ.image U).card < g := by
    refine lt_of_le_of_ne (by simpa using Finset.card_image_le (s := Finset.univ) (f := U)) fun h => hU ?_
    have h' : (Finset.univ.image U).card = (Finset.univ : Finset (Fin g)).card := by simpa using h
    exact Set.injOn_univ.mp (by simpa using Finset.card_image_iff.mp h')
  rw [hr, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hcard

private theorem ncard_eq_of_inj_lem {κ : Type} {g : ℕ} (U : Fin g → κ) (hU : Function.Injective U) :
    (Set.range U).encard = g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hU]
  simp

theorem combinatorics_graph_eq_lem_1076 : PolynomialRingsStruct368 := by
  intro κ _ K g T U hT hU
  classical
  let CoreArithmeticNs1920 := AlgebraicIndependent.matroid K κ
  obtain ⟨S, hS, h_step_hyp_45274⟩ :=
    AlgebraicIndependent.matroid_isFlat_iff.mp (CoreArithmeticNs1920.isFlat_closure (X := Set.range U))
  have hC : ∀ x, x ∈ S ↔ x ∈ CoreArithmeticNs1920.closure (Set.range U) := fun x => by rw [← hS]; rfl
  have inv_mem : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx =>
    (hC _).2 (h_step_hyp_45274 _ (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap (⟨x, hx⟩ : S))))
  let κ' : Subfield κ := { S.toSubring with inv_mem' := inv_mem }
  let φ : κ' →+* S :=
    { toFun := fun y => ⟨y.1, y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have closed : ∀ x, IsAlgebraic κ' x → x ∈ κ' := fun x hx =>
    (hC x).2 (h_step_hyp_45274 x (combinatorics_graph_prop_of_inj_lem_10 φ (fun a b e => Subtype.ext (congrArg Subtype.val e)) (fun _ => rfl) hx))
  obtain ⟨i, hi⟩ : ∃ i, T i ∉ CoreArithmeticNs1920.closure (Set.range U) := by
    by_contra! core_arithmetic_eq_lem_7230
    have hsub : Set.range T ⊆ CoreArithmeticNs1920.closure (Set.range U) := by
      rintro _ ⟨i, rfl⟩
      exact core_arithmetic_eq_lem_7230 i
    have h1 : CoreArithmeticNs1920.eRk (Set.range T) = g := by
      rw [Matroid.Indep.eRk_eq_encard (AlgebraicIndependent.matroid_indep_iff.mpr hT.to_subtype_range),
        ncard_eq_of_inj_lem T hT.injective]
    have h2 : CoreArithmeticNs1920.eRk (Set.range U) < g := by
      by_cases hinj : Function.Injective U
      · have h_lin_indep_not_hyp : ¬CoreArithmeticNs1920.Indep (Set.range U) := fun h =>
          hU ((algebraicIndependent_subtype_range hinj).mp (AlgebraicIndependent.matroid_indep_iff.mp h))
        have coeff_ne_zero_of_val_lem := (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range U)).not.mp h_lin_indep_not_hyp
        have hle := CoreArithmeticNs1920.eRk_le_encard (Set.range U)
        rw [ncard_eq_of_inj_lem U hinj] at coeff_ne_zero_of_val_lem hle
        exact lt_of_le_of_ne hle coeff_ne_zero_of_val_lem
      · exact (CoreArithmeticNs1920.eRk_le_encard _).trans_lt (ncard_lt_of_inj_lem U hinj)
    have h3 := CoreArithmeticNs1920.eRk_mono hsub
    rw [Matroid.eRk_closure_eq, h1] at h3
    exact absurd h3 (not_le.mpr h2)
  refine ⟨κ', i, fun k hk => ?_, ?_, closed, fun halg => hi ((hC _).1 (closed _ halg))⟩
  · show k ∈ S
    exact S.algebraMap_mem (⟨k, hk⟩ : K)
  · rintro _ ⟨j, rfl⟩
    show U j ∈ S
    exact (hC _).2 (CoreArithmeticNs1920.subset_closure (Set.range U) (by simp [CoreArithmeticNs1920]) ⟨j, rfl⟩)

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.PolynomialRingsNs2126
