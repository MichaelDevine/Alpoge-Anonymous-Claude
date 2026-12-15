module
public import Proofs.PolynomialRings.PolynomialRingsUnitsNsUnitsIff2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open _root_.Arithmetic2.AbelianHeights.Dual
open scoped NNReal

namespace PolynomialRingsUnitsNs
variable [Algebra ArtinGaloisStruct462 ℂ] {s : ArtinGaloisDefsNs6} {w : Valuation ℂ ℝ≥0} {J : Type} {T : J → ℂ}

theorem polynomial_rings_eq_zero_lem_12 (hG : IsMvpolyPolySuppEqPred s w T) (c : ArtinGaloisStruct462) : w (algebraMap ArtinGaloisStruct462 ℂ c) = s.v c := by
  classical
  have h := hG (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h
  rw [h]
  by_cases h0 : c = 0
  · simp [h0]
  refine le_antisymm (Finset.sup_le fun d _ => ?_) (Finset.le_sup_of_le (b := 0) ?_ ?_)
  · rw [MvPolynomial.coeff_C]
    split_ifs <;> simp
  · simp [MvPolynomial.mem_support_iff, h0]
  · simp

theorem mvpoly_poly_supp_eq_lem_16 (hG : IsMvpolyPolySuppEqPred s w T) (K : Ground) (P : MvPolynomial J K) :
    w (MvPolynomial.eval₂ (ArtinGaloisStruct12 K) T P) = P.support.sup fun d => w (ArtinGaloisStruct12 K (P.coeff d)) := by
  classical
  have h := hG (P.map (algebraMap K ArtinGaloisStruct462))
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h
  refine h.trans ?_
  rw [MvPolynomial.support_map_of_injective _ (algebraMap K ArtinGaloisStruct462).injective]
  refine Finset.sup_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_map, ← polynomial_rings_eq_zero_lem_12 hG]
  rfl

theorem polynomial_rings_eq_lem_6358 (hG : IsMvpolyPolySuppEqPred s w T) {K : Ground} {E : Subfield ℂ}
    (hE : E = Subfield.closure (Set.range (ArtinGaloisStruct12 K) ∪ Set.range T)) {z : ℂ} (hz : z ∈ E) :
    ∃ c : K, w z = w (ArtinGaloisStruct12 K c) := by
  classical
  let _ : Algebra K ℂ := (ArtinGaloisStruct12 K).toAlgebra
  have key : ∀ P : MvPolynomial J K, ∃ c : K, w (MvPolynomial.aeval T P) = w (ArtinGaloisStruct12 K c) := fun P => by
    have h : w (MvPolynomial.aeval T P) = P.support.sup fun d => w (ArtinGaloisStruct12 K (P.coeff d)) :=
      mvpoly_poly_supp_eq_lem_16 hG K P
    rcases P.support.eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, by rw [h, h0]; simp⟩
    · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ h0 fun d => w (ArtinGaloisStruct12 K (P.coeff d))
      exact ⟨P.coeff d, h.trans hd⟩
  have hz' : z ∈ IntermediateField.adjoin K (Set.range T) := by
    rw [hE] at hz
    exact hz
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz'
  rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := ht
  obtain ⟨a, ha⟩ := key P
  obtain ⟨b, hb⟩ := key Q
  exact ⟨a / b, by simp only [map_div₀]; exact congrArg₂ (· / ·) ha hb⟩

omit [Algebra ArtinGaloisStruct462 ℂ] in
theorem polynomial_rings_prop_lem_834 {Ω A B : Type} [Field Ω] [Field A] [Field B] [Algebra A B] (j : B →+* Ω)
    {E : Subfield Ω} (hE : E ≤ (j.comp (algebraMap A B)).fieldRange) {y : B} (hy : IsAlgebraic E (j y)) :
    IsAlgebraic A y := by
  let _ : Algebra E (j.comp (algebraMap A B)).fieldRange := (Subfield.inclusion hE).toAlgebra
  have _ : IsScalarTower E (j.comp (algebraMap A B)).fieldRange Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hS : IsAlgebraic (j.comp (algebraMap A B)).fieldRange (j y) :=
    hy.extendScalars (Subfield.inclusion hE).injective
  exact hS.of_ringHom_of_comp_eq (j.comp (algebraMap A B)).rangeRestrictField j
    (RingHom.rangeRestrictField_bijective _).2 j.injective (RingHom.ext fun _ => rfl)

end PolynomialRingsUnitsNs

open PolynomialRingsUnitsNs in
public theorem polynomial_rings_eq_lem_1992 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred558 → IsArtinGaloisExistsPred270 := by
  intro k _ _ K _ J _ s w T E M hG hE h_step_hyp_51080 hM F _ _ g x ζ hx hζ h_step_hyp_55724
  have h_step_hyp_47580 : ∀ c : K, ζ (algebraMap K F c) = ArtinGaloisStruct12 K c := fun c => RingHom.congr_fun hζ c
  constructor
  · intro y
    obtain ⟨c, h_step_hyp_39136, hc⟩ := (hM (ζ y) (h_step_hyp_55724 y)).2.1
    obtain ⟨a, ha⟩ := polynomial_rings_eq_lem_6358 hG hE h_step_hyp_39136
    exact ⟨a, by rw [Valuation.comap_apply, Valuation.comap_apply, hc, ha, h_step_hyp_47580]⟩
  let ζ' : F →+* M := ζ.codRestrict M h_step_hyp_55724
  let _ : Algebra F M := ζ'.toAlgebra
  let _ : Algebra K M := (ζ'.comp (algebraMap K F)).toAlgebra
  have _ : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hKM : ∀ c : K, (algebraMap K M c : ℂ) = ArtinGaloisStruct12 K c := h_step_hyp_47580
  have h_ne_zero_hyp_1558 : ∀ j, T j ∈ E := fun j => hE ▸ Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
  let TM : J → M := fun j => ⟨T j, h_step_hyp_51080 (h_ne_zero_hyp_1558 j)⟩
  have h_finrank_le_hyp_18 : ∀ P : MvPolynomial J K, w.comap M.subtype (MvPolynomial.aeval TM P) =
      P.support.sup fun d => w.comap M.subtype (algebraMap K M (P.coeff d)) := fun P => by
    have hsub : M.subtype.comp (algebraMap K M) = ArtinGaloisStruct12 K := RingHom.ext hKM
    rw [Valuation.comap_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, hsub]
    exact (mvpoly_poly_supp_eq_lem_16 hG K P).trans (Finset.sup_congr rfl fun d _ => congrArg w (hKM (P.coeff d)).symm)
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range TM)) M := by
    refine ⟨fun y => polynomial_rings_prop_lem_834 M.subtype ?_ (hM y y.2).1⟩
    rw [hE, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
    · exact RingHom.mem_fieldRange.2 ⟨algebraMap K _ c, hKM c⟩
    · exact RingHom.mem_fieldRange.2 ⟨⟨TM j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩, rfl⟩
  have hN : Algebra.trdeg K M ≤ Cardinal.mk J := by
    have _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range TM)) M :=
      IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
    exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range TM)).trans Cardinal.mk_range_le
  have hF : Algebra.trdeg K F = g := by
    have hB : IsTranscendenceBasis K x := by
      refine hx.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
      rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
      have _ := hx.2
      infer_instance
    rw [← hB.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  obtain ⟨T', hind, h_step_hyp_43754⟩ := mvpoly_poly_supp_eq_lem_40 (w.comap M.subtype) TM h_finrank_le_hyp_18 hN hF
  exact ⟨T', ((k.core_arithmetic_eq_lem_16476 K F g x).2.2 hx).2.1 T' hind, h_step_hyp_43754⟩

end Arithmetic2.AbelianHeights.RelativeForm
