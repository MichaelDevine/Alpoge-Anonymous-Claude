module
public import Proofs.ArtinGalois.ArtinGaloisUnitsNs2UnitsIff2
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open IsLocalRing Polynomial Arithmetic2.AbelianHeights.Dual ArtinGaloisUnitsNs2
open scoped NNReal

public theorem polynomial_rings_eq_lem_2006 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred558 → IsArtinGaloisExistsPred270 → IsArtinGaloisExistsPred414 := by
  intro k h_eq_hyp_2758 h_le_hyp_8554 _ K _ J _ s w sumDef_210 E M h_cont_hyp_150 hE h_step_hyp_51080 hM F _ _ g x₀ ζ hx₀ hζ h_step_hyp_55724
  classical
  obtain ⟨zmodDef_48, T, hB, hG⟩ := h_le_hyp_8554 K J s w sumDef_210 E M h_cont_hyp_150 hE h_step_hyp_51080 hM F g x₀ ζ hx₀ hζ h_step_hyp_55724
  set v : Valuation F ℝ≥0 := w.comap ζ with h_step_hyp_52626
  set u : Valuation K ℝ≥0 := v.comap (algebraMap K F) with h_step_hyp_42056
  have hc : ∀ c, v (algebraMap K F c) = u c := fun _ => rfl
  have hwc : ∀ c, w (algebraMap ArtinGaloisStruct462 ℂ c) = s.v c := ((h_eq_hyp_2758 s J).2 w sumDef_210 h_cont_hyp_150).2.1
  have hu : ∀ c, u c = s.v (algebraMap K ArtinGaloisStruct462 c) := fun c => by
    rw [← hwc]
    exact congrArg w (RingHom.congr_fun hζ c)
  have hlt : v (s.p : F) < 1 := by
    rw [← map_natCast (algebraMap K F), hc, hu, map_natCast]
    exact s.lt
  have hfix : ∀ c, u c ≤ 1 → ∃ n : ℕ, 0 < n ∧ u (c ^ s.p ^ n - c) < 1 := fun c hc1 => by
    rw [hu] at hc1
    obtain ⟨n, hn, h⟩ := (k.core_arithmetic_eq_lem_4972 s).2.1 _ hc1
    exact ⟨n, hn, by rwa [hu, map_sub, map_pow]⟩
  have hT : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X] at this
    rw [this]
    exact Finset.sup_le fun d _ => by rw [MvPolynomial.coeff_X]; split_ifs <;> simp
  have := artin_galois_prop_lem_1668 u v hc s.prime hlt hfix
  have := val_eq_lem_360 v s.prime hlt
  have hind := polynomial_rings_prop_of_mvpoly_poly_lem_244 u v hc T hT hG
  have := val_finite_lem u v hc T hT hB hG
  have val_prod_le_lem_4 : IsTranscendenceBasis (IsValIffPred12 u v hc) (IsMvpolyPolyValLePred2 v T hT) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have : Algebra.EssFiniteType (IsValIffPred12 u v hc) (ResidueField v.valuationSubring) := by
    have : Algebra.EssFiniteType (IsValIffPred12 u v hc)
        (IntermediateField.adjoin (IsValIffPred12 u v hc) (Set.range (IsMvpolyPolyValLePred2 v T hT))) :=
      IntermediateField.essFiniteType_iff.2 ⟨Finset.univ.image (IsMvpolyPolyValLePred2 v T hT), by simp⟩
    exact Algebra.EssFiniteType.comp (IsValIffPred12 u v hc)
      (IntermediateField.adjoin (IsValIffPred12 u v hc) (Set.range (IsMvpolyPolyValLePred2 v T hT))) _
  obtain ⟨S, hS, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (IsValIffPred12 u v hc)
    (ResidueField v.valuationSubring)
  have hcard : Fintype.card S = g := by
    have := hS.lift_cardinalMk_eq val_prod_le_lem_4
    simpa using this
  let e : Fin g ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  choose z hz using fun i : Fin g => residue_surjective ((e i : S) : ResidueField v.valuationSubring)
  let T' : Fin g → F := fun i => (z i : F)
  have hT' : ∀ i, v (T' i) ≤ 1 := fun i => (z i).2
  have hres : IsMvpolyPolyValLePred2 v T' hT' = fun i => ((e i : S) : ResidueField v.valuationSubring) := funext hz
  have h_inj_hyp_40 : AlgebraicIndependent (IsValIffPred12 u v hc) (IsMvpolyPolyValLePred2 v T' hT') := by
    rw [hres]
    exact hS.1.comp e e.injective
  have hG' := polynomial_rings_prop_lem_394 u v hc T' hT' h_inj_hyp_40
  have hAI : AlgebraicIndependent K T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 coeff_ne_zero_of_val_lem
    have h1 := hG' P
    rw [hP, map_zero] at h1
    have h2 := Finset.le_sup (f := fun d => u (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1] at h2
    exact hd ((Valuation.zero_iff u).1 (nonpos_iff_eq_zero.1 h2))
  have hB' : LinearRecurrenceNs4 K T' := ((k.core_arithmetic_eq_lem_16476 K F g T).2.2 hB).2.1 T' hAI
  have hsub : Subfield.closure (Set.range T') ≤ (IntermediateField.adjoin K (Set.range T')).toSubfield :=
    Subfield.closure_le.2 (IntermediateField.subset_adjoin K _)
  refine ⟨T', hB', hG', fun x => ⟨?_, fun hx => ?_⟩⟩
  · obtain ⟨c, hcx⟩ := zmodDef_48 x
    exact ⟨algebraMap K F c, IntermediateField.algebraMap_mem _ c, hcx⟩
  obtain ⟨y, h_step_hyp_61354⟩ : ∃ y, residue v.valuationSubring (⟨x, hx⟩ : v.valuationSubring) = y := ⟨_, rfl⟩
  let A : Subfield (ResidueField v.valuationSubring) := Subfield.closure (Set.range (IsMvpolyPolyValLePred2 v T' hT'))
  have : CharP A s.p := artin_galois_eq_of_val_lem_12 v s.prime hlt A
  let B : IntermediateField A (ResidueField v.valuationSubring) :=
    IntermediateField.adjoin A (Set.range (algebraMap (IsValIffPred12 u v hc) (ResidueField v.valuationSubring)))
  have hAB : Algebra.IsSeparable A B := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨w, rfl⟩
    obtain ⟨n, hn, hw⟩ := artin_galois_lt_of_val_lem_2 u v hc hfix w w.2
    refine Polynomial.Separable.of_dvd (galois_poly_separable s.p (s.p ^ n) (dvd_pow_self _ hn.ne'))
      (minpoly.dvd A _ ?_)
    rw [map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
    exact hw
  have hle : ∀ a ∈ IntermediateField.adjoin (IsValIffPred12 u v hc) (S : Set (ResidueField v.valuationSubring)),
      a ∈ B := by
    intro a ha
    have ha' : a ∈ (IntermediateField.adjoin (IsValIffPred12 u v hc)
      (S : Set (ResidueField v.valuationSubring))).toSubfield := ha
    rw [IntermediateField.adjoin_toSubfield] at ha'
    refine (Subfield.closure_le (t := B.toSubfield)).2 ?_ ha'
    rintro w (⟨u, rfl⟩ | hw)
    · exact IntermediateField.subset_adjoin A _ ⟨u, rfl⟩
    · have hw' : w = IsMvpolyPolyValLePred2 v T' hT' (e.symm ⟨w, hw⟩) := by
        rw [hres]
        simp
      rw [hw']
      exact B.algebraMap_mem ⟨_, Subfield.subset_closure ⟨_, rfl⟩⟩
  have hBK : Algebra.IsSeparable B (ResidueField v.valuationSubring) := ⟨fun w =>
    separable_prop_lem_8 ((algebraMap (IntermediateField.adjoin (IsValIffPred12 u v hc)
      (S : Set (ResidueField v.valuationSubring))) (ResidueField v.valuationSubring)).codRestrict B
        fun a => hle a a.2) (fun _ => rfl) (Algebra.IsSeparable.isSeparable _ w)⟩
  have : Algebra.IsSeparable A (ResidueField v.valuationSubring) := Algebra.IsSeparable.trans A B _
  have hy : IsSeparable A y := Algebra.IsSeparable.isSeparable A y
  have hm0 : aeval y (minpoly A y) = 0 := minpoly.aeval A y
  have hm1 : aeval y (derivative (minpoly A y)) ≠ 0 := hy.aeval_derivative_ne_zero hm0
  choose ℓ h_le_hyp_7590 h_step_hyp_19148 using fun i : ℕ => val_mem_lem_66 v T' hT'
    ((minpoly A y).coeff i : ResidueField v.valuationSubring) ((minpoly A y).coeff i).2
  let val_exists_lem_44 : (v.valuationSubring)[X] := ∑ i ∈ (minpoly A y).support, monomial i (ℓ i)
  have h_coeff_hyp_64 : ∀ n, val_exists_lem_44.coeff n = if n ∈ (minpoly A y).support then ℓ n else 0 := by
    intro n
    simp [val_exists_lem_44, Polynomial.coeff_monomial]
  have h_step_hyp_9986 : val_exists_lem_44.map (residue v.valuationSubring) = (minpoly A y).map (algebraMap A _) := by
    ext n
    rw [coeff_map, coeff_map, h_coeff_hyp_64]
    split_ifs with h
    · exact h_step_hyp_19148 n
    · rw [map_zero, Polynomial.notMem_support_iff.1 h, map_zero]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ p : (v.valuationSubring)[X], residue v.valuationSubring (p.eval ⟨x, hx⟩) =
      (p.map (residue v.valuationSubring)).eval y := fun p => by
    rw [eval_map, ← h_step_hyp_61354, eval₂_at_apply]
  have hcoe : ∀ p : (v.valuationSubring)[X], (p.map v.valuationSubring.subtype).eval x =
      ((p.eval ⟨x, hx⟩ : v.valuationSubring) : F) := fun p => by
    rw [eval_map]
    exact eval₂_at_apply v.valuationSubring.subtype (⟨x, hx⟩ : v.valuationSubring)
  refine ⟨val_exists_lem_44.map v.valuationSubring.subtype, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [coeff_map, h_coeff_hyp_64]
    split_ifs
    · exact hsub (h_le_hyp_7590 i)
    · rw [map_zero]
      exact zero_mem _
  · rw [coeff_map]
    exact (val_exists_lem_44.coeff i).2
  · rw [hcoe, ← ArtinGaloisUnitsNs2.val_iff_lem_16, matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_9986, eval_map_algebraMap]
    exact hm0
  · rw [derivative_map, hcoe]
    refine mvpoly_poly_exists_of_val_lem_2 v _ ?_
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← derivative_map, h_step_hyp_9986, derivative_map, eval_map_algebraMap]
    exact hm1


end Arithmetic2.AbelianHeights.RelativeForm
