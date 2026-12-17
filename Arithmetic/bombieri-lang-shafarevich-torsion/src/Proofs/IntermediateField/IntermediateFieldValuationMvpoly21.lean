module
public import Proofs.IntermediateField.IntermediateFieldValuationMvpolyIff6
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open IsLocalRing Polynomial aux_sym_5167.aux_sym_6953.Dual IntermediateFieldValuationNs24
open scoped NNReal

public theorem aux_lem_9211 : AuxStruct341 → algHomComplexDef_22 → algHomComapDef_8 → algHomComapDef_12 := by
  intro k h_step_15831 h_step_30675 _ K _ J _ s w aux_sym_3296 E M h_step_32086 hE h_step_45233 hM F _ _ g x₀ ζ hx₀ hζ h_step_49347
  classical
  obtain ⟨aux_sym_1515, T, hB, hG⟩ := h_step_30675 K J s w aux_sym_3296 E M h_step_32086 hE h_step_45233 hM F g x₀ ζ hx₀ hζ h_step_49347
  set v : Valuation F ℝ≥0 := w.comap ζ with h_step_46596
  set u : Valuation K ℝ≥0 := v.comap (algebraMap K F) with h_step_37092
  have hc : ∀ c, v (algebraMap K F c) = u c := fun _ => rfl
  have hwc : ∀ c, w (algebraMap aux_sym_7787 ℂ c) = s.v c := ((h_step_15831 s J).2 w aux_sym_3296 h_step_32086).2.1
  have hu : ∀ c, u c = s.v (algebraMap K aux_sym_7787 c) := fun c => by
    rw [← hwc]
    exact congrArg w (RingHom.congr_fun hζ c)
  have hlt : v (s.p : F) < 1 := by
    rw [← map_natCast (algebraMap K F), hc, hu, map_natCast]
    exact s.lt
  have hfix : ∀ c, u c ≤ 1 → ∃ n : ℕ, 0 < n ∧ u (c ^ s.p ^ n - c) < 1 := fun c hc1 => by
    rw [hu] at hc1
    obtain ⟨n, hn, h⟩ := (k.aux_sym_2341 s).2.1 _ hc1
    exact ⟨n, hn, by rwa [hu, map_sub, map_pow]⟩
  have hT : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X] at this
    rw [this]
    exact Finset.sup_le fun d _ => by rw [MvPolynomial.coeff_X]; split_ifs <;> simp
  have := aux_lem_17097 u v hc s.prime hlt hfix
  have := aux_lem_26667 v s.prime hlt
  have hind := aux_lem_7100 u v hc T hT hG
  have := intermediate_field_lem_25 u v hc T hT hB hG
  have aux_sym_8993 : IsTranscendenceBasis (aux_sym_3465 u v hc) (auxDef_11271 v T hT) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have : Algebra.EssFiniteType (aux_sym_3465 u v hc) (ResidueField v.valuationSubring) := by
    have : Algebra.EssFiniteType (aux_sym_3465 u v hc)
        (IntermediateField.adjoin (aux_sym_3465 u v hc) (Set.range (auxDef_11271 v T hT))) :=
      IntermediateField.essFiniteType_iff.2 ⟨Finset.univ.image (auxDef_11271 v T hT), by simp⟩
    exact Algebra.EssFiniteType.comp (aux_sym_3465 u v hc)
      (IntermediateField.adjoin (aux_sym_3465 u v hc) (Set.range (auxDef_11271 v T hT))) _
  obtain ⟨S, hS, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (aux_sym_3465 u v hc)
    (ResidueField v.valuationSubring)
  have hcard : Fintype.card S = g := by
    have := hS.lift_cardinalMk_eq aux_sym_8993
    simpa using this
  let e : Fin g ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  choose z hz using fun i : Fin g => residue_surjective ((e i : S) : ResidueField v.valuationSubring)
  let T' : Fin g → F := fun i => (z i : F)
  have hT' : ∀ i, v (T' i) ≤ 1 := fun i => (z i).2
  have hres : auxDef_11271 v T' hT' = fun i => ((e i : S) : ResidueField v.valuationSubring) := funext hz
  have h_step_5858 : AlgebraicIndependent (aux_sym_3465 u v hc) (auxDef_11271 v T' hT') := by
    rw [hres]
    exact hS.1.comp e e.injective
  have hG' := aux_lem_6478 u v hc T' hT' h_step_5858
  have hAI : AlgebraicIndependent K T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra aux_sym_8036
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 aux_sym_8036
    have h1 := hG' P
    rw [hP, map_zero] at h1
    have h2 := Finset.le_sup (f := fun d => u (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1] at h2
    exact hd ((Valuation.zero_iff u).1 (nonpos_iff_eq_zero.1 h2))
  have hB' : AuxNs146 K T' := ((k.aux_sym_7109 K F g T).2.2 hB).2.1 T' hAI
  have hsub : Subfield.closure (Set.range T') ≤ (IntermediateField.adjoin K (Set.range T')).toSubfield :=
    Subfield.closure_le.2 (IntermediateField.subset_adjoin K _)
  refine ⟨T', hB', hG', fun x => ⟨?_, fun hx => ?_⟩⟩
  · obtain ⟨c, hcx⟩ := aux_sym_1515 x
    exact ⟨algebraMap K F c, IntermediateField.algebraMap_mem _ c, hcx⟩
  obtain ⟨y, h_step_54288⟩ : ∃ y, residue v.valuationSubring (⟨x, hx⟩ : v.valuationSubring) = y := ⟨_, rfl⟩
  let A : Subfield (ResidueField v.valuationSubring) := Subfield.closure (Set.range (auxDef_11271 v T' hT'))
  have : CharP A s.p := of_subfield_lem_3 v s.prime hlt A
  let B : IntermediateField A (ResidueField v.valuationSubring) :=
    IntermediateField.adjoin A (Set.range (algebraMap (aux_sym_3465 u v hc) (ResidueField v.valuationSubring)))
  have hAB : Algebra.IsSeparable A B := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨w, rfl⟩
    obtain ⟨n, hn, hw⟩ := aux_lt_lem_1318 u v hc hfix w w.2
    refine Polynomial.Separable.of_dvd (galois_poly_separable s.p (s.p ^ n) (dvd_pow_self _ hn.ne'))
      (minpoly.dvd A _ ?_)
    rw [map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
    exact hw
  have hle : ∀ a ∈ IntermediateField.adjoin (aux_sym_3465 u v hc) (S : Set (ResidueField v.valuationSubring)),
      a ∈ B := by
    intro a ha
    have ha' : a ∈ (IntermediateField.adjoin (aux_sym_3465 u v hc)
      (S : Set (ResidueField v.valuationSubring))).toSubfield := ha
    rw [IntermediateField.adjoin_toSubfield] at ha'
    refine (Subfield.closure_le (t := B.toSubfield)).2 ?_ ha'
    rintro w (⟨u, rfl⟩ | hw)
    · exact IntermediateField.subset_adjoin A _ ⟨u, rfl⟩
    · have hw' : w = auxDef_11271 v T' hT' (e.symm ⟨w, hw⟩) := by
        rw [hres]
        simp
      rw [hw']
      exact B.algebraMap_mem ⟨_, Subfield.subset_closure ⟨_, rfl⟩⟩
  have hBK : Algebra.IsSeparable B (ResidueField v.valuationSubring) := ⟨fun w =>
    of_ring_hom_alg_hom_lem_9 ((algebraMap (IntermediateField.adjoin (aux_sym_3465 u v hc)
      (S : Set (ResidueField v.valuationSubring))) (ResidueField v.valuationSubring)).codRestrict B
        fun a => hle a a.2) (fun _ => rfl) (Algebra.IsSeparable.isSeparable _ w)⟩
  have : Algebra.IsSeparable A (ResidueField v.valuationSubring) := Algebra.IsSeparable.trans A B _
  have hy : IsSeparable A y := Algebra.IsSeparable.isSeparable A y
  have hm0 : aeval y (minpoly A y) = 0 := minpoly.aeval A y
  have hm1 : aeval y (derivative (minpoly A y)) ≠ 0 := hy.aeval_derivative_ne_zero hm0
  choose ℓ h_step_27121 h_step_16932 using fun i : ℕ => subfield_eq_lem_4 v T' hT'
    ((minpoly A y).coeff i : ResidueField v.valuationSubring) ((minpoly A y).coeff i).2
  let aux_sym_2538 : (v.valuationSubring)[X] := ∑ i ∈ (minpoly A y).support, monomial i (ℓ i)
  have h_step_38685 : ∀ n, aux_sym_2538.coeff n = if n ∈ (minpoly A y).support then ℓ n else 0 := by
    intro n
    simp [aux_sym_2538, Polynomial.coeff_monomial]
  have h_step_8780 : aux_sym_2538.map (residue v.valuationSubring) = (minpoly A y).map (algebraMap A _) := by
    ext n
    rw [coeff_map, coeff_map, h_step_38685]
    split_ifs with h
    · exact h_step_16932 n
    · rw [map_zero, Polynomial.notMem_support_iff.1 h, map_zero]
  have aux_sym_398 : ∀ p : (v.valuationSubring)[X], residue v.valuationSubring (p.eval ⟨x, hx⟩) =
      (p.map (residue v.valuationSubring)).eval y := fun p => by
    rw [eval_map, ← h_step_54288, eval₂_at_apply]
  have hcoe : ∀ p : (v.valuationSubring)[X], (p.map v.valuationSubring.subtype).eval x =
      ((p.eval ⟨x, hx⟩ : v.valuationSubring) : F) := fun p => by
    rw [eval_map]
    exact eval₂_at_apply v.valuationSubring.subtype (⟨x, hx⟩ : v.valuationSubring)
  refine ⟨aux_sym_2538.map v.valuationSubring.subtype, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [coeff_map, h_step_38685]
    split_ifs
    · exact hsub (h_step_27121 i)
    · rw [map_zero]
      exact zero_mem _
  · rw [coeff_map]
    exact (aux_sym_2538.coeff i).2
  · rw [hcoe, ← IntermediateFieldValuationNs24.aux_iff_lem_54, aux_sym_398, h_step_8780, eval_map_algebraMap]
    exact hm0
  · rw [derivative_map, hcoe]
    refine aux_eq_lem_8491 v _ ?_
    rw [aux_sym_398, ← derivative_map, h_step_8780, derivative_map, eval_map_algebraMap]
    exact hm1


end aux_sym_5167.aux_sym_6953.AuxNs108
