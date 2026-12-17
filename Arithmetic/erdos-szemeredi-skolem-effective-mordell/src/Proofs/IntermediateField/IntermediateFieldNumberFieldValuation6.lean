module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldRingHom2
public import Proofs.General.AuxLemmas495

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs632
open NumberField IsDedekindDomain Polynomial
open scoped NNReal

variable {L' K' F : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Field F] [Algebra aux_sym_7787 F]

theorem comap_of_valuation_ring_hom_lem {g : ℕ} (s : aux_sym_3292) (v : Valuation F ℝ≥0) (a' : L' →+* aux_sym_7787) (ψ' : K' →+* F)
    (w' : HeightOneSpectrum (𝓞 L')) (T' : Fin g → K')
    (hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap aux_sym_7787 F (a' c)) (hw' : s.AuxNs4698 a' w')
    (hG : AuxNs4021 s.v v (ψ' ∘ T')) : numberFieldMvpolyCoeffDef_3 w' T' (v.comap ψ').valuationSubring := by
  intro P
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have aux_sym_398 : ψ' (MvPolynomial.aeval T' P) = MvPolynomial.aeval (ψ' ∘ T') (P.map a') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1
    ext c
    exact hsq c
  rw [aux_sym_398, hG, Finset.sup_le_iff, MvPolynomial.support_map_of_injective _ a'.injective]
  constructor
  · intro h d
    by_cases hd : d ∈ P.support
    · rw [← hw']
      simpa [MvPolynomial.coeff_map] using h d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le_one
  · intro h d _
    rw [MvPolynomial.coeff_map, hw']
    exact h d

end AuxNs632

open AuxNs632 Polynomial in
theorem AuxNs632.aux_lem_29456 (hL : numberFieldValuationRingHomDef_2) : auxDef_8388 := by
  classical
  intro h_step_39148 h_step_29643 h_step_48224 L K F _ _ _ _ _ _ a ψ aux_sym_446 g s v T φ hE
  obtain ⟨L', K', _, _, _, _, _, b, a', ψ', hcomp, hab, h_step_42591, hψ, hS, aux_sym_1515⟩ :=
    hL h_step_39148 h_step_48224 L K F a ψ aux_sym_446 g s v T (insert φ (Finset.univ.image T)) hE.place hE.frame.basis
  obtain ⟨w', hw'⟩ := (h_step_29643 L' a').2.1 s
  have h_step_19766 : ∀ i, T i ∈ Set.range ψ' := fun i => hS (by simp)
  choose T' hT' using h_step_19766
  obtain ⟨φ', hφ'⟩ := hS (Finset.mem_insert_self _ _)
  have h_step_23329 : ψ' ∘ T' = T := funext hT'
  have hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap aux_sym_7787 F (a' c) := fun c => congrArg (· c) h_step_42591.1
  set O := (v.comap ψ').valuationSubring with h_step_47297
  have hO : ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1 := fun x => by
    rw [h_step_47297, Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have h_step_12015 := Valuation.isEquiv_valuation_valuationSubring (v.comap ψ')
  have hbasis : AuxNs146 L' T' := ((h_step_39148 L' K' F a' ψ' h_step_42591 g φ' T').1).2 (by rw [h_step_23329]; exact hE.frame.basis)
  have h_step_38659 : numberFieldMvpolyCoeffDef_3 w' T' O :=
    comap_of_valuation_ring_hom_lem s v a' ψ' w' T' hsq hw' (by rw [h_step_23329]; exact hE.aux_sym_3533)
  have h_step_50029 : ∀ x : K', ∃ c : L', O.valuation x = O.valuation (algebraMap L' K' c) := by
    intro x
    obtain ⟨c, hc⟩ := aux_sym_1515 x
    refine ⟨c, (h_step_12015.val_eq).1 ?_⟩
    rw [Valuation.comap_apply, Valuation.comap_apply, hsq, hE.place.const, hc]
  have hres : ∀ x ∈ O, ∃ q : K'[X], (∀ i, q.coeff i ∈ O ∧
      q.coeff i ∈ IntermediateField.adjoin L' (Set.range T')) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    obtain ⟨q, hqc, aux_sym_2439, aux_sym_1386⟩ := hE.aux_sym_4098 (ψ' x) ((hO x).1 hx)
    have aux_sym_446 : Subfield.closure (Set.range T) = (Subfield.closure (Set.range T')).map ψ' := by
      rw [RingHom.map_field_closure, ← Set.range_comp, h_step_23329]
    have hlift : q ∈ Polynomial.lifts ψ' := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      have h := (hqc n).1
      rw [aux_sym_446] at h
      obtain ⟨d, -, hd⟩ := h
      exact ⟨d, hd⟩
    obtain ⟨q', rfl⟩ := Polynomial.mem_lifts _ |>.1 hlift
    refine ⟨q', fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hO, ← Polynomial.coeff_map]
      exact (hqc i).2
    · have h := (hqc i).1
      rw [Polynomial.coeff_map, aux_sym_446] at h
      obtain ⟨d, hd, hde⟩ := h
      rw [← ψ'.injective hde]
      exact (Subfield.closure_le.2 fun y hy => IntermediateField.subset_adjoin L' _ hy) hd
    · rw [← map_one O.valuation, ← h_step_12015.lt_iff_lt, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      rwa [map_one]
    · rw [← map_one O.valuation, ← h_step_12015.val_eq, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map]
      rwa [map_one]
  obtain ⟨O', h_step_27837, h_step_206⟩ :=
    AuxNs4886.aux_sym_683 L' K' g w' O T' hbasis.1 hbasis.2 h_step_38659 h_step_50029 hres
  refine ⟨L', K', _, _, _, _, _, b, a', ψ', w', O', T', φ', hcomp, hab, h_step_42591, hψ, hw', h_step_206, h_step_23329, hφ', fun x => ?_⟩
  rw [← SetLike.mem_coe, h_step_27837]
  exact hO x

public theorem aux_lem_16322 : auxDef_8388 := AuxNs632.aux_lem_29456 AuxNs632.aux_lem_13006

end aux_sym_5167.aux_sym_6953.Dual
