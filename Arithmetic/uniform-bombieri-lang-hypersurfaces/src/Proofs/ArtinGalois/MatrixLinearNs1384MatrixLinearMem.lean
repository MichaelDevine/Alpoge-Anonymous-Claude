import Proofs.MatrixLinear.UniformBoundsMvpolyPolyStruct118
import Proofs.PolynomialRings.MatrixLinearNs176ExistsMvpolyPoly
import Proofs.MatrixLinear.MatrixLinearNs1384LinIndepInj

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs1384
open IntermediateField GT ArtinGaloisNs3042 Set MvPolynomial

theorem matrix_linear_mem_lem_1406 (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) : UniformBounds.MvpolyPolyStruct196 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j artinGaloisDef_710 IsArtinGaloisExistsPred252 ge fr τ σ _ _ _ _ h_step_hyp_54108 u i z val_iff_lem_160 un tb
  obtain ⟨IsConvexMeasureLePred102, matrix_linear_le_lem_562, -, -, -, matrixLinearDef_666⟩ := val_abs_ne_zero_lem_4 k F IsArtinGaloisExistsPred252 τ h_step_hyp_54108 u i val_iff_lem_160
  let _ : Algebra k h_step_hyp_54108 := ((algebraMap k F).codRestrict h_step_hyp_54108 IsConvexMeasureLePred102.2).toAlgebra
  obtain ⟨L', _, _, _, _, j', fr'⟩ := sum_iff_lem_44.2 k K artinGaloisDef_710 (IsLocalRing.ResidueField h_step_hyp_54108)
  obtain ⟨O, hc, hP, hs⟩ := mvpoly_poly_eq_of_lin_indep_val_lem j j' h_step_hyp_54108 (fun _ => rfl) ⟨IsLocalRing.residue h_step_hyp_54108, fun _ => rfl⟩
    (fun a h => (IsLocalRing.residue_eq_zero_iff a).2 ((h_step_hyp_54108.valuation_lt_one_iff a).2 h))
    (sum_iff_lem_44.1 k F L K j artinGaloisDef_710 ge fr).2.1 (sum_iff_lem_44.1 k _ L' K j' artinGaloisDef_710 ge fr').2.1
  have E : h_step_hyp_54108.valuation.IsEquiv (O.valuation.comap (algebraMap F L)) := Valuation.isEquiv_of_val_le_one (by
    intro x
    rw [h_step_hyp_54108.valuation_le_one_iff, Valuation.comap_apply, O.valuation_le_one_iff, ← hc]
    rfl)
  have le : ∀ a b, h_step_hyp_54108.valuation a ≤ h_step_hyp_54108.valuation b ↔ O.valuation (algebraMap F L a) ≤ O.valuation (algebraMap F L b) := E
  have lt : ∀ a, h_step_hyp_54108.valuation a < 1 ↔ O.valuation (algebraMap F L a) < 1 := fun a => by
    simpa only [map_one] using lt_iff_lt_of_le_iff_le (le 1 a)
  have polynomial_rings_eq_lem_1228 : ∀ p ∈ Algebra.adjoin F (range j), ∃ a, O.valuation p = O.valuation (algebraMap F L a) := fun p hp => by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (submodule_mem_lem_430 j hp)
    obtain ⟨a, -, e, -⟩ := hs _ c.support c _ (Module.Basis.ofVectorSpace k K).linearIndependent
    exact ⟨a, e⟩
  refine ⟨O, hc, ⟨artin_galois_prop_lem_1352 val_iff_lem_160.1 (MatrixLinearNs176.ArtinGaloisStruct2 fr.1 fr.2 tb), (lt _).1 val_iff_lem_160.2.1, fun P P0 core_arithmetic_eq_lem_15176 => ?_⟩,
    ⟨(map_ne_zero _).2 un.1, (lt _).1 un.2.1, fun x hx => ?_⟩, fun ι _ a f hf => ?_⟩
  · have w := (matrixLinearDef_666 (IsLocalRing.ResidueField h_step_hyp_54108) (IsLocalRing.residue h_step_hyp_54108) (fun n => IsLocalRing.residue h_step_hyp_54108 ⟨u n.1, matrix_linear_le_lem_562 _⟩)
      IsLocalRing.residue_surjective inferInstance (fun c => ⟨IsConvexMeasureLePred102.2 c, rfl⟩) fun n => ⟨matrix_linear_le_lem_562 _, rfl⟩).2
    obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P (Sum.map (Subtype.val : {n // n ≠ i} → τ) (id : σ → σ))
      (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩) (by
        rintro (n | n) m
        · exact ⟨.inl ⟨n, fun e => core_arithmetic_eq_lem_15176 (e ▸ m)⟩, rfl⟩
        · exact ⟨.inr n, rfl⟩)
    have := hP {n // n ≠ i} σ (fun n => ⟨u n.1, matrix_linear_le_lem_562 _⟩) z Q fun h => P0 (by
      rw [algebraicIndependent_iff.1 (artin_galois_prop_lem_1352 w (MatrixLinearNs176.ArtinGaloisStruct2 fr'.1 fr'.2 tb)).1 Q h, map_zero])
    rw [aeval_rename, Sum.elim_comp_map]
    exact this
  · obtain ⟨p, hp, q, hq, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (mem_top (x := x)))
    obtain ⟨a, matrix_linear_eq_lem_13958⟩ := polynomial_rings_eq_lem_1228 p hp
    obtain ⟨b, artin_galois_le_lem_2990⟩ := polynomial_rings_eq_lem_1228 q hq
    have e : O.valuation (p / q) = O.valuation (algebraMap F L (a / b)) := by rw [map_div₀, map_div₀, map_div₀, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990]
    rw [e] at hx ⊢
    exact (le _ _).1 (un.2.2 _ ((lt _).2 hx))
  · obtain ⟨a₀, h0, e, m⟩ := hs ι Finset.univ a f hf
    rw [e]
    refine le_antisymm ?_ (Finset.sup_le m)
    rcases h0 with rfl | ⟨l, rfl⟩
    · rw [map_zero, map_zero]; exact zero_le
    · exact val_le_lem_300 O (algebraMap F L ∘ a) l

end UniformBounds.MatrixLinearNs1384
