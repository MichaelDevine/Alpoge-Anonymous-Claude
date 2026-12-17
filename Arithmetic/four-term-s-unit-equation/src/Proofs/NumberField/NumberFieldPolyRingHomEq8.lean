import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs2582

theorem eq_of_ring_hom_lem_140 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    auxDef_523 (fun i => f (u i)) = f (auxDef_523 u) := by
  simp only [auxDef_523, aux_sym_3862, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem eq_of_ring_hom_lem_448 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (P : R × R) :
    aux_sym_187 (f P.1, f P.2) = fun i => f (aux_sym_187 P i) := by
  funext i
  fin_cases i <;> simp [aux_sym_187, map_ofNat]

end AuxNs2582

theorem AuxNs2582 : AuxNs4548 := by
  intro h_step_6471 h_step_36324 F _ _
  obtain ⟨d, aux_sym_6653, hd⟩ := h_step_36324
  let f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  set R : Set (AlgebraicClosure F) := {x | (d.map (algebraMap ℚ (AlgebraicClosure F))).IsRoot x}
    with hR
  have h_step_50592 : R.Finite := Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero aux_sym_6653)
  set T : Set (AlgebraicClosure F) :=
    ⋃ x ∈ R, {y | (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + x + 2)).IsRoot y} with hT
  have h_step_16102 : T.Finite := h_step_50592.biUnion fun x _ =>
    Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero two_pos _)
  apply Set.Finite.of_finite_image (f := fun u : Fin 4 → F => fun i => f (u i))
  · apply ((h_step_50592.prod h_step_16102).image aux_sym_187).subset
    rintro _ ⟨u, ⟨h3, hsum, h_step_19103, hnot⟩, rfl⟩
    have hs : ∑ i, f (u i) = 0 := by rw [← map_sum, hsum, map_zero]
    have ho : auxDef_523 (fun i => f (u i)) = 0 := by
      rw [AuxNs2582.eq_of_ring_hom_lem_140, h_step_19103, map_zero]
    obtain ⟨c, hc | ⟨P, hP, h_step_48520⟩⟩ := (h_step_6471 (AlgebraicClosure F) _).1 ⟨hs, ho⟩
    · exfalso
      have h := congrFun hc 3
      simp [h3] at h
    · have hc1 : c = 1 := by
        have h := congrFun h_step_48520 3
        simp [h3, aux_sym_187, map_ofNat] at h
        exact h
      subst hc1
      rw [one_smul] at h_step_48520
      have hPc : P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 := hP
      have aux_sym_5102 : P.1 ∈ R := by
        by_contra hnr
        have aux_sym_8036 : Polynomial.aeval P.1 d ≠ 0 := by
          rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        obtain ⟨hx, hy⟩ := hd (AlgebraicClosure F) f.fieldRange P hP aux_sym_8036
          (fun i => by rw [← congrFun h_step_48520 i]; exact RingHom.mem_fieldRange_self f (u i))
        obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 hx
        obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 hy
        apply hnot
        refine ⟨(x, y), ?_, ?_⟩
        · apply f.injective
          show f (y ^ 2) = f (x ^ 3 + x + 2)
          simp only [map_pow, map_add, map_ofNat, hx, hy]
          exact hPc
        · funext i
          apply f.injective
          have h := congrFun (AuxNs2582.eq_of_ring_hom_lem_448 f (x, y)) i
          simp only at h
          rw [← h, hx, hy]
          exact (congrFun h_step_48520 i).symm
      refine ⟨P, ⟨aux_sym_5102, ?_⟩, h_step_48520.symm⟩
      rw [hT, Set.mem_iUnion₂]
      exact ⟨P.1, aux_sym_5102, by simp [Polynomial.IsRoot, hPc]⟩
  · intro u _ v _ h
    funext i
    exact f.injective (congrFun h i)

end aux_sym_5167.AuxNs2095
