import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs5631

theorem aux_eq_lem_3543 {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) (a : K)
    (ω : Ω[K⁄F]) : aux_decl_196 F m (a • ω) = a ^ m • aux_decl_196 F m ω := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F])).map_smul_univ
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, aux_decl_196] using h

theorem aux_eq_zero_lem_1132 {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) :
    aux_decl_196 F (m + 1) (0 : Ω[K⁄F]) = 0 :=
  (PiTensorProduct.tprod K (s := fun _ : Fin (m + 1) => Ω[K⁄F])).map_coord_zero 0 rfl

end AuxNs5631

theorem AuxNs5631 : auxDef_4479 := by
  intro _ F K _ _ _ _ _ v m M N τ s H _ hW W aux_sym_6589
  obtain ⟨⟨u, d, g⟩, hc, hf⟩ := hW W aux_sym_6589
  obtain ⟨hD, hd, -, -, -⟩ := hc
  simp only at hD hd hf
  refine ⟨(N : K) * (s * (u / d) ^ m), hf.2.1, u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, AuxNs5631.aux_eq_zero_lem_1132]
  · rw [hD, smul_smul, AuxNs5631.aux_eq_lem_3543, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

end aux_sym_5167.AuxNs2369.AuxNs409
