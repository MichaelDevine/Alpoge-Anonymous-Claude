module

public import Proofs.ArtinEulerFactorsAndContinuation
public import Proofs.Galois.GaloisNumberFieldFinrankEq2
public import Proofs.DedekindAndArtinZeroConditions
public import Proofs.Galois.GaloisNumberFieldSubgroupLe
public import Proofs.NumberField.NumberFieldPlaceFinrankNeZero8
public import Proofs.Galois.GaloisNumberFieldAlgHom20
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldExists
public import Proofs.Galois.GaloisNumberFieldMatrix15
public import Proofs.Galois.GaloisNumberFieldTraceLe
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldExists2
public import Proofs.Galois.GaloisNumberFieldPlaceLe11
public import Proofs.Galois.GaloisNumberFieldAlgHomEq8
public import Proofs.Measure.MeasureIntegralComplex23
public import Proofs.Galois.GaloisNumberFieldPlaceEq26

@[expose] public section

namespace aux_sym_10207

open NumberField

noncomputable section

theorem of_galois_number_field_lem_17 (hG : auxDef_8045) (hH : numberFieldComplexDerivDef_4) (aux_sym_5944 : numberFieldComplexDerivDef) (hR : galoisNumberFieldPlaceDef)
    (h_step_2868 : aux_sym_9833.numberFieldDef_166)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (AuxNs208 (aux_sym_9833.idealAlgHomPrimeDef L)) → logFinsetCardDef_9 (aux_sym_9833.idealAlgHomPrimeDef L)) :
    galoisNumberFieldFinrankDef_20 := by
  obtain ⟨hB, h_step_49761, aux_sym_8237, h_step_32314, hMI, h_step_366, -, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := AuxNs1394.aux_lem_2917 K L
  obtain ⟨W, _, _, _, ρ', h_step_39170, hdim⟩ := AuxNs1394.finrank_complex_eq_lem_20 (M := M) hI ρ
  obtain ⟨ι, _, H, ψ, n, h_step_31253⟩ := hB Gal(M/ℚ) W ρ'
  have hχ : ∀ g, algHomComplexDef_18 M ρ g = ∑ i, (n i : ℂ) * subgroupComplexDef_12 (H i) (ψ i) g := fun g => by
    rw [← h_step_39170 g, h_step_31253 g]
  have hpos : complexSumDef_23 (algHomComplexDef_18 M ρ) := fun θ hθ => by
    have h := h_step_49761 Gal(M/ℚ) W ρ' θ hθ
    simp_rw [h_step_39170] at h
    exact h
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, algHomComplexDef_18 M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← h_step_366 Gal(M/ℚ) W ρ']
    simp_rw [h_step_39170]
  have hE : ∀ D : AuxNs208 (aux_sym_9833.idealAlgHomPrimeDef M), ∑ σ, D.aux_sym_153 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.aux_sym_153 γ σ).re) → ∀ γ : ℝ, complexSumDef_73 (D.aux_sym_153 γ) :=
    fun D h0 _ γ => D.of_sum_lem_14 (hQ M ⟨D⟩) (aux_sym_9833.aux_lem_678 M) h0 γ
  obtain ⟨f, hf, hfz, hfe⟩ := AuxNs6470.aux_decl_1019 hH hR aux_sym_5944 h_step_2868 h_step_32314 aux_sym_8237 hMI hE H ψ n _ hχ hpos _ hm
  refine ⟨f, hf, hfz, fun s hs => ?_⟩
  have h := AuxNs135.ideal_complex_of_galois_lem ρ P hP hs
  rwa [eq_of_galois_number_field_lem_8 (M := M) ρ hs, hfe s hs] at h

theorem of_galois_number_field_lem_25 (hG : auxDef_8045) (hH : numberFieldComplexDerivDef_4) (aux_sym_5944 : numberFieldComplexDerivDef)
    (hR : galoisNumberFieldPlaceDef) (h_step_2868 : aux_sym_9833.numberFieldDef_166)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (AuxNs208 (aux_sym_9833.idealAlgHomPrimeDef L)) → logFinsetCardDef_9 (aux_sym_9833.idealAlgHomPrimeDef L)) :
    galoisNumberFieldAlgHomDef := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ
  refine ⟨fun v => AuxNs135.complex_exists_of_galois_lem ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := of_galois_number_field_lem_17 hG hH aux_sym_5944 hR h_step_2868 hQ K L V ρ P hP
  exact ⟨f, hf, hfe⟩

theorem of_galois_number_field_lem_21 (hG : auxDef_8045) (hH : numberFieldComplexDerivDef_4) (aux_sym_5944 : numberFieldComplexDerivDef)
    (hR : galoisNumberFieldPlaceDef) (h_step_2868 : aux_sym_9833.numberFieldDef_166)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (AuxNs208 (aux_sym_9833.idealAlgHomPrimeDef L)) → logFinsetCardDef_9 (aux_sym_9833.idealAlgHomPrimeDef L)) :
    galoisNumberFieldSubmoduleDef := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ _ hirr hnt
  refine ⟨fun v => AuxNs135.complex_exists_of_galois_lem ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := of_galois_number_field_lem_17 hG hH aux_sym_5944 hR h_step_2868 hQ K L V ρ P hP
  have hinv : ∀ g, ∀ x ∈ ρ.invariants, ρ g x ∈ ρ.invariants := by
    intro g x hx h
    rw [hx g]
    exact hx h
  have h0 : Module.finrank ℂ ρ.invariants = 0 := by
    rcases hirr ρ.invariants hinv with h | h
    · rw [h]
      simp
    · exfalso
      obtain ⟨g, hg⟩ := hnt
      apply hg
      ext x
      have hx : x ∈ ρ.invariants := h ▸ Submodule.mem_top
      exact hx g
  refine ⟨f, hf, fun s hs => ?_⟩
  simpa [h0] using hfe s hs

end

end aux_sym_10207
