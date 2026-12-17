module

public import Proofs.ArtinEulerFactorsAndContinuation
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

@[expose] public section

namespace aux_sym_10207

open NumberField

noncomputable section

theorem eq_of_galois_number_field_lem_8 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] [IsGalois ℚ M] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) {s : ℂ} (hs : 1 < s.re) :
    complexSumDef_24 (complexDef_448 ρ) s = complexSumDef_24 (K := ℚ) (algHomComplexDef_18 M ρ) s := by
  unfold algHomComplexDef_18
  rw [AuxNs135.eq_of_galois_complex_lem _ hs]
  unfold complexSumDef_24 idealComplexDef_6
  congr 1
  funext vj
  rw [AuxNs135.alg_hom_eq_of_galois_number_field_lem_2 (complexDef_448 ρ) vj.1 (vj.2 + 1) (by omega)]

theorem aux_lem_12081 (hG : auxDef_8045) (hH : numberFieldComplexDerivDef_4) (aux_sym_5944 : numberFieldComplexDerivDef)
    (hR : galoisNumberFieldPlaceDef) (h_step_2868 : aux_sym_9833.numberFieldDef_166) : ArtinQuotientZeroConditions := by
  obtain ⟨hB, -, -, h_step_32314, hMI, h_step_366, hInv, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := AuxNs1394.aux_lem_2917 K L
  obtain ⟨W, _, _, _, ρ', h_step_39170, hdim⟩ := AuxNs1394.finrank_complex_eq_lem_20 (M := M) hI ρ
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, algHomComplexDef_18 M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← h_step_366 Gal(M/ℚ) W ρ']
    simp_rw [h_step_39170]
  have hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ aux_sym_4689 AuxStruct196 : ℕ,
      (algHomComplexDef_18 M ρ 1 + algHomComplexDef_18 M ρ τ) / 2 = aux_sym_4689 ∧
      (algHomComplexDef_18 M ρ 1 - algHomComplexDef_18 M ρ τ) / 2 = AuxStruct196 ∧ Module.finrank ℂ ρ.invariants ≤ aux_sym_4689 := by
    intro τ hτ
    obtain ⟨a, b, h1, h2, h3⟩ := hInv Gal(M/ℚ) W ρ' τ hτ
    refine ⟨a, b, ?_, ?_, hdim ▸ h3⟩
    · rw [← h_step_39170, ← h_step_39170, h1, h2]
      ring
    · rw [← h_step_39170, ← h_step_39170, h1, h2]
      ring
  by_cases h1 : Module.finrank ℂ V = 1
  · obtain ⟨ψ, hψ⟩ := AuxNs1394.complex_eq_of_finrank_lem (M := M) ρ h1
    obtain ⟨f, g, hf, hg, hg0, h_step_5611, hfz, hfe, hg1⟩ :=
      AuxNs6470.aux_decl_992 hH hR aux_sym_5944 h_step_2868 h_step_32314 hMI (ι := Unit) (fun _ => algHomSubgroupDef_2 K M) (fun _ => ψ)
        (fun _ => 1) (algHomComplexDef_18 M ρ) (fun x => by simp [hψ x]) _ hm hN
    refine ⟨f, g, hf, hg, hg0, h_step_5611, hfz, fun s hs => ?_, fun _ => hg1 fun _ => zero_le_one⟩
    have h := AuxNs135.ideal_complex_of_galois_lem ρ P hP hs
    rwa [eq_of_galois_number_field_lem_8 (M := M) ρ hs, hfe s hs] at h
  · obtain ⟨ι, _, H, ψ, n, h_step_31253⟩ := hB Gal(M/ℚ) W ρ'
    have hχ : ∀ g, algHomComplexDef_18 M ρ g = ∑ i, (n i : ℂ) * subgroupComplexDef_12 (H i) (ψ i) g := fun g => by
      rw [← h_step_39170 g, h_step_31253 g]
    obtain ⟨f, g, hf, hg, hg0, h_step_5611, hfz, hfe, -⟩ :=
      AuxNs6470.aux_decl_992 hH hR aux_sym_5944 h_step_2868 h_step_32314 hMI H ψ n _ hχ _ hm hN
    refine ⟨f, g, hf, hg, hg0, h_step_5611, hfz, fun s hs => ?_, fun h => absurd h h1⟩
    have h := AuxNs135.ideal_complex_of_galois_lem ρ P hP hs
    rwa [eq_of_galois_number_field_lem_8 (M := M) ρ hs, hfe s hs] at h

theorem aux_lem_18861 (aux_sym_5944 : numberFieldComplexDerivDef) (h_step_2868 : aux_sym_9833.numberFieldDef_166) : numberFieldComplexDerivDef_5 :=
  AuxNs6470.aux_lem_1027 aux_sym_5944 h_step_2868

end

end aux_sym_10207
