import Proofs.AbelianHeights.DualAbelianHeightsExists

noncomputable section

namespace Arithmetic2.AbelianHeights.Dual

open AlgebraicGeometry NumberField Neron ArtinGaloisNs790 SchemesCurvesNs36 PolynomialRingsNs410

namespace ArtinGaloisNs1692

def IsArtinGaloisLtPred76 : AlgebraicNumbers := Classical.choose (IsAlgClosed.exists_pow_nat_eq (28 : AlgebraicNumbers) (by norm_num : 0 < 3))

theorem artin_galois_lt_lem_182 : IsArtinGaloisLtPred76 ^ 3 = 28 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (28 : AlgebraicNumbers) (by norm_num : 0 < 3))

abbrev artinGaloisDef_1156 : AlgClosureLoc10 := IntermediateField.adjoin ℚ {IsArtinGaloisLtPred76}

instance : NumberField artinGaloisDef_1156 where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic IsArtinGaloisLtPred76).isIntegral

def artinGaloisDef_22 : artinGaloisDef_1156 := ⟨IsArtinGaloisLtPred76, IntermediateField.mem_adjoin_simple_self ℚ IsArtinGaloisLtPred76⟩

theorem artin_galois_eq_lem_3826 : artinGaloisDef_22 ^ 3 = 28 := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact artin_galois_lt_lem_182.trans (map_ofNat (algebraMap artinGaloisDef_1156 AlgebraicNumbers) 28).symm

def IsArtinGaloisLtPred96 : 𝓞 artinGaloisDef_1156 :=
  ⟨artinGaloisDef_22, by
    refine IsIntegral.of_pow (by norm_num : 0 < 3) ?_
    rw [artin_galois_eq_lem_3826]
    have h_eq_hyp_7938 := (28 : 𝓞 artinGaloisDef_1156).isIntegral_coe
    rwa [map_ofNat] at h_eq_hyp_7938⟩

theorem artin_galois_eq_lem_9172 : IsArtinGaloisLtPred96 ^ 3 = 28 := by
  apply RingOfIntegers.ext
  push_cast
  exact artin_galois_eq_lem_3826

def artinGaloisDef_1346 : WeierstrassCurve.Projective (𝓞 artinGaloisDef_1156) := ⟨IsArtinGaloisLtPred96, 0, 1, 0, 0⟩

theorem artin_galois_eq_lem_4364 : artinGaloisDef_1346.Δ = 1 := by
  have h := artin_galois_eq_lem_9172
  simp only [artinGaloisDef_1346, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  linear_combination h

def artinGaloisDef_510 : WeierstrassCurve.Projective artinGaloisDef_1156 :=
  artinGaloisDef_1346.map (algebraMap (𝓞 artinGaloisDef_1156) artinGaloisDef_1156)

instance : artinGaloisDef_510.IsElliptic :=
  ⟨by rw [artinGaloisDef_510, WeierstrassCurve.map_Δ, artin_galois_eq_lem_4364, map_one]; exact isUnit_one⟩

end ArtinGaloisNs1692

open ArtinGaloisNs1692 in
theorem artin_galois_eq_lem_7566 : ArtinGaloisNs1692 := by
  intro hUp h_step_hyp_38192 h_eq_hyp_746 h_step_hyp_8200 h_step_hyp_41872 h_step_hyp_40010 h_step_hyp_54146 g
  obtain ⟨E, c, hdim, hc⟩ := h_step_hyp_41872 h_eq_hyp_746 h_step_hyp_8200 artinGaloisDef_1156 artinGaloisDef_510
  have hE : IsAbelianHeightsExistsPred154 (⟨E.X, E.grp, E.proper, E.integral⟩ : AbelianVariety artinGaloisDef_1156) :=
    h_step_hyp_54146 h_step_hyp_40010 artinGaloisDef_1156 artinGaloisDef_1346 E c (by rw [artin_galois_eq_lem_4364]; exact isUnit_one)
      (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have key (n : ℕ) : ∃ B : AbelianVariety artinGaloisDef_1156, B.dim = n ∧ IsAbelianHeightsExistsPred154 B := by
    induction n with
    | zero => exact (h_step_hyp_38192 artinGaloisDef_1156).1
    | succ n ih =>
      obtain ⟨B, hB, val_fld_3706⟩ := ih
      obtain ⟨C, hC, prop_fld_2190⟩ := (h_step_hyp_38192 artinGaloisDef_1156).2 B _ val_fld_3706 hE
      exact ⟨C, hC.trans (by rw [hB]; exact congrArg (n + ·) hdim), prop_fld_2190⟩
  obtain ⟨A, hA, h_measurable_hyp_14⟩ := key g
  refine ⟨artinGaloisDef_1156, inferInstance, A, hA, fun L _ _ a => ?_⟩
  obtain ⟨A', ψ, hψ, 𝒩, h_mem_hyp_2676⟩ := hUp artinGaloisDef_1156 L a A h_measurable_hyp_14
  exact ⟨A', ψ, 𝒩, hψ, h_mem_hyp_2676⟩

end Arithmetic2.AbelianHeights.Dual
