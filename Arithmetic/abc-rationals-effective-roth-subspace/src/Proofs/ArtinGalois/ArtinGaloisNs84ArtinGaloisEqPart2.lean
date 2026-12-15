import Proofs.ArtinGalois.ArtinGaloisNs84ArtinGaloisEqPart10

section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ExplicitBounds.ArtinGaloisNs84

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

theorem artin_galois_eq_lem_3216 {x : F} (hx : IsDerivCoeffExistsPred2 k x) : LinearRecurrenceNs6 (submoduleSuppDef k x) := by
  obtain ⟨ω, hω, -⟩ := artin_galois_prop_of_sum_lem_64 hx
  exact hω.abelianHeightsDef_12

theorem deg_eq_lem_46 {x : F} (hx : IsDerivCoeffExistsPred2 k x) :
    (submoduleSuppDef k x).degree = 2 * (genus k F : ℤ) - 2 ∧ tensorLiouvilleDef_12 (submoduleSuppDef k x) = genus k F :=
  (artin_galois_eq_lem_3216 hx).deg_ne_lem

theorem finrank_eq_lem_324 {x : F} (hx : IsDerivCoeffExistsPred2 k x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus k F) :
    (Module.finrank k (submoduleDef_316 k x n) : ℤ) = (2 * n - 1) * ((genus k F : ℤ) - 1) := by
  obtain ⟨IsPolyCoeffNatDegLePred6, -⟩ := deg_eq_lem_46 hx
  have h_eq_hyp_2206 := artin_galois_eq_lem_3216 hx ((n : ℤ) • submoduleSuppDef k x)
  have hsub : submoduleSuppDef k x - (n : ℤ) • submoduleSuppDef k x = (1 - (n : ℤ)) • submoduleSuppDef k x := by
    rw [sub_smul, one_smul]
  have hneg : (submoduleSuppDef k x - (n : ℤ) • submoduleSuppDef k x).degree < 0 := by
    rw [hsub, map_zsmul, IsPolyCoeffNatDegLePred6, smul_eq_mul]
    have h1 : (1 : ℤ) - n < 0 := by omega
    have h2 : (0 : ℤ) < 2 * (genus k F : ℤ) - 2 := by omega
    nlinarith
  have witt_subspace_eq_zero_lem_174 : tensorLiouvilleDef_12 (submoduleSuppDef k x - (n : ℤ) • submoduleSuppDef k x) = 0 := by
    rw [tensorLiouvilleDef_12, matrix_linear_eq_of_deg_lem_10 hneg, finrank_bot]
  rw [witt_subspace_eq_zero_lem_174, map_zsmul, IsPolyCoeffNatDegLePred6, smul_eq_mul] at h_eq_hyp_2206
  change (tensorLiouvilleDef_12 ((n : ℤ) • submoduleSuppDef k x) : ℤ) = _
  push_cast at h_eq_hyp_2206
  linear_combination h_eq_hyp_2206

end ExplicitBounds.ArtinGaloisNs84

end

end
