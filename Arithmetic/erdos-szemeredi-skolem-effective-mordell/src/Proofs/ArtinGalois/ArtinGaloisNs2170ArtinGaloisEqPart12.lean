module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart5

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

theorem artin_galois_eq_of_deg_lem_4 {D : CoreArithmeticNs1746 k F} (hD : 2 * (genus k F : ℤ) + 1 ≤ D.degree) (P Q : CoreArithmeticNs226 k F) :
    (tensorLiouvilleDef_12 (D - IsConvexMeasureExistsPred2 P - IsConvexMeasureExistsPred2 Q) : ℤ) = tensorLiouvilleDef_12 D - 2 := by
  obtain ⟨ω, W, hW⟩ := artin_galois_mem_lem_860 (k := k) (F := F)
  have hC := hW.abelianHeightsDef_12
  have h_tot_deg_le_hyp := hC.deg_ne_lem.1
  have key : ∀ E : CoreArithmeticNs1746 k F, 2 * (genus k F : ℤ) - 2 < E.degree →
      (tensorLiouvilleDef_12 E : ℤ) + genus k F = E.degree + 1 := fun E hE => by
    have h := hC E
    have : tensorLiouvilleDef_12 (W - E) = 0 := by
      rw [tensorLiouvilleDef_12, matrix_linear_eq_of_deg_lem_10 (by rw [map_sub]; omega), finrank_bot]
    rw [this] at h
    simpa using h
  have hP : (IsConvexMeasureExistsPred2 P : CoreArithmeticNs1746 k F).degree = 1 := Finsupp.degree_single P 1
  have hQ : (IsConvexMeasureExistsPred2 Q : CoreArithmeticNs1746 k F).degree = 1 := Finsupp.degree_single Q 1
  have a := key D (by omega)
  have b := key (D - IsConvexMeasureExistsPred2 P - IsConvexMeasureExistsPred2 Q) (by rw [map_sub, map_sub]; omega)
  rw [map_sub, map_sub] at b
  omega

end ArtinGaloisNs2170
