import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ArtinGalois.ArtinGaloisNs1964MvpolyPolySupp

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties

theorem polynomial_rings_eq_lem_3762 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsArtinGaloisEqPred404 := by
  intro o _ N n d E R J _ _ _ _ _ G l S x D _ hp a b hm α hα
  obtain ⟨P, hP, h_mem_hyp_3946, -⟩ := hm.integral (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := o.field N E (AlgebraicClosure E) (IsAbsExistsPred10 (gen G))
  have hP' : P = (IsAbsExistsPred10 (gen G)).map (map (algebraMap E (AlgebraicClosure E))) := by
    rw [(o.sat N E (gen G)).2.1] at f2
    rw [← f2]
    exact Ideal.ext h_mem_hyp_3946
  refine ArtinGaloisNs1964.matrix_linear_prop_of_matrix_lem x l hp.one hp.top (IsAbsExistsPred10 (gen G)) hp.generic.2 P (fun f => ?_) (fun u v β h => ?_) α hα
  · rw [hP', ← Ideal.mem_comap, f1]
  · obtain ⟨π, hπ⟩ := ArtinGaloisNs1964.proj E (AlgebraicClosure E)
    obtain ⟨g, h1, h2⟩ := linear_recurrence_eq_lem_228 (Fin 2) Unit (fun _ => ![u, -v]) ![C 1, C β] π fun _ => by
      rw [← hP', Fin.sum_univ_two]
      simpa [sub_eq_add_neg] using h
    have h3 := h2 ()
    rw [Fin.sum_univ_two, ArtinGaloisNs1964.const π 1 (g 0) (h1 0), ArtinGaloisNs1964.const π β (g 1) (h1 1), hπ] at h3
    exact ⟨π β, by simpa [sub_eq_add_neg] using h3⟩

end ProjectiveVarieties
