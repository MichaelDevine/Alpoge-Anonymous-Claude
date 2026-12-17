import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq16

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace aux_sym_7646

theorem aux_lem_16985 : AuxStruct3 → AuxStruct32 → auxDef_2640 := by
  intro o _ N n d E R J _ _ _ _ _ G l S x D _ hp a b hm α hα
  obtain ⟨P, hP, h_step_50880, -⟩ := hm.integral (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨f1, f2, aux_sym_2616⟩ := o.field N E (AlgebraicClosure E) (aux_decl_279 (gen G))
  have hP' : P = (aux_decl_279 (gen G)).map (map (algebraMap E (AlgebraicClosure E))) := by
    rw [(o.sat N E (gen G)).2.1] at f2
    rw [← f2]
    exact Ideal.ext h_step_50880
  refine IntermediateFieldMvpolyNs40.aux_sym_216 x l hp.one hp.top (aux_decl_279 (gen G)) hp.aux_sym_7162.2 P (fun f => ?_) (fun u v β h => ?_) α hα
  · rw [hP', ← Ideal.mem_comap, f1]
  · obtain ⟨π, hπ⟩ := IntermediateFieldMvpolyNs40.proj E (AlgebraicClosure E)
    obtain ⟨g, h1, h2⟩ := aux_sym_2616 (Fin 2) Unit (fun _ => ![u, -v]) ![C 1, C β] π fun _ => by
      rw [← hP', Fin.sum_univ_two]
      simpa [sub_eq_add_neg] using h
    have h3 := h2 ()
    rw [Fin.sum_univ_two, IntermediateFieldMvpolyNs40.const π 1 (g 0) (h1 0), IntermediateFieldMvpolyNs40.const π β (g 1) (h1 1), hπ] at h3
    exact ⟨π β, by simpa [sub_eq_add_neg] using h3⟩

end aux_sym_7646
