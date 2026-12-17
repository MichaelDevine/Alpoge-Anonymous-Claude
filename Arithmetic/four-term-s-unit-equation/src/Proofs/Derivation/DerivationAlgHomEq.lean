import Proofs.Scheme.SchemeDerivationAlgHom

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_eq_lem_1587 (a : Fin 4 → F) (h : a 3 ≠ 0) (i j : Fin 4) :
    aux_sym_68 D (fun k => a k / a 3) i j = aux_sym_68 D a i j / a 3 ^ 2 := by
  simp only [aux_sym_68, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem aux_lem_13697 {a : Fin 4 → F} (s : aux_sym_4461.aux_sym_9970 D a) : aux_sym_4461.aux_sym_9970 D (fun k => a k / a 3) := by
  have h3 := s.ne 3
  refine ⟨?_, fun i => div_ne_zero (s.ne i) h3, ?_, fun i j hij => ?_⟩
  · simp only [div_pow]
    rw [← add_div, ← add_div, s.eq]
  · obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := s.off
    refine ⟨?_, ?_, ?_⟩
    · simp only [div_pow]; intro e; exact aux_sym_9003 (by field_simp at e; linear_combination e)
    · simp only [div_pow]; intro e; exact aux_sym_6212 (by field_simp at e; linear_combination e)
    · simp only [div_pow]; rw [← add_div]; exact div_ne_zero aux_sym_2337 (pow_ne_zero _ h3)
  · rw [aux_eq_lem_1587 a h3]; exact div_ne_zero (s.aux_sym_8187 i j hij) (pow_ne_zero _ h3)

theorem alg_hom_eq_lem_277 (a : Fin 4 → F) (z : K) (c : Fin 4 → K) (i j : Fin 4) :
    aux_sym_68 D (fun k => algebraMap K F (c k) * a k) i j = algebraMap K F (c i * c j) * aux_sym_68 D a i j := by
  simp only [aux_sym_68, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, map_mul]
  ring

end
end aux_sym_5167.AuxNs1900
