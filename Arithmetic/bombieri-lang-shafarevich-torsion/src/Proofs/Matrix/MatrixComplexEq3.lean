import Proofs.Complex.RingHomAlgHomComplex

namespace AuxNs4304.AuxNs98.AuxNs6242

open AuxNs2092.K aux_sym_1701 SchemeGaloisNs

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem aux_eq_lem_4770 (h : aux_sym_4990 Ω) (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_sym_317 4 Ω (4 • (a + aux_sym_5846 l)) = ex (256 * sym a (aux_sym_5846 l)) • aux_sym_317 4 Ω (4 • a) := by
  have e1 : 4 • aux_sym_5846 l = aux_sym_5846 (4 • l) := by
    ext i <;> simp [aux_sym_5846]
  have e2 : ∀ x : V (Fin g), 4 • x = (4 : ℝ) • x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
  rw [smul_add, e1, h.aux_eq_lem_8871 (m := 4) (by decide) (4 • a) (4 • l), ← e1, e2 a, e2 (aux_sym_5846 l),
    aux_eq_lem_12879, aux_eq_lem_5470]
  congr 2
  push_cast; ring

theorem aux_lem_12550 (h : aux_sym_4990 Ω) (b : aux_sym_6119 (Fin g) 4) : aux_sym_8435 Ω 256 fun a => aux_sym_317 4 Ω (4 • a) b := by
  obtain ⟨f, hf, e⟩ := h.aux_sym_5811.aux_sym_79 h (aux_sym_283 b)
  refine ⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩
  have h_step_16852 : ((4 : ℕ) : ℝ) • (4 • a) = (16 : ℝ) • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  simp only [aux_sym_317]
  rw [h_step_16852, e, Prod.smul_fst, complex_eq_lem_32, complex_eq_lem_304, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  congr 2
  push_cast; ring

end AuxNs4304.AuxNs98.AuxNs6242
