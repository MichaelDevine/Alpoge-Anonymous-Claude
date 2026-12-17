import Proofs.MvPolynomial.MvpolyPolyMatrix192
import Proofs.MvPolynomial.MvpolyPolyLinearMap12
set_option autoImplicit false
namespace aux_sym_4729.AuxNs475.AuxNs2808

theorem aux_sym_7138 : AuxNs3054 := fun _ L f B hf hb => mvpoly_complex_le_lem_21 L f B hf hb

theorem aux_sym_62 : aux_sym_605 := fun n K => by
  obtain ⟨m0, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := aux_lem_805 n K
  obtain ⟨p, h1, h2, h3⟩ := aux_sym_5071 n K (aux_sym_225 m0) m1 aux_sym_1112 aux_sym_9946 aux_sym_3185
  refine ⟨p, h1, h2, fun g B hd h0 hb z hz hr => ?_⟩
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hb 0 (by simp) (by simp; positivity))
  have hq : ((((n + K + 9) ^ 2) ^ (n + K + 9) ^ 2 : ℕ) : ℝ) ^ 13 ≤ (aux_sym_8248 3 (n + K + 9) : ℕ) := by
    rw [← Nat.cast_pow, Nat.cast_le]; exact aux_sym_373 (by omega)
  obtain ⟨h4, h5⟩ := h3 g B hd.differentiableOn h0 hb z hz hr
  exact ⟨h4.trans (mul_le_mul_of_nonneg_right hq hB),
    h5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hB) (Real.exp_pos _).le)⟩

end aux_sym_4729.AuxNs475.AuxNs2808
