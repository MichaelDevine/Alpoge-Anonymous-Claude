import Proofs.Polynomial.PolyMatrixComplexLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388.aux_sym_7910
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix Complex Metric K Function
open aux_sym_10665 (aux_decl_156 aux_sym_364)
open H (aux_sym_192)
variable {F : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_1524 : N.auxDef_11238) (cn : aux_sym_10665.auxDef_10560) (aux_sym_6249 : aux_sym_10665.aux_sym_4547) (g : AuxStruct114 F)

include aux_sym_1524 cn aux_sym_6249 g

theorem aux_sym_6938 (aux_sym_1945 : AuxNs1785 F) (cN : aux_sym_2962 F) (co : auxDef_10560 F) : auxDef_2474 (aux_sym_8270 F) := fun D R b s l k f σ h m y hy => by
  obtain ⟨γ, i, a, aux_sym_741, q⟩ := aux_sym_1945.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a aux_sym_741
  have u := aux_sym_298.aux_sym_9507.aux_lem_7335 i
  have aux_sym_2778 := (n.sys y hy γ u q).trans (norm_le_lem_228 (aux_sym_6 g s 2))
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, -, aux_sym_2926, e⟩ := aux_sym_6377 aux_sym_1524 cn aux_sym_6249 n (aux_sym_6 g s 2) (aux_sym_6 g s 6) hx h fun y u => m y (aux_lem_19794 (aux_le_lem_3286 g l) u)
  have aux_sym_7167 := (aux_sym_4731 n hx im).1.trans (le_of_norm_lem_14 ((norm_le_lem_281 t).trans (((n.ht x hx t t0 _ tr).2.trans (norm_le_lem_228 (aux_sym_6 g s 2))).trans
    (le_of_norm_lem_14 aux_sym_2778 (aux_sym_6 g s 6)))) (aux_sym_6 g s 10))
  replace aux_sym_2926 := (aux_sym_2926 _ (complex_dist_mem_lem_10 im)).1
  replace e := e _ _ im tr
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have aux_sym_4350 : aux_decl_156 D y ≤ ‖D.aux_sym_9256 (aux_sym_364 D γ) y‖ := (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg ‖D.aux_sym_9256 (aux_sym_364 D γ) y‖, (c0 y hy).1, (c0 y hy).2.1, (c0 _ tr.1).2.1, (aux_sym_10665.P.aux_sym_8275 cn u hy).2.2]) (norm_nonneg _)).2
  have c1 : (1 : ℝ) ≤ (F^[6] R : ℕ) := Nat.one_le_cast.2 (aux_sym_6 g s 6)
  have h_step_6593 : 0 ≤ σ := (mul_nonneg_iff_of_pos_right (by positivity)).1 ((norm_nonneg _).trans aux_sym_2926)
  have p := @aux_lt_lem_489 (F^[2] R) _ _ y
  have p' := @aux_lt_lem_489 (F^[10] R) _ _ y
  rw [h.2 γ i y hy, norm_mul, norm_pow, mul_comm] at e
  calc _ ≤ _ := aux_sym_2354 (k := k) (((co.at g s 0 2).1 y hy).2.1.trans (mul_le_mul_of_nonneg_left aux_sym_4350 p.le)) (norm_nonneg (f y))
    _ ≤ σ * (F^[6] R : ℕ) ^ k * aux_sym_68 (F^[10] R) y ^ k * aux_sym_68 (F^[2] R) y ^ k := by rw [aux_sym_364, e]; gcongr
    _ = σ * ((F^[6] R : ℕ) * aux_sym_68 (F^[10] R) y * aux_sym_68 (F^[2] R) y) ^ k := by ring
    _ ≤ σ * aux_sym_68 b y ^ k := by
      gcongr
      exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (aux_le_lem_5865 (aux_sym_6 g s 6)) p'.le).trans (aux_lem_1213 (aux_sym_6 g s 11))) p.le).trans
        (aux_lem_1213 ((aux_sym_6 g s 12).trans (aux_le_lem_3286 g l)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_le_lem_1824 k.le_succ) h_step_6593

end aux_sym_4729.aux_sym_3388.aux_sym_7910
