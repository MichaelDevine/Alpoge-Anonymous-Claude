module

public import Proofs.Polynomial.PolyMatrixLogNe

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs4377

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 aux_sym_10207.aux_sym_4778

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem sum_eq_lem_889 (M : ℕ) (f : ℕ → Fin k → ℝ) :
    ∑ c : Fin k, ∑ n : Fin M, f n (F.aux_decl_47 c n) = ∑ w, ∑ n : Fin M, f n w :=
  calc ∑ c : Fin k, ∑ n : Fin M, f n (F.aux_decl_47 c n) = ∑ n : Fin M, ∑ c : Fin k, f n (F.aux_decl_47 c n) :=
        Finset.sum_comm
    _ = ∑ n : Fin M, ∑ w, f n w := Finset.sum_congr rfl fun n _ => sum_eq_lem_296 F (fun w => f n w) n
    _ = ∑ w, ∑ n : Fin M, f n w := Finset.sum_comm

theorem log_finset_mem_lem_2 (a : ℕ) :
    ∑ w, ∑ n : Fin (k * (2 * F.aux_sym_7579)), logFinsetSumDef_11 F a n w =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.aux_sym_7579)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n)) +
        (∑ w, F.aux_sym_2064 w) * (∑ n : Fin (k * (2 * F.aux_sym_7579)), (((n : ℕ) : ℝ) / k - 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n)) -
        ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.aux_sym_10288 v n := by
  have e : ∑ w, ∑ n : Fin (k * (2 * F.aux_sym_7579)), logFinsetSumDef_11 F a n w =
      ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.aux_sym_7579)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) * Real.log a +
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.aux_sym_7579)),
          (((n : ℕ) : ℝ) / k - 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) * F.aux_sym_2064 w -
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.aux_sym_7579)), ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            F.aux_sym_10288 v n := by
    simp only [logFinsetSumDef_11, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.aux_sym_7579)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) * Real.log a =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.aux_sym_7579)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h2 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.aux_sym_7579)),
      (((n : ℕ) : ℝ) / k - 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) * F.aux_sym_2064 w =
      (∑ w, F.aux_sym_2064 w) * ∑ n : Fin (k * (2 * F.aux_sym_7579)), (((n : ℕ) : ℝ) / k - 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun n _ => by ring
  have h3 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.aux_sym_7579)), ∑ v ∈ Finset.univ.erase w,
      (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        F.aux_sym_10288 v n =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.aux_sym_10288 v n := by
    calc _ = ∑ w : Fin k, ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.aux_sym_10288 v n :=
          Finset.sum_congr rfl fun w _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ v : Fin k, ∑ w ∈ Finset.univ.erase v,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.aux_sym_10288 v n :=
          Finset.sum_comm' fun w v => by simp [Finset.mem_erase, ne_comm]
      _ = _ := Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  rw [e, h1, h2, h3]

end aux_sym_10207.aux_sym_4778.AuxNs4377
