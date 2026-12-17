import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrankExists4
import Proofs.Topology.TendstoNhdsFilterLe14

namespace AuxNs4304.AuxNs98

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Height Module aux_sym_1701

open private complex_sum_ne_zero_lem_3 from Proofs.NumberField.NumberFieldMatrixFinrankExists4

namespace AuxNs560

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {a : V (Fin g)} {L : Type} [Field L] [NumberField L]
  {i : L →+* ℂ} {y : ℕ → aux_sym_6119 (Fin g) N → L}

theorem aux_le_lem_4239 (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N)
    (hy : ∀ j, AuxNs352 i (y j) (aux_sym_296 N Ω (j • a))) : ∃ C : ℝ, ∀ m n, n ≤ m →
      logHeight (y (m + n)) + logHeight (y (m - n)) ≤ 2 * logHeight (y m) + 2 * logHeight (y n) + C := by
  obtain ⟨w, hw, rel⟩ := complex_sum_ne_zero_lem_3 h N₀ hN
  choose κ aux_sym_6518 hκ using hy
  have val (j b) : aux_sym_296 N Ω (j • a) b = κ j * i (y j b) := congrFun (hκ j) b
  have ne (j) : y j ≠ 0 := fun e => aux_ne_zero_lem_1156 h (even_iff_two_dvd.2 (.trans (by decide) hN)) N₀ (j • a)
    (funext fun b => by rw [val, e, Pi.zero_apply, map_zero, mul_zero, Pi.zero_apply])
  have zero (b) : aux_sym_296 N Ω 0 b = κ 0 * i (y 0 b) := by rw [← val, zero_smul]
  let z : aux_sym_6119 (Fin g) N → L := fun b => y 0 (w b)
  have z₀ (b) : z b ≠ 0 := fun e => hw b (by rw [zero, show y 0 (w b) = 0 from e, map_zero, mul_zero])
  have cancel (j) : y j * z * z⁻¹ = y j := funext fun b => mul_inv_cancel_right₀ (z₀ b) _
  have ne' (j) : y j * z ≠ 0 := fun e => ne j (by rw [← cancel, e, zero_mul])
  have pair (j) : (fun t : aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N => y j t.1 * y j t.2) ≠ 0 :=
    (Function.ne_iff.1 (ne j)).elim fun b hb => Function.ne_iff.2 ⟨(b, b), mul_ne_zero hb hb⟩
  refine ⟨2 * logHeight z⁻¹ + Fintype.card (aux_sym_6119 (Fin g) 2) * finrank ℚ L, fun m n hnm => ?_⟩
  have k := finrank_card_le_of_ring_hom_lem (δ := aux_sym_6119 (Fin g) 2) i
    (X := fun b : aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N => (y (m + n) * z) b.1 * (y (m - n) * z) b.2)
    (Y := fun t : (aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N) × aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) N =>
      y n t.1.1 * y n t.1.2 * (y m t.2.1 * y m t.2.2))
    ((Function.ne_iff.1 (pair n)).elim fun s hs => (Function.ne_iff.1 (pair m)).elim fun t ht =>
      Function.ne_iff.2 ⟨(s, t), mul_ne_zero hs ht⟩)
    (c := 2 ^ g * (κ (m + n) * κ 0 * (κ (m - n) * κ 0)) / (κ n * κ n * (κ m * κ m)))
    (by simp [aux_sym_6518]) fun b => by
      obtain ⟨u, t, hu, e⟩ := rel (m • a) (n • a) b
      rw [← add_smul, sub_eq_iff_eq_add.2 (by rw [← add_smul, Nat.sub_add_cancel hnm] :
        m • a = (m - n) • a + n • a)] at e
      simp only [val, zero] at e
      refine ⟨u, t, hu, ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff (by simp [aux_sym_6518]), Finset.sum_mul]
      simp only [Pi.mul_apply, map_mul, z]
      exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))
  rw [logHeight_fun_mul_eq (ne' _) (ne' _), logHeight_fun_mul_eq (pair n) (pair m),
    logHeight_fun_mul_eq (ne _) (ne _), logHeight_fun_mul_eq (ne _) (ne _)] at k
  have k₁ (j) : logHeight (y j) ≤ logHeight (y j * z) + logHeight z⁻¹ :=
    (congrArg _ (cancel j).symm).trans_le (logHeight_mul_le _ _)
  linarith [k₁ (m + n), k₁ (m - n)]

end AuxNs560

theorem aux_sym_9052 : AuxNs560 := by
  intro g N Ω a L _ _ i y h N₀ hN hy
  obtain ⟨C, par⟩ := AuxNs560.aux_le_lem_4239 h N₀ hN hy
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) hN)
  exact AuxNs560.tendsto_nhds_exists_lem_9 (C := C) (D := 3 * logHeight (y 0) + 4 ^ g * finrank ℚ L) par fun j =>
    by linarith [finrank_le_of_matrix_ring_hom_lem h N₀ even (hy j) (mul_smul 2 j a ▸ hy (2 * j)) (zero_smul ℕ a ▸ hy 0)]

end AuxNs4304.AuxNs98
