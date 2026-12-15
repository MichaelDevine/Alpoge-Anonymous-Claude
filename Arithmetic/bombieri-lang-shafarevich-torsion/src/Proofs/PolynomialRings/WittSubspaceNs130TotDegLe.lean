import Proofs.WittSubspace.WittSubspaceNs130Data2

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace CoreArithmeticNs190

theorem tot_deg_le_of_mvpoly_poly_lem_278 (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have h_log_height_hyp : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have h_step_hyp_26740 : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have h_le_hyp_1842 : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have h_le_hyp_10968 : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 + (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans h_le_hyp_10968 (Nat.le_mul_of_pos_right _ h_step_hyp_26740)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ h_le_hyp_1842) h_log_height_hyp
    _ = (s * h) ^ 10 := by ring

end CoreArithmeticNs190

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

theorem polynomial_rings_le_lem_754 : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.mvpoly_poly_sum_mem_lem_30]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem polynomial_rings_le_lem_678 : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.polynomial_rings_le_lem_754
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.prop_fld_1734

theorem polynomial_rings_le_lem_1676 :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.mvpoly_poly_sum_mem_lem_30]
  exact CoreArithmeticNs190.tot_deg_le_of_mvpoly_poly_lem_278 D.N D.n D.k D.t D.H D.len

theorem polynomial_rings_le_lem_606 {a : ℕ} (ha : a < D.len) :
    D.mvpolyPolyMvpolyDef_354 (a + 1) + D.core_arithmetic_eq_lem_70 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.mvpolyPolyMvpolyDef_354 a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) = (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold mvpolyPolyMvpolyDef_354
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem polynomial_rings_le_lem_1636 {a : ℕ} (ha : a ≤ D.len) :
    D.mvpolyPolyMvpolyDef_354 a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.wittSubspaceDef_246 := by
  have hk : (D.N + 1) * D.k ≤ D.core_arithmetic_eq_lem_70 := by unfold core_arithmetic_eq_lem_70; nlinarith
  unfold mvpolyPolyMvpolyDef_354 wittSubspaceDef_246
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.core_arithmetic_eq_lem_70 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.core_arithmetic_eq_lem_70 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ D.len +
          D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.core_arithmetic_eq_lem_70 ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (D.len + 1) + D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (2 * D.len) + D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (2 * D.len) := by ring

theorem polynomial_rings_le_lem_1308 : (D.H + 2) ^ D.len * D.k ≤ D.mvpolyPolyMvpolyDef_354 D.len := by
  have hk : D.k ≤ D.core_arithmetic_eq_lem_70 := by unfold core_arithmetic_eq_lem_70; nlinarith
  unfold mvpolyPolyMvpolyDef_354
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.core_arithmetic_eq_lem_70]
  exact Nat.mul_le_mul_left _ hk

theorem polynomial_rings_le_lem_1612 {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.core_arithmetic_eq_lem_70 ≤ D.wittSubspaceDef_246 := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold wittSubspaceDef_246
  calc (D.H + 2) ^ (a + 1) * D.core_arithmetic_eq_lem_70 ≤ (D.H + 2) ^ (2 * D.len) * D.core_arithmetic_eq_lem_70 := Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.core_arithmetic_eq_lem_70) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (2 * D.len) := by ring

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130
