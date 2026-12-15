import Proofs.CombinatoricsGraph.LevelSevenIdealSumIdeal

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070
open Classical Arithmetic2.ArtinGaloisNs304 Equiv

namespace CoreArithmeticNs2120

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem core_arithmetic_eq_zero_lem_898 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : artinGaloisDef_26 D (a / b) = artinGaloisDef_26 D a - artinGaloisDef_26 D b := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  try ring

theorem core_arithmetic_eq_zero_lem_820 {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) :
    u 0 * artinGaloisDef_26 D (u 0) + u 1 * artinGaloisDef_26 D (u 1) + u 2 * artinGaloisDef_26 D (u 2) + u 3 * artinGaloisDef_26 D (u 3) = 0 := by
  have e : ∀ i, u i * artinGaloisDef_26 D (u i) = D (u i) := fun i => by
    unfold artinGaloisDef_26
    field_simp [hu.ne i]
  simp only [e]
  have h := congrArg D hu.eq
  rw [map_sum, Fin.sum_univ_four, map_zero] at h
  exact h

theorem norm_sum_eq_lem_14 (w : Valuation F Γ) {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp
  rw [core_arithmetic_eq_zero_lem_898 D (hu.ne i) (hu.ne i), sub_self]
  simp

theorem core_arithmetic_eq_lem_15674 (w : Valuation F Γ) {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [core_arithmetic_eq_zero_lem_898 D (hu.ne i) (hu.ne j), core_arithmetic_eq_zero_lem_898 D (hu.ne j) (hu.ne i)]
  have : artinGaloisDef_26 D (u j) - artinGaloisDef_26 D (u i) = -(artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) := by ring
  rw [this]
  simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg]
  rw [mul_comm (w (u i)) (w (u j))]

theorem core_arithmetic_le_lem_1456 (w : Valuation F Γ) {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (h_ne_zero_hyp_410 : pp D w u 0 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u) (h13 : pp D w u 1 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u)
    (h_ne_hyp_266 : pp D w u 0 2 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u) (h12 : pp D w u 1 2 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
  have matrix_linear_le_lem_662 : pp D w u 0 1 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := le_max_right _ _
  have core_arithmetic_eq_lem_7230 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j, pp D w u i j ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
    intro i j
    rcases core_arithmetic_eq_lem_7230 i with rfl | rfl | rfl | rfl <;> rcases core_arithmetic_eq_lem_7230 j with rfl | rfl | rfl | rfl <;>
      first
      | assumption
      | (rw [norm_sum_eq_lem_14 D w hu]; exact zero_le')
      | rwa [core_arithmetic_eq_lem_15674 D w hu]
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  exact Finset.sup_le fun c _ => key c.1 c.2

theorem matrix_linear_prop_of_matrix_lem {N P Q R S X Y Z : Γ} (hN : N ≠ 0) (hP : P ≤ N) (hQ : Q ≤ N) (hR : R ≤ N)
    (hS : S ≤ N) (h : N * X ≤ max (Q * Y) (R * Z)) :
    P * S * X ^ 7 / N ^ 2 ≤ max (P * Q * Y ^ 7 / N ^ 2) (R * S * Z ^ 7 / N ^ 2) := by
  have val_fld_5110 : (0 : Γ) < N ^ 7 := pow_pos (zero_lt_iff.2 hN) 7
  have h_eq_hyp_1326 : P * S * X ^ 7 ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) := by
    rw [← mul_le_mul_iff_right₀ val_fld_5110]
    rcases le_total (R * Z) (Q * Y) with hc | hc
    · rw [max_eq_left hc] at h
      have val_fld_1256 : S * Q ^ 6 ≤ N ^ 7 := by
        calc S * Q ^ 6 ≤ N * N ^ 6 := mul_le_mul' hS (pow_le_pow_left' hQ 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (Q * Y) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (P * Q * Y ^ 7) * (S * Q ^ 6) := by
          rw [mul_pow, show Q ^ 7 = Q * Q ^ 6 from pow_succ' Q 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (P * Q * Y ^ 7) * N ^ 7 := mul_le_mul' le_rfl val_fld_1256
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_left _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
    · rw [max_eq_right hc] at h
      have hPR : P * R ^ 6 ≤ N ^ 7 := by
        calc P * R ^ 6 ≤ N * N ^ 6 := mul_le_mul' hP (pow_le_pow_left' hR 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (R * Z) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (R * S * Z ^ 7) * (P * R ^ 6) := by
          rw [mul_pow, show R ^ 7 = R * R ^ 6 from pow_succ' R 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' le_rfl hPR
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_right _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
  rcases le_max_iff.1 h_eq_hyp_1326 with hm | hm
  · exact le_max_of_le_left (div_le_div_of_nonneg_right hm zero_le')
  · exact le_max_of_le_right (div_le_div_of_nonneg_right hm zero_le')

end CoreArithmeticNs2120

theorem CoreArithmeticNs2120 : IsCombinatoricsGraphLtPred4 := by
  intro K F _ _ _ _ _ D u hu w hn
  have hx : ∀ i j, artinGaloisDef_26 D (u i / u j) = artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j) :=
    fun i j => CoreArithmeticNs2120.core_arithmetic_eq_zero_lem_898 D (hu.ne i) (hu.ne j)
  have e1 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have e2 := CoreArithmeticNs2120.core_arithmetic_eq_zero_lem_820 D hu
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : norm_le_lem w u ≠ 0 := fun h0 =>
    (Valuation.ne_zero_iff w).2 (hu.ne 0) (le_antisymm (h0 ▸ hle 0) zero_le')
  constructor
  · by_contra hlt
    have hs : w (u 0 + u 1) = norm_le_lem w u :=
      le_antisymm ((Valuation.map_add w _ _).trans (max_le (hle 0) (hle 1))) (not_lt.1 hlt)
    have core_arithmetic_lt_lem_330 : ∀ {x a b : F}, (u 0 + u 1) * x = a - b → norm_le_lem w u * w x ≤ max (w a) (w b) := by
      intro x a b h
      rw [← hs, ← Valuation.map_mul, h]
      exact Valuation.map_sub w a b
    have h_step_hyp_47420 := core_arithmetic_lt_lem_330 (x := artinGaloisDef_26 D (u 0 / u 3)) (a := u 1 * artinGaloisDef_26 D (u 0 / u 1))
      (b := u 2 * artinGaloisDef_26 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - artinGaloisDef_26 D (u 3) * e1)
    have matrixDef_610 := core_arithmetic_lt_lem_330 (x := artinGaloisDef_26 D (u 1 / u 3)) (a := u 0 * -artinGaloisDef_26 D (u 0 / u 1))
      (b := u 2 * artinGaloisDef_26 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - artinGaloisDef_26 D (u 3) * e1)
    have h_step_hyp_56754 := core_arithmetic_lt_lem_330 (x := artinGaloisDef_26 D (u 0 / u 2)) (a := u 1 * artinGaloisDef_26 D (u 0 / u 1))
      (b := u 3 * -artinGaloisDef_26 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - artinGaloisDef_26 D (u 2) * e1)
    have matrix_linear_eq_zero_lem_1566 := core_arithmetic_lt_lem_330 (x := artinGaloisDef_26 D (u 1 / u 2)) (a := u 0 * -artinGaloisDef_26 D (u 0 / u 1))
      (b := u 3 * -artinGaloisDef_26 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - artinGaloisDef_26 D (u 2) * e1)
    simp only [Valuation.map_mul, Valuation.map_neg] at h_step_hyp_47420 matrixDef_610 h_step_hyp_56754 matrix_linear_eq_zero_lem_1566
    have core_arithmetic_eq_lem_1894 : pp D w u 0 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
      have := CoreArithmeticNs2120.matrix_linear_prop_of_matrix_lem hN (hle 0) (hle 1) (hle 2) (hle 3) h_step_hyp_47420
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have h_step_hyp_13354 : pp D w u 1 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
      have := CoreArithmeticNs2120.matrix_linear_prop_of_matrix_lem hN (hle 1) (hle 0) (hle 2) (hle 3) matrixDef_610
      rw [mul_comm (w (u 1)) (w (u 0))] at this
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have h_le_hyp_4778 : pp D w u 0 2 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
      have := CoreArithmeticNs2120.matrix_linear_prop_of_matrix_lem hN (hle 0) (hle 1) (hle 3) (hle 2) h_step_hyp_56754
      rw [mul_comm (w (u 3)) (w (u 2))] at this
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have matrix_linear_iff_lem_1236 : pp D w u 1 2 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
      have := CoreArithmeticNs2120.matrix_linear_prop_of_matrix_lem hN (hle 1) (hle 0) (hle 3) (hle 2) matrix_linear_eq_zero_lem_1566
      rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    exact absurd (CoreArithmeticNs2120.core_arithmetic_le_lem_1456 D w hu core_arithmetic_eq_lem_1894 h_step_hyp_13354 h_le_hyp_4778 matrix_linear_iff_lem_1236) (not_le.2 hn)
  · intro core_arithmetic_eq_lem_7230
    by_contra hlt
    rw [not_lt] at hlt
    have mono : ∀ i j k l, w (u i) = w (u k) → w (u j) = w (u l) →
        w (artinGaloisDef_26 D (u i / u j)) ≤ w (artinGaloisDef_26 D (u k / u l)) → pp D w u i j ≤ pp D w u k l := by
      intro i j k l hik hjl h
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      rw [hik, hjl]
      exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) zero_le'
    have matrix_linear_le_lem_662 : pp D w u 0 1 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := le_max_left _ _
    have h23 : pp D w u 2 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := le_max_right _ _
    have hw : ∀ i j, w (u i) = w (u j) := fun i j => (core_arithmetic_eq_lem_7230 i).trans (core_arithmetic_eq_lem_7230 j).symm
    have core_arithmetic_le_lem_4026 : w (artinGaloisDef_26 D (u 1 / u 3)) ≤ w (artinGaloisDef_26 D (u 0 / u 1)) := by
      have : artinGaloisDef_26 D (u 1 / u 3) = artinGaloisDef_26 D (u 0 / u 3) - artinGaloisDef_26 D (u 0 / u 1) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le hlt le_rfl)
    have h_step_hyp_33940 : w (artinGaloisDef_26 D (u 0 / u 2)) ≤ max (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 2 / u 3))) := by
      have : artinGaloisDef_26 D (u 0 / u 2) = artinGaloisDef_26 D (u 0 / u 3) - artinGaloisDef_26 D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max hlt le_rfl)
    have core_arithmetic_le_lem_3762 : w (artinGaloisDef_26 D (u 1 / u 2)) ≤ max (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 2 / u 3))) := by
      have : artinGaloisDef_26 D (u 1 / u 2) = artinGaloisDef_26 D (u 1 / u 3) - artinGaloisDef_26 D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max core_arithmetic_le_lem_4026 le_rfl)
    have pick : ∀ i j, w (artinGaloisDef_26 D (u i / u j)) ≤ max (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 2 / u 3))) →
        pp D w u i j ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
      intro i j h
      rcases le_max_iff.1 h with h | h
      · exact (mono i j 0 1 (hw i 0) (hw j 1) h).trans matrix_linear_le_lem_662
      · exact (mono i j 2 3 (hw i 2) (hw j 3) h).trans h23
    exact absurd (CoreArithmeticNs2120.core_arithmetic_le_lem_1456 D w hu (pick 0 3 (le_max_of_le_left hlt))
      (pick 1 3 (le_max_of_le_left core_arithmetic_le_lem_4026)) (pick 0 2 h_step_hyp_33940) (pick 1 2 core_arithmetic_le_lem_3762)) (not_le.2 hn)

end Arithmetic2.LevelSeven
