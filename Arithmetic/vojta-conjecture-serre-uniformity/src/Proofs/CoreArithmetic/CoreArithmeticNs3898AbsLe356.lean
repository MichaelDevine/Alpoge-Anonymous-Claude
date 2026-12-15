import Proofs.SchemesCurves.CoreArithmeticNs1558ArtinGalois40
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

namespace Arithmetic2.CoreArithmeticNs1558.CoreArithmeticNs3898
open Arithmetic2.V.SharpForm

theorem abs_le_lem_356 (n : ℕ) : 2 * n ≤ 2 ^ n := by
  rcases n with _ | n
  · simp
  · have h : n < 2 ^ n := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem core_arithmetic_le_lem_2588 (g : ℕ) : schemesCurvesDef_834 g ≤ inj_exists_of_matrix_lem g := by
  have h : schemesCurvesDef_834 g < 2 ^ schemesCurvesDef_834 g := Nat.lt_two_pow_self
  show schemesCurvesDef_834 g ≤ 2 ^ (schemesCurvesDef_834 g + 1)
  rw [pow_succ]
  omega

theorem core_arithmetic_le_lem_786 (g : ℕ) : (artinGaloisDef_40 g + sumDef_256 (g + 1) 2) ^ 2 ≤ schemesCurvesDef_834 g := by
  show _ ≤ 2 ^ 2 ^ (artinGaloisDef_40 g + sumDef_256 (g + 1) 2)
  generalize artinGaloisDef_40 g + sumDef_256 (g + 1) 2 = U
  have h1 : U ≤ 2 ^ U := Nat.lt_two_pow_self.le
  calc U ^ 2 ≤ (2 ^ U) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 2 ^ (U * 2) := (pow_mul 2 U 2).symm
    _ ≤ 2 ^ 2 ^ U := Nat.pow_le_pow_right two_pos (by have := abs_le_lem_356 U; omega)

theorem core_arithmetic_le_lem_1082 (g : ℕ) : g + 1 + sumDef_256 (g + 1) 4 ≤ inj_exists_of_matrix_lem g ∧ artinGaloisDef_40 g + sumDef_256 (g + 1) 3 ≤ inj_exists_of_matrix_lem g ∧
    g + 2 + sumDef_256 (g + 1) 1 + sumDef_256 (g + 1) 1 ≤ inj_exists_of_matrix_lem g ∧ g + 1 + sumDef_256 (g + 1) 1 ≤ artinGaloisDef_40 g := by
  have hU := (core_arithmetic_le_lem_786 g).trans (core_arithmetic_le_lem_2588 g)
  have hc : ∀ k, sumDef_256 (g + 1) k = (1000 * (g + 2)) ^ k := fun k => rfl
  have hl : artinGaloisDef_40 g = 10 ^ 10 * (g + 2) ^ 2 := rfl
  rw [hc, hl] at hU
  rw [hc, hc, hc, hl]
  rw [pow_one]
  generalize inj_exists_of_matrix_lem g = r at hU
  generalize hx : g + 2 = x at hU ⊢
  have hd : g + 1 + 1000 * x ≤ 10 ^ 10 * x ^ 2 :=
    calc g + 1 + 1000 * x ≤ 1001 * x := by omega
      _ ≤ 10 ^ 10 * x := Nat.mul_le_mul_right x (by norm_num)
      _ ≤ 10 ^ 10 * x ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero x)
  have hq : x ≤ 10 ^ 10 * x ^ 2 := by omega
  have complex_analytic_lt_lem_12 : (1000 * x) ^ 3 ≤ (1000 * x) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_hyp_27294 : 1000 * x ≤ (1000 * x) ^ 2 := Nat.le_self_pow two_ne_zero _
  have h4 : (1000 * x) ^ 4 = ((1000 * x) ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h4] at complex_analytic_lt_lem_12 ⊢
  generalize (1000 * x) ^ 3 = core_arithmetic_ne_zero_lem_70 at complex_analytic_lt_lem_12 ⊢
  generalize (1000 * x) ^ 2 = p at h_step_hyp_27294 complex_analytic_lt_lem_12 hU ⊢
  generalize 10 ^ 10 * x ^ 2 = q at hq hd hU ⊢
  generalize 1000 * x = y at h_step_hyp_27294 hd ⊢
  have hsq : (q + p) ^ 2 = q * q + 2 * (q * p) + p * p := by ring
  have h_step_hyp_62604 : q ≤ q * q := Nat.le_mul_self q
  have hpq : p ≤ q * p := Nat.le_mul_of_pos_left p (by omega)
  rw [sq] at complex_analytic_lt_lem_12
  rw [hsq] at hU
  refine ⟨?_, ?_, ?_, hd⟩
  · rw [sq]; linarith
  · linarith
  · linarith

theorem polynomial_rings_le_lem_994 {g m : ℕ} (hm : m ≤ g) : (size (artinGaloisDef_40 g) + 2) ^ (m + 3) ≤ schemesCurvesDef_834 g := by
  have hc : g + 3 ≤ sumDef_256 (g + 1) 2 :=
    calc g + 3 ≤ 1000 * (g + 1 + 1) := by omega
      _ ≤ (1000 * (g + 1 + 1)) ^ 2 := Nat.le_self_pow two_ne_zero _
  have norm_le_lem_26 := abs_le_lem_356 (sumDef_256 (g + 1) 2)
  show (2 ^ 2 ^ artinGaloisDef_40 g + 2) ^ (m + 3) ≤ 2 ^ 2 ^ (artinGaloisDef_40 g + sumDef_256 (g + 1) 2)
  generalize sumDef_256 (g + 1) 2 = c at hc norm_le_lem_26
  generalize artinGaloisDef_40 g = L
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hS : 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    have : 2 ^ 1 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos hL
    rw [pow_succ]
    omega
  calc (2 ^ 2 ^ L + 2) ^ (m + 3) ≤ (2 ^ (2 ^ L + 1)) ^ (m + 3) := Nat.pow_le_pow_left hS _
    _ = 2 ^ ((2 ^ L + 1) * (m + 3)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ 2 ^ (L + c) := by
      refine Nat.pow_le_pow_right two_pos ?_
      rw [pow_add]
      calc (2 ^ L + 1) * (m + 3) ≤ (2 * 2 ^ L) * (g + 3) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ L * (2 * (g + 3)) := by ring
        _ ≤ 2 ^ L * 2 ^ c := Nat.mul_le_mul_left _ (by omega)

theorem core_arithmetic_le_lem_4222 (g n : ℕ) : schemesCurvesDef_834 g ≤ schemesCurvesDef_362 g n := Nat.le_add_right _ _

theorem core_arithmetic_le_lem_6108 (g n : ℕ) : 2 ^ (artinGaloisDef_40 g + sumDef_256 (g + 1) 2) ≤ schemesCurvesDef_362 g n := by
  have h : 2 ^ (artinGaloisDef_40 g + sumDef_256 (g + 1) 2) < 2 ^ 2 ^ (artinGaloisDef_40 g + sumDef_256 (g + 1) 2) := Nat.lt_two_pow_self
  exact h.le.trans (core_arithmetic_le_lem_4222 g n)

theorem core_arithmetic_le_lem_5234 (g : ℕ) : g ≤ size (artinGaloisDef_40 g) := by
  have h := (core_arithmetic_le_lem_1082 g).2.2.2
  exact (show g ≤ artinGaloisDef_40 g by omega).trans (abelian_heights_le_lem_18 _)

theorem core_arithmetic_le_lem_1064 {g s x : ℕ} (hs : s ≤ g) (hx : x ≤ 2 ^ schemesCurvesDef_834 g) : s + x ≤ inj_exists_of_matrix_lem g := by
  have h1 := (core_arithmetic_le_lem_1082 g).2.2.2
  have h2 := core_arithmetic_le_lem_786 g
  have h3 : artinGaloisDef_40 g ≤ (artinGaloisDef_40 g + sumDef_256 (g + 1) 2) ^ 2 :=
    (Nat.le_add_right _ _).trans (Nat.le_self_pow two_ne_zero _)
  have h4 : schemesCurvesDef_834 g < 2 ^ schemesCurvesDef_834 g := Nat.lt_two_pow_self
  show s + x ≤ 2 ^ (schemesCurvesDef_834 g + 1)
  rw [pow_succ]
  omega

theorem core_arithmetic_le_lem_4714 {g s m : ℕ} (hs : s ≤ g) (hm : m ≤ g) : s + s ^ m ≤ inj_exists_of_matrix_lem g := by
  refine core_arithmetic_le_lem_1064 hs ?_
  have hg := core_arithmetic_le_lem_5234 g
  calc s ^ m ≤ (size (artinGaloisDef_40 g) + 2) ^ m := Nat.pow_le_pow_left (by omega) m
    _ ≤ (size (artinGaloisDef_40 g) + 2) ^ (m + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ schemesCurvesDef_834 g := polynomial_rings_le_lem_994 hm
    _ ≤ 2 ^ schemesCurvesDef_834 g := Nat.lt_two_pow_self.le

theorem artin_galois_le_lem_590 (g n : ℕ) : (n + 1) * size (g + 1 + sumDef_256 (g + 1) 3) ≤ 2 ^ schemesCurvesDef_362 g n := by
  have hA : g + 1 + sumDef_256 (g + 1) 3 ≤ 2 ^ (artinGaloisDef_40 g + sumDef_256 (g + 1) 2) := by
    have hU : 3003 * (g + 2) ≤ artinGaloisDef_40 g + sumDef_256 (g + 1) 2 := by
      show 3003 * (g + 2) ≤ 10 ^ 10 * (g + 2) ^ 2 + (1000 * (g + 2)) ^ 2
      generalize g + 2 = x
      have h2 : x ≤ x ^ 2 := Nat.le_self_pow two_ne_zero x
      ring_nf
      omega
    calc g + 1 + sumDef_256 (g + 1) 3 ≤ (1001 * (g + 2)) ^ 3 := by
          show g + 1 + (1000 * (g + 2)) ^ 3 ≤ _
          generalize hx : g + 2 = x
          have h3 : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
          ring_nf
          omega
      _ ≤ (2 ^ (1001 * (g + 2))) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
      _ = 2 ^ (1001 * (g + 2) * 3) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (artinGaloisDef_40 g + sumDef_256 (g + 1) 2) :=
        Nat.pow_le_pow_right two_pos (by rw [show 1001 * (g + 2) * 3 = 3003 * (g + 2) by ring]; exact hU)
  have hn : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hs : size (g + 1 + sumDef_256 (g + 1) 3) ≤ 2 ^ schemesCurvesDef_834 g := by
    show 2 ^ 2 ^ (g + 1 + sumDef_256 (g + 1) 3) ≤ 2 ^ 2 ^ 2 ^ (artinGaloisDef_40 g + sumDef_256 (g + 1) 2)
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hA)
  show _ ≤ 2 ^ (schemesCurvesDef_834 g + (Nat.log 2 (n + 1) + 1))
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul hs hn.le

end Arithmetic2.CoreArithmeticNs1558.CoreArithmeticNs3898
