module
public import Proofs.AbelianHeights.SharpFormMatrixLinearValues
public import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Fintype (card)

namespace PolynomialRingsNs2048

theorem card_supp_le_of_mvpoly_poly_lem_30 {ι : Type} [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ)
    (h : P.totalDegree ≤ D) : P.support.card ≤ (D + 1) ^ card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases core_arithmetic_eq_lem_15176 : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) core_arithmetic_eq_lem_15176
      · simp [Finsupp.notMem_support_iff.mp core_arithmetic_eq_lem_15176]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ card ι := by simp

theorem exp_le_of_mvpoly_poly_lem {ι : Type} [Fintype ι] {D : ℕ} {t : ℝ} (P : MvPolynomial ι ℤ)
    (hD : P.totalDegree ≤ D) (ht : ∀ e, Arithmetic2.artinGaloisDef (P.coeff e) ≤ t) :
    (mvpolyPolySuppDef_48 P : ℝ) ≤ (((D + 1) ^ card ι : ℕ) : ℝ) * Real.exp t := by
  have hc : ∀ e, (((P.coeff e).natAbs : ℕ) : ℝ) ≤ Real.exp t := by
    intro e
    have h1 : (((P.coeff e).natAbs : ℕ) : ℝ) ≤ max 1 |((P.coeff e : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact le_max_right _ _
    refine h1.trans ?_
    rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact Real.exp_le_exp.2 (ht e)
  unfold mvpolyPolySuppDef_48
  rw [Nat.cast_sum]
  calc (∑ e ∈ P.support, (((P.coeff e).natAbs : ℕ) : ℝ)) ≤ ∑ _e ∈ P.support, Real.exp t :=
        Finset.sum_le_sum fun e _ => hc e
    _ = (P.support.card : ℝ) * Real.exp t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast card_supp_le_of_mvpoly_poly_lem_30 P hD

theorem log_le_lem_100 {c : ℤ} {Y S : ℕ} (hY : 1 ≤ Y) (hc : c.natAbs ≤ Y ^ S) :
    Arithmetic2.artinGaloisDef c ≤ S * Real.log Y := by
  unfold Arithmetic2.artinGaloisDef
  rw [← Real.log_pow]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le
  · exact one_le_pow₀ (by exact_mod_cast hY)
  · have h : (((c.natAbs : ℕ) : ℝ)) ≤ ((Y ^ S : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    push_cast at h
    exact h

theorem log_le_lem_998 (n : ℕ) : Real.log ((size n : ℝ) + 1) ≤ 2 ^ (n + 1) := by
  have h0 : size n + 1 ≤ 2 ^ (2 ^ n + 1) := by
    unfold size; rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ n); omega
  have h1 : (size n : ℝ) + 1 ≤ (2 : ℝ) ^ (2 ^ n + 1) := by exact_mod_cast h0
  have h2 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
  calc Real.log ((size n : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (2 ^ n + 1)) :=
        Real.log_le_log (by positivity) h1
    _ = ((2 ^ n + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ ((2 ^ n + 1 : ℕ) : ℝ) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ ≤ 2 ^ (n + 1) := by rw [mul_one]; exact_mod_cast h2

theorem polynomial_rings_le_lem_1026 {c : ℤ} {Q : ℕ} {J : ℝ} (hQ : 0 < Q) (h : (Q : ℝ) * Arithmetic2.artinGaloisDef c ≤ J) :
    Arithmetic2.artinGaloisDef c ≤ J / Q := by
  rw [le_div_iff₀ (by exact_mod_cast hQ)]
  linarith

theorem polynomial_rings_le_of_log_exp_lem {m S X N a n k : ℕ} {J : ℝ} {c : ℤ} (hX : 2 ≤ X) (hS : (0 : ℝ) < S)
    (hk : k ≤ a) (hc : c.natAbs ≤ max X N ^ S)
    (hN : (N : ℝ) ≤ (((size n + 1) ^ k : ℕ) : ℝ) * Real.exp (J / ((2 * (m + 1) * S : ℕ) : ℝ)))
    (matrix_eq_zero_lem_168 : ((m * S : ℕ) : ℝ) * (Real.log X + a * 2 ^ (n + 1)) ≤ J / 2) :
    (m : ℝ) * Arithmetic2.artinGaloisDef c ≤ J := by
  push_cast at hN matrix_eq_zero_lem_168
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have h_log_le_hyp_386 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h_lt_hyp_1466 : 0 ≤ J := by
    have : 0 ≤ (m : ℝ) * S * (Real.log X + a * 2 ^ (n + 1)) := by positivity
    linarith
  set t : ℝ := J / (2 * (m + 1) * S) with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by positivity
  set B : ℝ := ((size n : ℝ) + 1) ^ k * Real.exp t with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [(by positivity : (0 : ℝ) ≤ size n)])) (Real.one_le_exp matrix_linear_exists_lem_1318)
  have h_log_le_hyp_1170 : ((max X N : ℕ) : ℝ) ≤ X * B := by
    rw [Nat.cast_max]
    apply max_le <;> nlinarith
  have h_log_hyp_418 : Real.log (max X N : ℕ) ≤ Real.log X + a * 2 ^ (n + 1) + t := by
    have h_norm_lt_hyp_42 : (0 : ℝ) < X := by linarith
    have h3 : 0 ≤ Real.log ((size n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(by positivity : (0 : ℝ) ≤ size n)])
    have h1 := log_le_lem_998 n
    have h2 : (k : ℝ) ≤ a := by exact_mod_cast hk
    calc Real.log (max X N : ℕ) ≤ Real.log (X * B) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < max X N)) h_log_le_hyp_1170
      _ = Real.log X + k * Real.log ((size n : ℝ) + 1) + t := by
          rw [hB, Real.log_mul h_norm_lt_hyp_42.ne' (by positivity), Real.log_mul (by positivity)
            (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
          ring
      _ ≤ Real.log X + a * 2 ^ (n + 1) + t := by
          have : (k : ℝ) * Real.log ((size n : ℝ) + 1) ≤ a * 2 ^ (n + 1) :=
            mul_le_mul h2 h1 h3 (by positivity)
          linarith
  have combinatorics_graph_ne_zero_lem_98 := log_le_lem_100 (by omega : 1 ≤ max X N) hc
  have h_le_hyp_3550 : (m : ℝ) * S * t ≤ J / 2 := by
    rw [ht, show (m : ℝ) * S * (J / (2 * (m + 1) * S)) = m * J / (2 * (m + 1)) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (m : ℝ) * Arithmetic2.artinGaloisDef c ≤ m * (S * Real.log (max X N : ℕ)) :=
        mul_le_mul_of_nonneg_left combinatorics_graph_ne_zero_lem_98 hm0
    _ ≤ m * (S * (Real.log X + a * 2 ^ (n + 1) + t)) := by gcongr
    _ = m * S * (Real.log X + a * 2 ^ (n + 1)) + m * S * t := by ring
    _ ≤ J / 2 + J / 2 := add_le_add matrix_eq_zero_lem_168 h_le_hyp_3550
    _ = J := by ring

end PolynomialRingsNs2048

open PolynomialRingsNs2048 in
theorem polynomial_rings_exists_lem_454 : PolynomialRingsNs2048 := by
  intro hR h_ne_zero_hyp_538 𝒢 a X L n L' m J β _ y H hs hβ h_lt_hyp_154 h_le_hyp_7124 hn hX hy hind hH h_step_hyp_30148 zmodDef_48 matrix_eq_zero_lem_168
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = size (n + sumDef_256 a 1) := ⟨_, rfl⟩
  rw [← hS] at h_step_hyp_30148 matrix_eq_zero_lem_168
  set X' := max X (mvpolyPolySuppDef_48 H) with hX'
  have h_le_hyp_2154 : 2 ≤ X' := le_max_of_le_left hX
  have h_step_hyp_47216 : ConvexMeasurePermNs X' (size n) H :=
    ⟨h_step_hyp_30148.1, (le_max_right _ _).trans (Nat.le_self_pow (mvpoly_poly_le_lem_124 n).ne' _)⟩
  have h_step_hyp_18182 : ∀ b, 𝒢.MatrixLinearNs2330 X' n (y b) := fun b =>
    𝒢.polynomial_rings_le_lem_1544 (by omega) (le_max_left _ _) h_le_hyp_7124 (hy b)
  have hg : 𝒢.MatrixLinearNs2330 X' (n + sumDef_256 a 1) (aeval y H) :=
    (hR ℚ 𝒢 a X' n).2.2.2.1 β y H hs (h_lt_hyp_154.trans h_le_hyp_7124) h_le_hyp_2154 (matrix_linear_le_lem_138 hβ) h_step_hyp_18182 h_step_hyp_47216
  have hg0 : aeval y H ≠ 0 := by
    intro h0
    have mvpoly_poly_coeff_eq_lem_106 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
      apply hind
      rw [map_zero, MvPolynomial.aeval_map_algebraMap]
      exact h0
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [mvpoly_poly_coeff_eq_lem_106, map_zero]))
  obtain ⟨hgA, h_step_hyp_15664⟩ := mvpoly_poly_mem_lem_304 𝒢.z y (fun b => (hy b).1) H
  obtain ⟨p, hp0, hpdeg, hpc, h_step_hyp_45388⟩ :=
    h_ne_zero_hyp_538 ℚ 𝒢 X' (n + sumDef_256 a 1) (aeval y H) hgA hg0 (h_step_hyp_15664.trans zmodDef_48) hg.2
  rw [← hS] at hpdeg hpc
  refine ⟨p, hp0, ⟨hpdeg.trans (by rw [hS]; exact polynomial_rings_le_lem_1326 hn), fun e => ?_⟩, h_step_hyp_45388⟩
  have h_lt_hyp_2038 : (0 : ℝ) < S := by rw [hS]; exact_mod_cast mvpoly_poly_le_lem_124 _
  have hQ : 0 < 2 * (m + 1) * S := by rw [hS]; exact Nat.mul_pos (by omega) (mvpoly_poly_le_lem_124 _)
  exact polynomial_rings_le_of_log_exp_lem hX h_lt_hyp_2038 hβ (hpc e)
    (exp_le_of_mvpoly_poly_lem H h_step_hyp_30148.1 fun e' => polynomial_rings_le_lem_1026 hQ (h_step_hyp_30148.2 e')) matrix_eq_zero_lem_168

end Arithmetic2.V.SharpForm
