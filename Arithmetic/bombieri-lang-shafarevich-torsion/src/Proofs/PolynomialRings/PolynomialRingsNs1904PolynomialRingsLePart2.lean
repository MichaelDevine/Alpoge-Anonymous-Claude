module
public import Proofs.WittSubspace.PolynomialRingsNs1904Sum624

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat TensorProduct

private lemma polynomial_rings_le_lem_1752 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x k : ℕ} (hk : k ≤ x + 2) : (x + 2) ^ k ≤ G x :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 x)

private lemma polynomial_rings_le_lem_204 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  le_trans (by nlinarith) (polynomial_rings_le_lem_1752 hG (x := x) (k := 2) (by omega))

private lemma abs_le_lem_1174 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : 2 * x ^ 2 ≤ G x ∧ x ^ 3 ≤ G x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h := polynomial_rings_le_lem_1752 hG (x := x) (k := 3) (by omega)
    exact ⟨le_trans (by nlinarith) h, le_trans (Nat.pow_le_pow_left (by omega) 3) h⟩

private lemma abs_le_lem_1468 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : x ! ≤ G x :=
  (Nat.factorial_le_pow x).trans <| (Nat.pow_le_pow_left (by omega) x).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega : x ≤ x + 2)).trans (hG.2 x)

theorem polynomial_rings_le_lem_504 {G G' : ℕ → ℕ} (h_step_hyp_40434 : Lift G G') {g s N schemes_curves_prop_lem_1272 rank coreArithmeticDef_1082 N₀ : ℕ} (hgs : g ≤ s)
    (hN : N ∣ (G s)!) (h_step_hyp_23802 : schemes_curves_prop_lem_1272 ∣ (G s)!) (hrank : rank ≤ G s) (sumDef_264 : coreArithmeticDef_1082 ≤ G s) (hN₀ : N₀ ∣ N) :
    (g + rank) * (coreArithmeticDef_1082 + 2 + (g - 1)) ≤ G' s ∧
      max (max (sumDef_624 G s N schemes_curves_prop_lem_1272) (max N₀ N)) ((g + rank) * (coreArithmeticDef_1082 + 2 + (g - 1)) + s * s) ≤ G' s := by
  obtain ⟨hG, h_step_hyp_53004⟩ := h_step_hyp_40434
  have hle : ∀ x, x ≤ G x := fun x => by have := polynomial_rings_le_lem_204 hG x; omega
  have core_arithmetic_le_of_exp_norm_lem : ∀ {m n : ℕ}, m ≤ n → G^[m] s ≤ G^[n] s := fun h =>
    Function.monotone_iterate_of_id_le (fun x => hle x) h s
  have h_dvd_hyp_98 : G^[8] s ≤ G' s := (core_arithmetic_le_of_exp_norm_lem (by norm_num)).trans (h_step_hyp_53004 s)
  have core_arithmetic_eq_lem_15176 : 2 * G s + 2 ≤ G^[2] s := polynomial_rings_le_lem_204 hG (G s)
  have hs : s ≤ G s := hle s
  have hW : (g + rank) * (coreArithmeticDef_1082 + 2 + (g - 1)) ≤ G^[2] s * G^[2] s :=
    Nat.mul_le_mul (by omega) (by omega)
  have hss : s * s ≤ G^[2] s * G^[2] s := Nat.mul_le_mul (by omega) (by omega)
  have hWs : (g + rank) * (coreArithmeticDef_1082 + 2 + (g - 1)) + s * s ≤ G^[8] s := by
    have h3 : 2 * G^[2] s ^ 2 ≤ G^[3] s := (abs_le_lem_1174 hG (G^[2] s)).1
    calc _ ≤ G^[2] s * G^[2] s + G^[2] s * G^[2] s := Nat.add_le_add hW hss
      _ = 2 * G^[2] s ^ 2 := by ring
      _ ≤ G^[3] s := h3
      _ ≤ G^[8] s := core_arithmetic_le_of_exp_norm_lem (by norm_num)
  have hfac : 0 < (G s)! := Nat.factorial_pos _
  have h_abs_le_hyp_192 : N ≤ (G s)! := Nat.le_of_dvd hfac hN
  have h_le_hyp_10304 : schemes_curves_prop_lem_1272 ≤ (G s)! := Nat.le_of_dvd hfac h_step_hyp_23802
  have h_le_hyp_1950 : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h; exact hfac.ne' (zero_dvd_iff.1 hN)
  have h_le_hyp_7460 : N₀ ≤ N := Nat.le_of_dvd h_le_hyp_1950 hN₀
  have matrix_eq_lem_2288 : (G s)! ≤ G^[7] s := (abs_le_lem_1468 hG (G s)).trans (core_arithmetic_le_of_exp_norm_lem (by norm_num : 2 ≤ 7))
  have hc : G (2 * G (G (2 * G s ^ 2))) ≤ G^[6] s := by
    have h1 : 2 * G s ^ 2 ≤ G^[2] s := (abs_le_lem_1174 hG (G s)).1
    have h2 : G (G (2 * G s ^ 2)) ≤ G^[4] s := hG.1 (hG.1 h1)
    have h5 : 2 * G^[4] s ≤ G^[5] s := le_trans (by omega) (polynomial_rings_le_lem_204 hG (G^[4] s))
    exact hG.1 ((Nat.mul_le_mul_left 2 h2).trans h5)
  have hcf : (G (2 * G (G (2 * G s ^ 2))))! ≤ G^[7] s := (abs_le_lem_1468 hG _).trans (hG.1 hc)
  have h_step_hyp_26672 : sumDef_624 G s N schemes_curves_prop_lem_1272 ≤ G^[8] s := by
    have hy : G^[7] s ^ 3 ≤ G^[8] s := (abs_le_lem_1174 hG (G^[7] s)).2
    calc sumDef_624 G s N schemes_curves_prop_lem_1272 ≤ G^[7] s * G^[7] s * G^[7] s := by
          unfold sumDef_624
          exact Nat.mul_le_mul (Nat.mul_le_mul (h_abs_le_hyp_192.trans matrix_eq_lem_2288) (h_le_hyp_10304.trans matrix_eq_lem_2288)) hcf
      _ = G^[7] s ^ 3 := by ring
      _ ≤ G^[8] s := hy
  have h_le_hyp_11434 : (G s)! ≤ G^[8] s := matrix_eq_lem_2288.trans (core_arithmetic_le_of_exp_norm_lem (by norm_num))
  refine ⟨(le_trans (Nat.le_add_right _ _) hWs).trans h_dvd_hyp_98, ?_⟩
  exact (max_le (max_le h_step_hyp_26672 (max_le (h_le_hyp_7460.trans (h_abs_le_hyp_192.trans h_le_hyp_11434)) (h_abs_le_hyp_192.trans h_le_hyp_11434))) hWs).trans h_dvd_hyp_98

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
