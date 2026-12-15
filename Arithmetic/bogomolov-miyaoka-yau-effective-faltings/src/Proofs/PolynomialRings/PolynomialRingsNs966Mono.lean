import Proofs.CombinatoricsGraph.MatrixLinearNs110ProdMem338
import Proofs.CoreArithmetic.MatrixLinearNs110MvpolyPolyEq
import Proofs.CombinatoricsGraph.MatrixLinearNs110MvpolyPolyCoeff
import Proofs.ArtinGalois.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLePart2
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLe
import Proofs.CombinatoricsGraph.MatrixLinearNs110CombinatoricsGraphLe
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs110InjProdExists
import Proofs.CombinatoricsGraph.MatrixLinearNs110InjProdExists
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsEqPart2
import Proofs.PolynomialRings.MatrixLinearNs110CoeffNatDeg
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs110DerivProdMem
import Proofs.ArtinGalois.MatrixLinearNs110IdealNormIdeal
import Proofs.WittSubspace.MatrixLinearNs110WittSubspaceIff
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110SumLeFin
import Proofs.ArtinGalois.MatrixLinearNs110LePrimeSpectrum
import Proofs.CoreArithmetic.CurvesWittSubspaceLe
import Proofs.PolynomialRings.CurvesMvpolyPolyCard
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart58
import Proofs.WittSubspace.PolynomialRingsNs966WittSubspaceNs38

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open NumberField Height Module Polynomial Arithmetic2.V.EffectiveForm
open MatrixLinearNs110

namespace PolynomialRingsNs1576

theorem mono {d m : ℕ} {ε B B' : ℝ} (h : IsMvpolyPolyCoprimeNeZeroPred2 d m ε B) (h_nat_deg_eq_hyp_30 : B ≤ B') :
    IsMvpolyPolyCoprimeNeZeroPred2 d m ε B' := by
  intro G L hG hsq hL x z y H hxz hy hV hH
  refine (h G L hG hsq hL x z y H hxz hy hV hH).trans ?_
  have h_le_hyp_4022 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have h_ne_zero_hyp_280 : 0 ≤ H := by rw [hH]; exact le_max_of_le_left (abs_nonneg _)
  have ha : 0 ≤ L ^ (2 * d - 3 + 1 / m : ℝ) := Real.rpow_nonneg h_le_hyp_4022 _
  have hb : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (mul_nonneg h_ne_zero_hyp_280 h_le_hyp_4022) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_nat_deg_eq_hyp_30 ha) hb

theorem tensor_liouville_eventually_lem_68 {d m : ℕ} {ε B : ℝ} (hd : 3 ≤ d) (hm : 0 < m) (hB : IsMvpolyPolyCoprimeNeZeroPred d ε B) :
    IsMvpolyPolyCoprimeNeZeroPred2 d m ε (max B 0 * ((d : ℝ) + 1) ^ (1 / m : ℝ)) := by
  intro G L hG hsq hL x z y H hxz hy hV hH
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    rw [map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨s0, hs0⟩ := MvPolynomial.ne_zero_iff.mp h_ne_zero_hyp_1506
  have val_fld_5668 : 1 ≤ L := by
    have h := hL s0
    have h' : (1 : ℝ) ≤ |(G.coeff s0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hs0
    linarith
  have h_le_hyp_4022 : 0 ≤ L := by linarith
  have h_lt_hyp_998 : 0 < L := by linarith
  have h_le_hyp_1782 : 1 ≤ H := by
    rw [hH]
    by_cases hx : x = 0
    · have hz : z ≠ 0 := by
        rintro rfl
        subst hx
        exact not_isUnit_zero (isCoprime_zero_left.mp hxz)
      exact le_max_of_le_right (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz)
    · exact le_max_of_le_left (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hx)
  have h_ne_zero_hyp_280 : 0 ≤ H := by linarith
  have h_norm_lt_hyp_74 : 0 < H := by linarith
  have hV0 : MvPolynomial.eval ![x, z] G ≠ 0 := by rw [← hV]; exact pow_ne_zero m hy
  have h_eq_hyp_9152 := hB G L hG hsq hL x z H hxz hV0 hH
  have h_integral_hyp_2 : sum_mem_of_ideal_lem_10 (MvPolynomial.eval ![x, z] G) ≤ |(y : ℝ)| := by
    rw [← hV]; exact Curves.PolynomialRingsNs1534.abs_prod_le_lem_14 hy hm
  have h_log_le_hyp_538 : 0 ≤ sum_mem_of_ideal_lem_10 (MvPolynomial.eval ![x, z] G) :=
    Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have h_step_hyp_56996 : |(y : ℝ)| ^ m ≤ (d + 1) * L * H ^ d := by
    have h := Curves.PolynomialRingsNs1534.mvpoly_poly_supp_le_lem_78 hG hL x z
    rw [← hH, ← hV, Int.cast_pow, abs_pow] at h
    exact h
  have h_step_hyp_17542 : |(y : ℝ)| ≤ (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) := by
    have hm0 : m ≠ 0 := hm.ne'
    calc |(y : ℝ)| = (|(y : ℝ)| ^ m) ^ ((m : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (abs_nonneg _) hm0).symm
      _ ≤ (((d : ℝ) + 1) * L * H ^ d) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) h_step_hyp_56996 (by positivity)
      _ = _ := by rw [one_div]
  have hK : (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) =
      ((d : ℝ) + 1) ^ (1 / m : ℝ) * L ^ (1 / m : ℝ) * H ^ ((d : ℝ) / m) := by
    rw [Real.mul_rpow (mul_nonneg (by positivity) h_le_hyp_4022) (pow_nonneg h_ne_zero_hyp_280 _),
      Real.mul_rpow (by positivity) h_le_hyp_4022, ← Real.rpow_natCast H d, ← Real.rpow_mul h_ne_zero_hyp_280,
      mul_one_div]
  have hP : 0 ≤ L ^ (2 * d - 3) * (H * L) ^ ε :=
    mul_nonneg (pow_nonneg h_le_hyp_4022 _) (Real.rpow_nonneg (mul_nonneg h_ne_zero_hyp_280 h_le_hyp_4022) _)
  have h1 : B * sum_mem_of_ideal_lem_10 (MvPolynomial.eval ![x, z] G) ≤
      max B 0 * (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) :=
    mul_le_mul (le_max_left _ _) (h_integral_hyp_2.trans h_step_hyp_17542) h_log_le_hyp_538 (le_max_right _ _)
  have h_eq_hyp_1326 : H ^ (d - 2) ≤
      max B 0 * (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) * (L ^ (2 * d - 3) * (H * L) ^ ε) := by
    calc H ^ (d - 2) ≤ B * sum_mem_of_ideal_lem_10 (MvPolynomial.eval ![x, z] G) * L ^ (2 * d - 3) * (H * L) ^ ε :=
          h_eq_hyp_9152
      _ = B * sum_mem_of_ideal_lem_10 (MvPolynomial.eval ![x, z] G) * (L ^ (2 * d - 3) * (H * L) ^ ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hP
  have h_analytic_hyp_18 : H ^ (d - 2) = H ^ ((d : ℝ) - 2) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 2 ≤ d)]
    norm_num
  have h_le_hyp_5712 : L ^ (2 * d - 3) = L ^ (2 * (d : ℝ) - 3) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 3 ≤ 2 * d)]
    push_cast
    ring_nf
  rw [h_analytic_hyp_18, h_le_hyp_5712, hK] at h_eq_hyp_1326
  rw [Real.rpow_sub h_norm_lt_hyp_74, Real.rpow_add h_lt_hyp_998, div_le_iff₀ (Real.rpow_pos_of_pos h_norm_lt_hyp_74 _)]
  refine h_eq_hyp_1326.trans (le_of_eq ?_)
  ring

theorem core_arithmetic_le_lem_262 {G : ℕ → ℕ} (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) : ∀ n b, b ≤ G^[n] b := by
  have hlt : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))
  intro n
  induction n with
  | zero => intro b; exact le_rfl
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply]
    exact (hlt b).trans (ih (G b))

theorem artin_galois_le_lem_1806 {G : ℕ → ℕ} (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) (g : ℕ) :
    G g * (g + 1) ≤ G^[99] g := by
  have hg : g + 1 ≤ G g := (Nat.succ_le_succ (Nat.le_succ g)).trans
    ((Nat.le_self_pow (by omega) (g + 2)).trans (hG.2 g))
  have h2 : G g * G g ≤ G (G g) := by
    calc G g * G g = G g ^ 2 := (sq _).symm
      _ ≤ (G g + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG.2 _
  have h_step_hyp_53004 : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
  calc G g * (g + 1) ≤ G g * G g := Nat.mul_le_mul_left _ hg
    _ ≤ G (G g) := h2
    _ = G^[2] g := rfl
    _ ≤ G^[97] (G^[2] g) := core_arithmetic_le_lem_262 hG 97 _
    _ = G^[99] g := h_step_hyp_53004.symm

end PolynomialRingsNs1576

theorem PolynomialRingsNs1576 : IsWittSubspaceLePred168 := by
  intro G G' h_step_hyp_58680 hW g d matrix_linear_eq_lem_5466 hd m hm
  have key := PolynomialRingsNs1576.tensor_liouville_eventually_lem_68 hd hm (hW g d matrix_linear_eq_lem_5466 hd)
  refine PolynomialRingsNs1576.mono key ?_
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ (G g : ℝ) := Nat.cast_nonneg _
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  have matrix_linear_eq_lem_5150 : (1 / m : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_one (by linarith)]
    exact this
  have deriv_coeff_nat_deg_le_lem_6 : ((d : ℝ) + 1) ^ (1 / m : ℝ) ≤ (d : ℝ) + 1 := by
    calc ((d : ℝ) + 1) ^ (1 / m : ℝ) ≤ ((d : ℝ) + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le core_arithmetic_eq_lem_3242 matrix_linear_eq_lem_5150
      _ = (d : ℝ) + 1 := Real.rpow_one _
  have log_height_abs_le_lem : G g * (d + 1) ≤ G' g :=
    (Nat.mul_le_mul_left _ (by omega)).trans
      ((PolynomialRingsNs1576.artin_galois_le_lem_1806 h_step_hyp_58680.1 g).trans (h_step_hyp_58680.2 g))
  have h_eq_hyp_6764 : (G g : ℝ) * ((d : ℝ) + 1) ≤ (G' g : ℝ) := by exact_mod_cast log_height_abs_le_lem
  rw [max_eq_left h_ne_zero_hyp_1506]
  exact (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 h_ne_zero_hyp_1506).trans h_eq_hyp_6764

end Arithmetic2.MilnorWood.PolynomialRingsNs966
