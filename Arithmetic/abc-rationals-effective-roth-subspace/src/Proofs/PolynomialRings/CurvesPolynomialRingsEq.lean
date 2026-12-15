import Proofs.PolynomialRings.CurvesAbelianHeightsLe
import Proofs.WittSubspace.CurvesWittSubspaceEqPart3
import Proofs.WittSubspace.CurvesWittSubspaceMem
import Proofs.WittSubspace.CurvesDegreesWittSubspace414
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticLePart3
import Proofs.CoreArithmetic.MatrixLinearNs2016CoreArithmeticEq
import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122Part2
import Proofs.PolynomialRings.DDefsArtinGaloisNs1316
import Proofs.PolynomialRings.DPolynomialRingsLePart2

noncomputable section

namespace ExplicitBounds.Curves

open Arithmetic2 Arithmetic2.D

theorem polynomial_rings_eq_lem_874 {cont_deriv_norm_eq_lem_4 : ℕ → ℕ → ℕ → ℕ} (hF : IsMvpolyPolyDiscrExistsPred2 cont_deriv_norm_eq_lem_4) (hA : IsWittMvpolyPolyLtPred8)
    (hP : IsWittMvpolyPolyExistsPred34) {a N d J₀ Q : ℕ}
    (hO : MvpolyPolyDiscrStruct4 d (Fin 5) (Fin 2) 2 1 (polynomialRingsDef_340 a N d) J₀ Q) :
    CoreArithmeticNs3096 a N d ((cont_deriv_norm_eq_lem_4 a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  obtain ⟨J, ArtinGaloisNs1534, m0, z, h_step_hyp_50668, M, h_lt_hyp_1466, h_le_hyp_6572, h_le_hyp_8702, hz, hρ, hnx, hγ, prop_fld_1538, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst (lt_of_not_ge hlt)
  obtain ⟨p, _, σ, h_not_hyp_164, hkp, -, core_arithmetic_eq_lem_15176⟩ := hO F hd J z (mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0) (fun _ => 0)
    (fun _ => polynomialRingsDef_894 a N + 1) (fun l => h_step_hyp_50668 * polynomialRingsDef_428 a l)
    (fun _ => d * polynomialRingsDef_894 a N * h_step_hyp_50668) M h_lt_hyp_1466 h_le_hyp_6572 hz hρ
    (fun _ _ => ⟨(D.polynomial_rings_le_lem_1336 a N).trans
      (D.polynomial_rings_le_lem_242 a N d), hnx, by positivity, hγ⟩) prop_fld_1538 hMk
  have hk : polynomialRingsDef_564 a N < p :=
    (D.polynomial_rings_le_lem_242 a N d).trans_lt hkp
  obtain ⟨ArtinGaloisNs636, h_eq_hyp_7670, coeff_ne_zero_of_val_lem⟩ := hP a N d (polynomialRingsDef_340 a N d) p σ ArtinGaloisNs1534 m0 z h_step_hyp_50668 h_le_hyp_8702
    (D.polynomial_rings_le_lem_148 a N d) fun i => by
      obtain ⟨α', β', h_step_hyp_60558, h_step_hyp_46990, h_ne_zero_hyp_1494, matrix_linear_le_lem_662, hxz, hx, hm, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hp p (σ i) h_not_hyp_164 hkp
      exact hA a N p hk (ArtinGaloisNs1534.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β'
        h_step_hyp_60558 h_step_hyp_46990 h_ne_zero_hyp_1494 matrix_linear_le_lem_662 hxz hx hm matrix_linear_eq_of_mvpoly_poly_lem_12
  exact coeff_ne_zero_of_val_lem (core_arithmetic_eq_lem_15176 ArtinGaloisNs636 h_eq_hyp_7670)

def polynomialRingsDef_756 (B blockSize : ℕ → ℕ) (cont_deriv_norm_eq_lem_4 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cont_deriv_norm_eq_lem_4 a N d * (B (blockSize (polynomialRingsDef_340 a N d)) +
    (B (blockSize (polynomialRingsDef_340 a N d)) + 1) * blockSize (polynomialRingsDef_340 a N d) + 1)

theorem polynomial_rings_prop_lem_1460 {B blockSize : ℕ → ℕ} {cont_deriv_norm_eq_lem_4 : ℕ → ℕ → ℕ → ℕ} (hB : IsCardLePred14 B)
    (hO : IsCardLePred122 blockSize)
    (hF : IsMvpolyPolyDiscrExistsPred2 cont_deriv_norm_eq_lem_4) (hA : IsWittMvpolyPolyLtPred8) (hP : IsWittMvpolyPolyExistsPred34) :
    IsPolynomialRingsEqPred228 (polynomialRingsDef_756 B blockSize cont_deriv_norm_eq_lem_4) := by
  intro a N d
  have h5 := D.polynomial_rings_le_lem_652 a N d
  have h_step_hyp_24122 := D.polynomial_rings_le_lem_822 a N d
  generalize hk : polynomialRingsDef_340 a N d = k at h5 h_step_hyp_24122
  have h_le_hyp_916 : k ≤ blockSize k := le_trans (by nlinarith) (hO.1 k)
  have hc : MvpolyPolyDiscrStruct4 d (Fin 5) (Fin 2) 2 1 k (B (blockSize k)) ((B (blockSize k) + 1) * blockSize k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by simp; omega) (by simp; omega) (by omega) (by norm_num)
      (by omega) (by omega)
      (hB _ _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega) (by norm_num) (by omega)
        (by omega))
  subst hk
  exact polynomial_rings_eq_lem_874 hF hA hP hc

theorem core_arithmetic_eq_lem_774 : IsWittMvpolyPolyLtPred8 :=
  witt_subspace_le_lem_552 witt_subspace_eq_lem_3246

def polynomialRingsDef_1040 (matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  polynomialRingsDef_756 IsCoreArithmeticLePred344 MatrixLinearNs2016.wittSubspaceDef_782 (polynomialRingsDef_746 matrix_linear_prop_of_prime_lem_26)

def polynomialRingsDef_236 : ℕ → ℕ → ℕ → ℕ := polynomialRingsDef_1040 IsAbelianHeightsLePred40

theorem core_arithmetic_eq_lem_4364 : IsPolynomialRingsEqPred228 polynomialRingsDef_236 :=
  polynomial_rings_prop_lem_1460 core_arithmetic_eq_lem_14276 MatrixLinearNs2016.core_arithmetic_eq_lem_16612 polynomial_rings_eq_lem_5858
    core_arithmetic_eq_lem_774 witt_subspace_eq_lem_3144

theorem polynomialRingsDef_430 : IsPolynomialRingsExistsPred120 :=
  fun a N d => ⟨_, core_arithmetic_eq_lem_4364 a N d⟩

end ExplicitBounds.Curves
