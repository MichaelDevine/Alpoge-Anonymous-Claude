import Proofs.WittSubspace.WittSubspaceNs696FieldMvpolyPolyMatrix
import Proofs.WittSubspace.Subspace2MvpolyPolyFinrankPart2
import Proofs.WittSubspace.WittSubspaceNs70CoeffEq564Part2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial _root_.NumberField Arithmetic2

def kappa29 (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * kappa22 N q d t u ^ 2) + 1) * (cF N q d t u + 1)

theorem polynomial_rings_eq_lem_6562 {B cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : ∀ N q d t u, 2 ≤ N → 1 ≤ d → MvpolyPolyDiscrStruct4 d (MatrixLinearNs1618 N q d (kappa5 N t)) (MvpolyPolyMatrixStruct60 N q d (kappa5 N t))
      (kappa10 N q t + 1) (d + 1) (5 * kappa22 N q d t u ^ 2) (B N q d t u) (B N q d t u))
    (hW : IsWittSubspaceLtPred56) (hP : IsMatrixCardLePred2) (hD : DiscrMatrixLogStruct) (hF : IsInfPlaceFinPlaceFinrankNeZeroPred4 cF) (hA : IsWittMatrixDetNeZeroPred24) :
    IsInfPlaceFinPlaceFinrankNeZeroPred14 fun N q d t u => (B N q d t u + 1) * (cF N q d t u + 1) := by
  intro N q d t u hN F _ _ hd MatrixLinearNs540 hB T h_eq_hyp_2504 IsArtinGaloisExistsPred252 y hy c a J hc polynomial_rings_eq_lem_148 artin_galois_le_lem_3434 matrix_linear_eq_lem_2406 diff_on_diff_exists_lem_8 h_step_hyp_23224 log_height_finrank_log_le_lem_8 h_step_hyp_30152 hvol matrix_eq_zero_lem_168
      ξ hξ h_eq_hyp_5628
  by_contra hcon
  push_neg at hcon
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨prop_fld_2202, hcR, hdk, artin_galois_eq_lem_782, hgk, IsPolyCoeffNatDegLePred6⟩ := hP N q d t u hN core_arithmetic_eq_lem_3242
  obtain ⟨hD0, hD1⟩ := hD F q N MatrixLinearNs540
  have core_arithmetic_exists_lem_758 : 0 < kappa22 N q d t u := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B N q d t u := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (cF N q d t u : ℝ) * finPlaceDiscrLogDef_2 MatrixLinearNs540 := ⟨_, rfl⟩
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cF N q d t u := Nat.cast_nonneg _
  have h_step_hyp_26740 : (1 : ℝ) ≤ finPlaceDiscrLogDef_2 MatrixLinearNs540 := by linarith
  have hJ' : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * finPlaceDiscrLogDef_2 MatrixLinearNs540 ≤ J := by
    simp only [← hQ] at matrix_eq_zero_lem_168
    push_cast at matrix_eq_zero_lem_168
    exact matrix_eq_zero_lem_168
  have e1 : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * finPlaceDiscrLogDef_2 MatrixLinearNs540 =
      Q * o + Q * finPlaceDiscrLogDef_2 MatrixLinearNs540 + o + finPlaceDiscrLogDef_2 MatrixLinearNs540 := by rw [ho]; ring
  have h_le_hyp_1724 : 0 ≤ o := by rw [ho]; positivity
  have h_step_hyp_16638 : (Q : ℝ) ≤ Q * finPlaceDiscrLogDef_2 MatrixLinearNs540 := le_mul_of_one_le_right h_ne_zero_hyp_604 h_step_hyp_26740
  have val_fld_6416 : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * finPlaceDiscrLogDef_2 MatrixLinearNs540 := mul_le_mul_of_nonneg_left
      hD1 h_ne_zero_hyp_604
  have hsum : (Q : ℝ) * o + Q * finPlaceDiscrLogDef_2 MatrixLinearNs540 + o + finPlaceDiscrLogDef_2 MatrixLinearNs540 ≤ J := e1 ▸ hJ'
  have h_le_hyp_3242 : 0 ≤ (Q : ℝ) * finPlaceDiscrLogDef_2 MatrixLinearNs540 := mul_nonneg h_ne_zero_hyp_604 (by linarith only [h_step_hyp_26740])
  have h_le_hyp_4256 : 0 ≤ (Q : ℝ) * o := mul_nonneg h_ne_zero_hyp_604 h_le_hyp_1724
  have h_le_hyp_1082 : (Q : ℝ) * o ≤ J := by linarith only [hsum, h_le_hyp_3242, h_le_hyp_1724, h_step_hyp_26740]
  have h_le_hyp_6572 : (Q : ℝ) ≤ J := by linarith only [hsum, h_step_hyp_16638, h_le_hyp_4256, h_le_hyp_1724, h_step_hyp_26740]
  have h_eq_hyp_2196 : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
      linarith only [hsum, val_fld_6416, h_le_hyp_4256, h_le_hyp_1724, h_step_hyp_26740]
  have h_step_hyp_126 : o ≤ J := by linarith only [hsum, h_le_hyp_4256, h_le_hyp_3242, h_step_hyp_26740]
  obtain ⟨z, val_fld_3768, M, M₀, combinatoricsGraphDef_306, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd MatrixLinearNs540 hB T h_eq_hyp_2504 IsArtinGaloisExistsPred252 y hy c a J hc polynomial_rings_eq_lem_148 artin_galois_le_lem_3434 matrix_linear_eq_lem_2406 diff_on_diff_exists_lem_8 h_step_hyp_23224 log_height_finrank_log_le_lem_8 h_step_hyp_30152 hvol (ho ▸
        h_step_hyp_126) ξ hξ h_eq_hyp_5628 hcon
  rw [← ho] at fd
  have val_fld_5022 := hO N q d t u hN core_arithmetic_eq_lem_3242
  rw [← hQ] at val_fld_5022
  obtain ⟨p, hp, σ, h_not_hyp_164, hkp, hσ, h_step_hyp_14332⟩ := hW d (MatrixLinearNs1618 N q d (kappa5 N t)) (MvpolyPolyMatrixStruct60 N q d (kappa5 N
      t)) (kappa10 N q t + 1) (d + 1) (kappa22 N q d t u) Q Q
    core_arithmetic_exists_lem_758 val_fld_5022 F hd J z (mvpolyPolyMatrixDef_46 N q d t (𝓞 F) MatrixLinearNs540 val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂) absDef_166 (absDef_462 N q d t u)
    (absSumDef_2 N q d t c' h') (absDef_210 N q d t u h') (matrixDetProdDef z MatrixLinearNs540 M M₀) h_le_hyp_6572 h_eq_hyp_2196 (fun l => ⟨fd.size l,
        fd.weight l⟩)
    (fun i => ⟨IsPolyCoeffNatDegLePred6 _ _ _ _ _ _ _ _ i,
      fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) h_ne_zero_hyp_604).trans h_le_hyp_1082, fd.rel i⟩)
    (fun j hj => ⟨hgk j (by omega), (fd.norm_lt_of_prime_lem j (by omega)).1, (fd.norm_lt_of_prime_lem j (by omega)).2.1,
      (fd.norm_lt_of_prime_lem j (by omega)).2.2⟩) fd.ne fd.small
  have convexMeasureDef_96 : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ matrixDetProdDef z MatrixLinearNs540 M M₀) → False := fun h1 h2 => h_not_hyp_164 (h1.trans h2)
  have h_not_hyp_150 : ¬ (p : ℤ) ∣ M := fun h => convexMeasureDef_96 h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have h_not_hyp_72 : ¬ (p : ℤ) ∣ M₀ := fun h => convexMeasureDef_96 h ((dvd_mul_left _ _).mul_right _)
  have diff_det_eq_of_matrix_lem_6 : ∀ i f, (σ i (MatrixLinearNs540 f).det).coeff 0 ≠ 0 := fun i f =>
    WittSubspaceNs70.coeff_exists_lem_2 (hσ (MatrixLinearNs540 f).det) (fun h => convexMeasureDef_96 h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
      (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN core_arithmetic_eq_lem_3242 p hkp (𝓞 F) σ MatrixLinearNs540 val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ fd.core_arithmetic_le_lem_5736 fd.mvpoly_poly_matrix_exists_lem_12 h_not_hyp_150
      h_not_hyp_72 diff_det_eq_of_matrix_lem_6
    c' h' fd.IsCoreArithmeticLtPred24 fd.hb
  have hz := h_step_hyp_14332 _ hmem
  have up := WittSubspaceNs70.coeff_exists_lem_2 (hσ (z MatrixLinearNs1618.IsSuppAbsLePred)) (fun h => convexMeasureDef_96 h
    (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have complexAnalyticDef_138 := WittSubspaceNs70.coeff_exists_lem_2 (hσ (z MatrixLinearNs1618.g)) (fun h => convexMeasureDef_96 h
    (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have IsSubmoduleAbsExistsPred82 := WittSubspaceNs70.coeff_exists_lem_2 (hσ (z MatrixLinearNs1618.mvpoly_poly_eq_lem_10)) (fun h => convexMeasureDef_96 h
    ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, WittSubspaceNs70.coeff_eq_lem_564] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (mul_ne_zero (pow_ne_zero _
      (pow_ne_zero _ (up i)))
    (pow_ne_zero _ (pow_ne_zero _ (complexAnalyticDef_138 i)))) (pow_ne_zero _ (pow_ne_zero _ (IsSubmoduleAbsExistsPred82 i)))) hz

theorem polynomial_rings_prop_lem_1488 {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : IsCardLePred42 B)
    (hW : IsWittSubspaceLtPred56) (hP : IsMatrixCardLePred2) (hD : DiscrMatrixLogStruct) (hF : IsInfPlaceFinPlaceFinrankNeZeroPred4 cF) (hA : IsWittMatrixDetNeZeroPred24) :
    IsInfPlaceFinPlaceFinrankNeZeroPred14 (kappa29 B cF) := by
  refine polynomial_rings_eq_lem_6562 (fun N q d t u hN hd => ?_) hW hP hD hF hA
  obtain ⟨hL, hR, hd, hm, -⟩ := hP N q d t u hN hd
  have h : kappa22 N q d t u ≤ 5 * kappa22 N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  exact hO d _ _ _ _ _ (hL.trans h) (hR.trans h) (by omega) (Nat.succ_pos _) (hm.trans h)
    (hd.trans h)

theorem polynomial_rings_prop_lem_472 {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : IsCardLePred42 B) (hW : IsWittSubspaceLtPred56)
    (hP : IsMatrixCardLePred2) (hD : DiscrMatrixLogStruct) (hF : IsInfPlaceFinPlaceFinrankNeZeroPred4 cF) (hA : IsWittMatrixDetNeZeroPred24) (hR : IsWittSubspaceEqPred540) :
    IsInfPlaceFinPlaceFinrankNeZeroPred (kappa30 (kappa29 B cF)) :=
  hR _ (polynomial_rings_prop_lem_1488 hO hW hP hD hF hA)

theorem polynomial_rings_prop_lem_1330 {B blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hB : IsCardLePred14 B) (hO :
    IsCardLePred122 blockSize)
    (val_fld_5022 : IsWittSubspaceEqPred1494) (hW : IsWittSubspaceLtPred56) (hP : IsMatrixCardLePred2) (hD : DiscrMatrixLogStruct) (hF : IsInfPlaceFinPlaceFinrankNeZeroPred4 cF)
    (hA : IsWittMatrixDetNeZeroPred24) (hR : IsWittSubspaceEqPred540) : IsInfPlaceFinPlaceFinrankNeZeroPred (kappa30 (kappa29 (kappa31 B blockSize) cF)) :=
  polynomial_rings_prop_lem_472 (val_fld_5022 B blockSize hB hO) hW hP hD hF hA hR

end ExplicitBounds.WittSubspaceNs696
