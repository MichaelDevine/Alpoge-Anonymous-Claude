import Proofs.CombinatoricsGraph.ExplicitBoundsMono
import Proofs.PolynomialRings.ExplicitBoundsPolynomialRingsNs2274
import Proofs.CoreArithmetic.Arithmetic2CardLePred122

open scoped BigOperators

noncomputable section

namespace ExplicitBounds

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField

private theorem polynomial_rings_le_lem_1460 {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s)
    (hw : 1 ≤ w) (hy : 0 ≤ y) (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y)
    (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) +
      22 * w * y ≤ T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hL : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have hwy : y ≤ w * y := le_mul_of_one_le_left hy hw
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) +
      22 * w * y ≤ (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by positivity :
        0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w)),
      mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ 3 * s + 1),
      mul_le_mul_of_nonneg_left hwy hs, mul_nonneg hs hy, le_mul_of_one_le_right hs hw]
  have h_step_hyp_60940 : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  nlinarith [mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) hL),
    le_mul_of_one_le_left (by positivity : 0 ≤ 22 * w * y) h_step_hyp_60940,
    mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)]

private theorem polynomial_rings_le_lem_238 {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ)
    (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G) (hS0 : 0 ≤ S) (ho : 0 ≤ o)
    (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o) (hN : d * (h - o) ≤ N) :
    d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have h_le_hyp_3500 : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have val_fld_650 : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)]
  have hN' : d * h - h / 8 ≤ N := by nlinarith
  have hμ' : μ ≤ 9 / 8 * h := by nlinarith
  have h_le_hyp_12952 : 8 * (d * κ) ≤ G := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G),
    mul_le_mul_of_nonneg_left hS h0, mul_le_mul_of_nonneg_left hN' (by linarith : 0 ≤ G),
    mul_le_mul_of_nonneg_left hμ' (by positivity : 0 ≤ d * κ),
    mul_le_mul_of_nonneg_left h_le_hyp_12952 h0, mul_le_mul_of_nonneg_left val_fld_650 h0, mul_nonneg h0 hS0]

theorem polynomial_rings_eq_lem_958 (d r s l m κ : ℕ) (τ : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ) {J : ℝ} (matrix_eq_zero_lem_168 : 0 < J)
    (j : ℕ) : Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432 d r s l m κ (fun x => τ x / J) j = Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432 d r s l m κ τ j / J := by
  cases j with
  | zero => simp only [Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432]; ring
  | succ j => simp only [Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432, max_div_div_right matrix_eq_zero_lem_168.le]; ring

theorem polynomial_rings_le_lem_224 {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {τ : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ}
    (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) : 0 ≤ Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432 d r s l m κ τ j := by
  have := hτ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20
  have := hτ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104
  have := hτ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10
  have := hτ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44
  have := hτ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c
  have := hτ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m
  have : 0 ≤ max (τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a) (max (τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.b) (τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c)) :=
    (hτ _).trans (le_max_left _ _)
  have : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j <;> simp only [Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432] <;> positivity

theorem polynomial_rings_le_lem_122 (d t : ℕ) : 8 * d ≤ Arithmetic2.WittSubspaceNs70.matrixLinearDef_1332 d t := by
  have : d < 2 ^ d := Nat.lt_two_pow_self
  rw [Arithmetic2.WittSubspaceNs70.matrixLinearDef_1332, pow_add]
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem polynomial_rings_le_lem_760 (s d t : ℕ) :
    2 * s + 1 ≤ Arithmetic2.WittSubspaceNs70.idealNormIdealDiscrDef_2 s d t := by
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) (by positivity : 0 < (t + 2) * 2 ^ (d + 2))
  rw [Arithmetic2.WittSubspaceNs70.idealNormIdealDiscrDef_2, mul_assoc]
  omega

variable {F : Type} [Field F] [NumberField F]

theorem polynomial_rings_le_lem_1830 {s m κ d t : ℕ} {h o : ℝ}
    {z : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs (Arithmetic2.WittSubspaceNs70.matrixLinearDef_1332 d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : Arithmetic2.WittSubspaceNs70.MatrixLinearNs1232 d (Arithmetic2.WittSubspaceNs70.matrixLinearDef_1332 d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o)
    (hr : Arithmetic2.WittSubspaceNs70.matrixLinearDef_1332 d t * o ≤ h) (j : ℕ) :
    Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432 d (Arithmetic2.WittSubspaceNs70.matrixLinearDef_1332 d t) s (Arithmetic2.WittSubspaceNs70.idealNormIdealDiscrDef_2 s d t) m κ (fun x => Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (z x)) j +
        h ≤
      Arithmetic2.WittSubspaceNs70.absSumAbsDef d s (Arithmetic2.WittSubspaceNs70.idealNormIdealDiscrDef_2 s d t) m κ j *
        Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (Arithmetic2.WittSubspaceNs70.norm_lt_of_prime_lem (Arithmetic2.WittSubspaceNs70.matrixLinearDef_1332 d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le
      (by linarith [t.cast_nonneg (α := ℝ)]) (one_le_pow₀ one_le_two)
    have coreArithmeticDef_1504 : (Arithmetic2.WittSubspaceNs70.matrixLinearDef_1332 d t : ℝ) = 22 * w := by rw [hw, Arithmetic2.WittSubspaceNs70.matrixLinearDef_1332]; push_cast; ring
    have el : (Arithmetic2.WittSubspaceNs70.idealNormIdealDiscrDef_2 s d t : ℝ) = 40 * (s + 1) * w := by
      rw [hw, Arithmetic2.WittSubspaceNs70.idealNormIdealDiscrDef_2]; push_cast; ring
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have h_le_hyp_8346 : o ≤ y := by rwa [hy, le_div_iff₀ (by positivity), mul_comm, ← coreArithmeticDef_1504]
    have hy0 : 0 ≤ y := ho.trans h_le_hyp_8346
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have artin_galois_eq_lem_8148 : h = 22 * w * y := by rw [hy]; field_simp
    have h1 := fd.matrix_linear_mem_of_mvpoly_poly_lem_134 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 (by simp)
    have h2 := fd.matrix_linear_mem_of_mvpoly_poly_lem_134 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [coreArithmeticDef_1504, ← hy] at h3 h4
    have core_arithmetic_eq_lem_18972 : h * (1 / (t + 2) / 2 ^ (d + 2) - 6 / (22 * w)) = 16 * y := by
      rw [hy, hw]; field_simp; ring
    rw [coreArithmeticDef_1504, core_arithmetic_eq_lem_18972] at h5
    have hT : (1 : ℝ) ≤ Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m :=
      Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090; positivity))
    have := polynomial_rings_le_lem_1460 (S := Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (z .absDef_20) + Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (z .matrix_linear_eq_lem_4104))
      (a := Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (z .polynomial_rings_exists_lem_10) + Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (z .artinGaloisDef_44))
      (N := Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z .IsSuppAbsLePred))) hd' hT (Nat.cast_nonneg s) hw1 hy0
      (by linarith) (by linarith)
      ((mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans h5)
    have mvpoly_poly_eq_lem_1066 : ((Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (Arithmetic2.WittSubspaceNs70.idealNormIdealDiscrDef_2 s d t - (2 * s + 1)) : ℕ) : ℝ) =
        Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (40 * (s + 1) * w - (2 * s + 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (polynomial_rings_le_lem_760 s d t), el]
      push_cast
      ring
    dsimp only [Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432, Arithmetic2.WittSubspaceNs70.absSumAbsDef, Arithmetic2.WittSubspaceNs70.norm_lt_of_prime_lem]
    rw [mvpoly_poly_eq_lem_1066, coreArithmeticDef_1504, el]
    linarith
  | succ j =>
    have h1 := fd.matrix_linear_mem_of_mvpoly_poly_lem_134 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a (by simp)
    have h2 := fd.matrix_linear_mem_of_mvpoly_poly_lem_134 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.b (by simp)
    have h3 := fd.matrix_linear_mem_of_mvpoly_poly_lem_134 Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c (by simp)
    have h4 : (8 * d : ℝ) ≤ Arithmetic2.WittSubspaceNs70.matrixLinearDef_1332 d t := by exact_mod_cast polynomial_rings_le_lem_122 d t
    dsimp only [Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432, Arithmetic2.WittSubspaceNs70.absSumAbsDef, Arithmetic2.WittSubspaceNs70.norm_lt_of_prime_lem]
    rw [Finset.sum_range_succ]
    exact polynomial_rings_le_lem_238 hd' κ.cast_nonneg (by exact_mod_cast combinatorics_graph_le_lem_484 hd κ j)
      (by exact_mod_cast sum_le_lem_1018 hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3
      fd.small fd.core_arithmetic_le_lem_4224

end ExplicitBounds
