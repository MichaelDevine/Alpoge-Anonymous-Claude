import Mathlib
import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)

open Metric

def matrixLinearDef_1372 {m : ℕ} (Q : CoreArithmeticNs1920 m ℝ) (v : Fin m → ℝ) : ℝ := v ⬝ᵥ Q *ᵥ v
def matrixLinearDef_646 {m : ℕ} (a : Fin m → ℤ) : Fin m → ℝ := fun k => (a k : ℝ)
def matrixLinearDef_1070 {m : ℕ} (P : CoreArithmeticNs1920 m ℤ) (i : Fin m) : Fin m → ℤ := fun k => P k i
def matrixLinearDef_784 {m : ℕ} (P : CoreArithmeticNs1920 m ℤ) : CoreArithmeticNs1920 m ℝ := P.map (Int.cast : ℤ → ℝ)

theorem matrix_linear_eq_lem_3942 {m : ℕ} (P : CoreArithmeticNs1920 m ℤ) (a : Fin m → ℤ) :
    matrixLinearDef_646 (P *ᵥ a) = matrixLinearDef_784 P *ᵥ matrixLinearDef_646 a := by
  ext k
  simp [matrixLinearDef_646, matrixLinearDef_784, Matrix.mulVec, dotProduct]

theorem matrix_linear_eq_lem_12842 {m : ℕ} (Q A : CoreArithmeticNs1920 m ℝ) (v : Fin m → ℝ) :
    matrixLinearDef_1372 (Aᵀ * Q * A) v = matrixLinearDef_1372 Q (A *ᵥ v) := by
  simp only [matrixLinearDef_1372, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem matrix_det_eq_lem_272 {m : ℕ} (A B : CoreArithmeticNs1920 m ℤ) (j : Fin m) : matrixLinearDef_1070 (A * B) j = A *ᵥ matrixLinearDef_1070 B j := by
  ext k
  simp [matrixLinearDef_1070, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem matrix_det_eq_lem_12 {m : ℕ} (P : matrixLinearDef_768 m) : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit

theorem det_eq_lem_48 {m : ℕ} (P : CoreArithmeticNs1920 m ℤ) : (matrixLinearDef_784 P).det = ((P.det : ℤ) : ℝ) := by
  have h := (Int.castRingHom ℝ).map_det P
  simpa [matrixLinearDef_784] using h.symm

theorem matrix_det_abs_eq_zero_lem {m : ℕ} (P : matrixLinearDef_768 m) : (matrixLinearDef_784 P.1).det ^ 2 = 1 := by
  rw [det_eq_lem_48]
  rcases Int.isUnit_iff.mp (matrix_det_eq_lem_12 P) with h1 | h1 <;> simp [h1]

theorem det_eq_of_matrix_lem_72 {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h : ∀ i : Fin m, M i.succ 0 = 0) : M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h]

theorem matrix_norm_sum_exists_lem {m : ℕ} (Q : CoreArithmeticNs1920 m ℝ) : matrixLinearDef_1372 Q = fun v => ∑ i, v i * ∑ j, Q i j * v j := by
  funext v
  simp [matrixLinearDef_1372, dotProduct, Matrix.mulVec]

theorem norm_le_lem_364 {m : ℕ} (Q : CoreArithmeticNs1920 m ℝ) (hQ : Q.PosDef) :
    ∃ c > 0, ∀ v : Fin m → ℝ, c * ‖v‖ ^ 2 ≤ matrixLinearDef_1372 Q v := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · refine ⟨1, one_pos, fun v => ?_⟩
    have : v = 0 := Subsingleton.elim _ _
    simp [this, matrixLinearDef_1372]
  · have hcont : Continuous (matrixLinearDef_1372 Q) := by
      rw [matrix_norm_sum_exists_lem]
      fun_prop
    have hsne : (sphere (0 : Fin m → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u, hu, artin_galois_exists_of_submodule_matrix_lem⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hsne hcont.continuousOn
    have hu0 : u ≠ 0 := by
      intro h
      rw [h] at hu
      simp at hu
    have hpos : 0 < matrixLinearDef_1372 Q u := by
      have := hQ.dotProduct_mulVec_pos hu0
      simpa [matrixLinearDef_1372] using this
    refine ⟨matrixLinearDef_1372 Q u, hpos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | core_arithmetic_eq_lem_15176
    · simp [matrixLinearDef_1372]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr core_arithmetic_eq_lem_15176
      set w := ‖v‖⁻¹ • v with h_step_hyp_2108
      have hw : w ∈ sphere (0 : Fin m → ℝ) 1 := by
        simp [w, norm_smul, hn.ne']
      have h1 : matrixLinearDef_1372 Q u ≤ matrixLinearDef_1372 Q w := artin_galois_exists_of_submodule_matrix_lem hw
      have hvw : v = ‖v‖ • w := by simp [w, smul_smul, hn.ne']
      have h2 : matrixLinearDef_1372 Q v = ‖v‖ ^ 2 * matrixLinearDef_1372 Q w := by
        conv_lhs => rw [hvw]
        simp only [matrixLinearDef_1372, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)]

theorem abs_le_lem_558 {m : ℕ} (Q : CoreArithmeticNs1920 m ℝ) (hQ : Q.PosDef) (R : ℝ) :
    {a : Fin m → ℤ | matrixLinearDef_1372 Q (matrixLinearDef_646 a) ≤ R}.Finite := by
  obtain ⟨c, hc, matrix_linear_eq_lem_10524⟩ := norm_le_lem_364 Q hQ
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.sqrt (|R| / c))
  apply (Set.finite_Icc (fun _ : Fin m => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro a ha
  have ha' : matrixLinearDef_1372 Q (matrixLinearDef_646 a) ≤ R := ha
  have hn : ‖matrixLinearDef_646 a‖ ≤ N := by
    have h1 : c * ‖matrixLinearDef_646 a‖ ^ 2 ≤ |R| := (matrix_linear_eq_lem_10524 _).trans (ha'.trans (le_abs_self R))
    have h2 : ‖matrixLinearDef_646 a‖ ^ 2 ≤ |R| / c := by
      rw [le_div_iff₀ hc]
      linarith
    have h3 : ‖matrixLinearDef_646 a‖ ≤ Real.sqrt (|R| / c) := Real.le_sqrt_of_sq_le h2
    linarith
  have hk : ∀ k, |(a k : ℝ)| ≤ N := fun k => by
    have := (norm_le_pi_norm (matrixLinearDef_646 a) k).trans hn
    simpa [matrixLinearDef_646, Real.norm_eq_abs] using this
  rw [Set.mem_Icc]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := (abs_le.mp (hk k)).1
    exact_mod_cast this
  · have := (abs_le.mp (hk k)).2
    exact_mod_cast this

theorem matrix_linear_le_lem_2260 {m : ℕ} (Q : CoreArithmeticNs1920 (m + 1) ℝ) (hQ : Q.PosDef) : ∃ P₀ : matrixLinearDef_768 (m + 1), ∀ P : matrixLinearDef_768 (m + 1), ∀ i,
    matrixLinearDef_1372 Q (matrixLinearDef_646 (matrixLinearDef_1070 P₀.1 0)) ≤ matrixLinearDef_1372 Q (matrixLinearDef_646 (matrixLinearDef_1070 P.1 i)) := by
  let f : (Fin (m + 1) → ℤ) → ℝ := fun a => matrixLinearDef_1372 Q (matrixLinearDef_646 a)
  let R := f (matrixLinearDef_1070 (1 : matrixLinearDef_768 (m + 1)).1 0)
  let T : Set (Fin (m + 1) → ℤ) := {a | f a ≤ R} ∩ {a | ∃ P : matrixLinearDef_768 (m + 1), ∃ i, matrixLinearDef_1070 P.1 i = a}
  have hT : T.Finite := (abs_le_lem_558 Q hQ R).subset Set.inter_subset_left
  have coeff_ne_zero_of_val_lem : T.Nonempty := ⟨matrixLinearDef_1070 (1 : matrixLinearDef_768 (m + 1)).1 0, show f _ ≤ R from le_refl _, 1, 0, rfl⟩
  obtain ⟨a, ⟨h_mem_hyp_1580, P₁, i₁, hP₁⟩, artin_galois_exists_of_submodule_matrix_lem⟩ := Set.exists_min_image T f hT coeff_ne_zero_of_val_lem
  let σ := Equiv.swap (0 : Fin (m + 1)) i₁
  have hd : IsUnit (P₁.1.submatrix id σ).det := by
    rw [Matrix.det_permute']
    exact (Units.isUnit _).mul (matrix_det_eq_lem_12 P₁)
  refine ⟨Matrix.nonsingInvUnit _ hd, fun P i => ?_⟩
  have hc : matrixLinearDef_1070 (Matrix.nonsingInvUnit _ hd).1 0 = a := by
    rw [← hP₁]
    ext k
    simp [matrixLinearDef_1070, Matrix.nonsingInvUnit, σ]
  rw [hc]
  by_cases h : f (matrixLinearDef_1070 P.1 i) ≤ R
  · exact artin_galois_exists_of_submodule_matrix_lem _ ⟨h, P, i, rfl⟩
  · push_neg at h
    exact h_mem_hyp_1580.trans h.le

theorem det_prod_le_lem : ∀ m : ℕ, ∀ Q : CoreArithmeticNs1920 m ℝ, Q.PosDef →
    ∃ P : matrixLinearDef_768 m, ∏ i, matrixLinearDef_1372 Q (matrixLinearDef_646 (matrixLinearDef_1070 P.1 i)) ≤ 2 ^ (m * m) * Q.det := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨1, by simp⟩
  | succ m ih =>
    intro Q hQ
    obtain ⟨P₀, hP₀⟩ := matrix_linear_le_lem_2260 Q hQ
    set A := matrixLinearDef_784 P₀.1 with hA
    have h_not_hyp_8 : IsUnit A.det := by
      rw [hA, det_eq_lem_48]
      rcases Int.isUnit_iff.mp (matrix_det_eq_lem_12 P₀) with h1 | h1 <;> simp [h1]
    have h_eq_hyp_3748 : Function.Injective A.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr h_not_hyp_8)
    set Q₁ := Aᵀ * Q * A with hQ₁
    have h_step_hyp_61068 : Q₁.PosDef := by
      have := hQ.conjTranspose_mul_mul_same h_eq_hyp_3748
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    have hsym : ∀ i j, Q₁ i j = Q₁ j i := fun i j => by
      have := h_step_hyp_61068.isHermitian.apply i j
      simpa using this.symm
    have h_ne_zero_hyp_104 : ∀ v, v ≠ 0 → 0 < matrixLinearDef_1372 Q₁ v := fun v core_arithmetic_eq_lem_15176 => by
      have := h_step_hyp_61068.dotProduct_mulVec_pos core_arithmetic_eq_lem_15176
      simpa [matrixLinearDef_1372] using this
    have h_le_hyp_13742 : ∀ v, 0 ≤ matrixLinearDef_1372 Q₁ v := fun v => by
      have := h_step_hyp_61068.posSemidef.dotProduct_mulVec_nonneg v
      simpa [matrixLinearDef_1372] using this
    set l := Q₁ 0 0 with hl
    have h_card_eq_hyp_40 : l = matrixLinearDef_1372 Q (matrixLinearDef_646 (matrixLinearDef_1070 P₀.1 0)) := by
      have e0 : matrixLinearDef_646 (matrixLinearDef_1070 P₀.1 0) = A *ᵥ Pi.single 0 1 := by
        ext k
        simp [matrixLinearDef_646, matrixLinearDef_1070, A, matrixLinearDef_784]
      rw [e0, ← matrix_linear_eq_lem_12842]
      simp [matrixLinearDef_1372, Q₁, l]
    have h_lt_hyp_852 : 0 < l := h_step_hyp_61068.diag_pos
    set Q' : CoreArithmeticNs1920 m ℝ := Matrix.of fun i j => Q₁ i.succ j.succ - Q₁ i.succ 0 * Q₁ 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q₁ 0 j.succ * w j) / l with hβ
    have coreArithmeticDef_2274 : ∀ (t : ℝ) (w : Fin m → ℝ), matrixLinearDef_1372 Q₁ (Fin.cons t w) = l * (t + β w) ^ 2 + matrixLinearDef_1372 Q' w := by
      intro t w
      set S := ∑ j, Q₁ 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q₁ i.succ 0 * t + ∑ j, Q₁ i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j - S * S / l := by
        have core_arithmetic_prop_lem_2620 : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q₁ i.succ j.succ * w j - (Q₁ 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q₁ i.succ j.succ * w j - Q₁ i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [core_arithmetic_prop_lem_2620, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [matrixLinearDef_1372, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have h_step_hyp_55984 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have h_step_hyp_56960 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos h_step_hyp_55984 fun w hw => ?_
      have coeff_ne_zero_of_val_lem : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := h_ne_zero_hyp_104 _ coeff_ne_zero_of_val_lem
      rw [coreArithmeticDef_2274] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [matrixLinearDef_1372] using h1
    have h_le_hyp_14270 : ∀ v, 0 ≤ matrixLinearDef_1372 Q' v := fun v => by
      have := h_step_hyp_56960.posSemidef.dotProduct_mulVec_nonneg v
      simpa [matrixLinearDef_1372] using this
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    have diff_det_eq_of_matrix_lem_6 : Q.det = l * Q'.det := by
      have h_det_hyp_22 : Q₁.det = Q.det := by
        have hsq := matrix_det_abs_eq_zero_lem P₀
        rw [← hA] at hsq
        rw [hQ₁, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        calc A.det * Q.det * A.det = Q.det * A.det ^ 2 := by ring
          _ = Q.det := by rw [hsq, mul_one]
      let E : CoreArithmeticNs1920 (m + 1) ℝ := Matrix.of fun i j =>
        if j = 0 then (if i = 0 then 1 else -(Q₁ i 0 / l)) else (if i = j then 1 else 0)
      have hE : E.det = 1 := by
        rw [← Matrix.det_transpose, det_eq_of_matrix_lem_72 _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
        have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
          ext i j
          simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
        rw [hsub]
        simp [E]
      have h_le_hyp_1350 : (E * Q₁).det = l * Q'.det := by
        rw [det_eq_of_matrix_lem_72]
        · congr 1
          · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
          · congr 1
            ext i j
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
            ring
        · intro i
          simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
          field_simp
          ring
      rw [← h_det_hyp_22, ← h_le_hyp_1350, Matrix.det_mul E Q₁, hE, one_mul]
    obtain ⟨P', hP'⟩ := ih Q' h_step_hyp_56960
    set r : Fin m → ℤ := fun j => round (-(β (matrixLinearDef_646 (matrixLinearDef_1070 P'.1 j)))) with hr
    let B : CoreArithmeticNs1920 (m + 1) ℤ := Matrix.of (Fin.cons (Fin.cons 1 r) (fun i => Fin.cons 0 (P'.1 i)))
    have h_step_hyp_16512 : IsUnit B.det := by
      rw [det_eq_of_matrix_lem_72 B (fun i => by simp [B])]
      have hsub : B.submatrix Fin.succ Fin.succ = P'.1 := by
        ext i j
        simp [B]
      rw [hsub]
      simpa [B] using matrix_det_eq_lem_12 P'
    let MatrixLinearNs1492 : matrixLinearDef_768 (m + 1) := Matrix.nonsingInvUnit B h_step_hyp_16512
    refine ⟨P₀ * MatrixLinearNs1492, ?_⟩
    have hcol : ∀ j, matrixLinearDef_1372 Q (matrixLinearDef_646 (matrixLinearDef_1070 (P₀ * MatrixLinearNs1492).1 j)) = matrixLinearDef_1372 Q₁ (matrixLinearDef_646 (matrixLinearDef_1070 B j)) := by
      intro j
      show matrixLinearDef_1372 Q (matrixLinearDef_646 (matrixLinearDef_1070 (P₀.1 * B) j)) = _
      rw [matrix_det_eq_lem_272, matrix_linear_eq_lem_3942, hQ₁, matrix_linear_eq_lem_12842]
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j, l ≤ matrixLinearDef_1372 Q₁ (matrixLinearDef_646 (matrixLinearDef_1070 B j)) := fun j => by
      rw [← hcol, h_card_eq_hyp_40]
      exact hP₀ _ j
    have hc0 : matrixLinearDef_1372 Q₁ (matrixLinearDef_646 (matrixLinearDef_1070 B 0)) = l := by
      have e : matrixLinearDef_646 (matrixLinearDef_1070 B 0) = Fin.cons (1 : ℝ) 0 := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, matrixLinearDef_646, matrixLinearDef_1070]
      rw [e, coreArithmeticDef_2274]
      simp [hβ, matrixLinearDef_1372]
    have hcs : ∀ j, matrixLinearDef_1372 Q₁ (matrixLinearDef_646 (matrixLinearDef_1070 B j.succ)) =
        l * ((r j : ℝ) + β (matrixLinearDef_646 (matrixLinearDef_1070 P'.1 j))) ^ 2 + matrixLinearDef_1372 Q' (matrixLinearDef_646 (matrixLinearDef_1070 P'.1 j)) := by
      intro j
      have e : matrixLinearDef_646 (matrixLinearDef_1070 B j.succ) = Fin.cons (r j : ℝ) (matrixLinearDef_646 (matrixLinearDef_1070 P'.1 j)) := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, matrixLinearDef_646, matrixLinearDef_1070]
      rw [e, coreArithmeticDef_2274]
    have hb : ∀ j, matrixLinearDef_1372 Q₁ (matrixLinearDef_646 (matrixLinearDef_1070 B j.succ)) ≤ 2 * matrixLinearDef_1372 Q' (matrixLinearDef_646 (matrixLinearDef_1070 P'.1 j)) := by
      intro j
      have hs : |(r j : ℝ) + β (matrixLinearDef_646 (matrixLinearDef_1070 P'.1 j))| ≤ 1 / 2 := by
        have := abs_sub_round (-(β (matrixLinearDef_646 (matrixLinearDef_1070 P'.1 j))))
        rw [abs_sub_comm] at this
        simpa [hr, sub_neg_eq_add] using this
      have h_le_hyp_1842 : ((r j : ℝ) + β (matrixLinearDef_646 (matrixLinearDef_1070 P'.1 j))) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hs
        nlinarith
      have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 j.succ
      have h2 := hcs j
      have h3 := mul_le_mul_of_nonneg_left h_le_hyp_1842 h_lt_hyp_852.le
      have h4 := h_le_hyp_14270 (matrixLinearDef_646 (matrixLinearDef_1070 P'.1 j))
      linarith
    rw [Fin.prod_univ_succ]
    simp only [hcol]
    rw [hc0]
    have deriv_coeff_nat_deg_le_lem_6 : (2 : ℝ) ^ m * 2 ^ (m * m) ≤ 2 ^ ((m + 1) * (m + 1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have h_mvpoly_poly_hyp_16 := h_step_hyp_56960.det_pos
    calc l * ∏ j : Fin m, matrixLinearDef_1372 Q₁ (matrixLinearDef_646 (matrixLinearDef_1070 B j.succ))
        ≤ l * ∏ j : Fin m, (2 * matrixLinearDef_1372 Q' (matrixLinearDef_646 (matrixLinearDef_1070 P'.1 j))) := by
          apply mul_le_mul_of_nonneg_left _ h_lt_hyp_852.le
          exact Finset.prod_le_prod₀ (fun j _ => h_le_hyp_13742 _) (fun j _ => hb j)
      _ = l * (2 ^ m * ∏ j : Fin m, matrixLinearDef_1372 Q' (matrixLinearDef_646 (matrixLinearDef_1070 P'.1 j))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ l * (2 ^ m * (2 ^ (m * m) * Q'.det)) := by gcongr
      _ = (2 ^ m * 2 ^ (m * m)) * (l * Q'.det) := by ring
      _ ≤ 2 ^ ((m + 1) * (m + 1)) * (l * Q'.det) := by gcongr
      _ = 2 ^ ((m + 1) * (m + 1)) * Q.det := by rw [diff_det_eq_of_matrix_lem_6]

theorem abs_lt_lem_286 (D : PolynomialRingsNs280) (hS : IsPolynomialRingsNeZeroPred D) : 0 < D.n := by
  rcases Nat.eq_zero_or_pos D.n with h | h
  · exfalso
    apply hS.1
    funext i
    have := i.2
    exact absurd this (by omega)
  · exact h

theorem matrix_linear_mem_lem_412 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : (D.exp_norm_exists_lem_6 y).PosDef := by
  have h1 : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset (matrix_linear_nonempty_lem_12 D.L) D.y₀ hy
  simp only [matrix_linear_nonempty_lem_12, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem det_abs_eq_lem_12 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) :
    (D.exp_norm_exists_lem_6 y).det = |(((matrix_linear_mem_lem_2370 D.L ℤ).det : ℤ) : ℝ)| := by
  have hpos := (matrix_linear_mem_lem_412 D hy).det_pos
  have h1 : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset (matrix_linear_nonempty_lem_12 D.L) D.y₀ hy
  simp only [matrix_linear_nonempty_lem_12, Set.mem_ofPred_eq] at h1
  obtain ⟨h3, -⟩ := h1
  set A := ad D.L ℝ y with hA
  have val_fld_5760 : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  have hT : (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 := by
    calc (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
          module
      _ = 1 := by rw [val_fld_5760, add_neg_cancel, smul_zero, add_zero]
  have h_step_hyp_60940 : (1 + (2 : ℝ) • A ^ 2).det * (1 + (2 : ℝ) • A ^ 2).det = 1 := by
    rw [← Matrix.det_mul, hT, Matrix.det_one]
  have h_abs_hyp_84 : |(1 + (2 : ℝ) • A ^ 2).det| = 1 := by
    have h := abs_mul_abs_self (1 + (2 : ℝ) • A ^ 2).det
    rw [h_step_hyp_60940] at h
    rcases mul_self_eq_one_iff.mp h with h' | h'
    · exact h'
    · have := abs_nonneg (1 + (2 : ℝ) • A ^ 2).det
      linarith
  have hK : matrix_linear_mem_lem_2370 D.L ℝ = matrixLinearDef_784 (matrix_linear_mem_lem_2370 D.L ℤ) := by
    ext i j
    simp [matrix_linear_mem_lem_2370, matrixLinearDef_784]
  rw [← abs_of_pos hpos]
  show |(-(matrix_linear_mem_lem_2370 D.L ℝ * (1 + (2 : ℝ) • A ^ 2))).det| = _
  rw [Matrix.det_neg, Matrix.det_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, h_abs_hyp_84,
    mul_one, hK, det_eq_lem_48]

theorem prod_le_lem_132 {n : ℕ} (f : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) (hf : ∀ i, μ ≤ f i) (j : Fin n) :
    f j * μ ^ (n - 1) ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  apply mul_le_mul_of_nonneg_left _ (hμ.le.trans (hf j))
  have hc : (Finset.univ.erase j).card = n - 1 := by simp [Finset.card_erase_of_mem]
  calc μ ^ (n - 1) = ∏ _i ∈ Finset.univ.erase j, μ := by rw [Finset.prod_const, hc]
    _ ≤ ∏ i ∈ Finset.univ.erase j, f i := Finset.prod_le_prod₀ (fun i _ => hμ.le) (fun i _ => hf i)

theorem det_abs_exists_lem {m : ℕ} (a : Fin m → ℤ) : matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = matrixLinearDef_646 a := by
  ext k
  simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrixLinearDef_646]

theorem matrix_linear_le_of_det_abs_lem_6 (N : ℕ) (D : PolynomialRingsNs280) (X : ℕ) (hn : D.n ≤ N) (hS : IsPolynomialRingsNeZeroPred D) (hX : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X)
    (Z : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (hT : MatrixLinearReductionNs D Z y) :
      ∃ P : matrixLinearDef_768 D.n, ∀ i, euclid_norm_eq_lem_8 D y (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (P.1ᵀ i))) ≤ (X + Z + 2) ^ (N * N + N + 1) := by
  obtain ⟨hy, h_step_hyp_7972⟩ := hT
  have hQ := matrix_linear_mem_lem_412 D hy
  obtain ⟨P, hP⟩ := det_prod_le_lem D.n (D.exp_norm_exists_lem_6 y) hQ
  refine ⟨P, fun i => ?_⟩
  have hnpos := abs_lt_lem_286 D hS
  have e : ∀ i, euclid_norm_eq_lem_8 D y (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (P.1ᵀ i))) = matrixLinearDef_1372 (D.exp_norm_exists_lem_6 y) (matrixLinearDef_646 (matrixLinearDef_1070 P.1 i)) := by
    intro i
    rw [det_abs_exists_lem]
    rfl
  have h_step_hyp_16906 : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * matrixLinearDef_1372 (D.exp_norm_exists_lem_6 y) (matrixLinearDef_646 a) := by
    intro a ha
    have := h_step_hyp_7972 a ha
    rw [det_abs_exists_lem] at this
    exact this
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ Z := by
    have coeff_ne_zero_of_val_lem : (Pi.single (⟨0, hnpos⟩ : Fin D.n) (1 : ℤ) : Fin D.n → ℤ) ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hnpos⟩
      simp at this
    have h1 := h_step_hyp_16906 _ coeff_ne_zero_of_val_lem
    rcases Nat.eq_zero_or_pos Z with hz | hz
    · rw [hz] at h1
      simp at h1
      linarith
    · exact_mod_cast hz
  have h_lt_hyp_530 : (0 : ℝ) < Z := by linarith
  have hcol : ∀ i, matrixLinearDef_1070 P.1 i ≠ 0 := by
    intro i h
    have hc : matrixLinearDef_1070 P.1 i = P.1 *ᵥ Pi.single i 1 := by
      ext k
      simp [matrixLinearDef_1070, Matrix.mulVec_single_one]
    have h2 : (P⁻¹).1 *ᵥ (P.1 *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← hc, h, Matrix.mulVec_zero] at h2
    have := congrFun h2 i
    simp at this
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i, 1 / (Z : ℝ) ≤ matrixLinearDef_1372 (D.exp_norm_exists_lem_6 y) (matrixLinearDef_646 (matrixLinearDef_1070 P.1 i)) := by
    intro i
    rw [div_le_iff₀ h_lt_hyp_530]
    have := h_step_hyp_16906 _ (hcol i)
    linarith
  have diff_det_eq_of_matrix_lem_6 : (D.exp_norm_exists_lem_6 y).det ≤ X := by
    rw [det_abs_eq_lem_12 D hy]
    have : |(((matrix_linear_mem_lem_2370 D.L ℤ).det : ℤ) : ℝ)| = ((|(matrix_linear_mem_lem_2370 D.L ℤ).det| : ℤ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hX
  have hb := (prod_le_lem_132 _ (by positivity) polynomial_rings_le_of_mvpoly_poly_lem_152 i).trans
    (hP.trans (mul_le_mul_of_nonneg_left diff_det_eq_of_matrix_lem_6 (by positivity)))
  rw [e]
  set q := matrixLinearDef_1372 (D.exp_norm_exists_lem_6 y) (matrixLinearDef_646 (matrixLinearDef_1070 P.1 i))
  set n := D.n
  have hq : q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := by
    have h_norm_lt_hyp_2 : (0 : ℝ) < (Z : ℝ) ^ (n - 1) := by positivity
    rw [one_div, inv_pow] at hb
    have := mul_le_mul_of_nonneg_right hb h_norm_lt_hyp_2.le
    rwa [mul_assoc, inv_mul_cancel₀ h_norm_lt_hyp_2.ne', mul_one] at this
  set b : ℝ := X + Z + 2
  have h_step_hyp_61424 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_diff_hyp : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have h_le_hyp_11880 : (X : ℝ) ≤ b := by show (X : ℝ) ≤ X + Z + 2; linarith
  have h_le_hyp_776 : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  calc q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := hq
    _ ≤ b ^ (n * n) * b ^ 1 * b ^ (n - 1) := by gcongr; rw [pow_one]; exact h_le_hyp_11880
    _ = b ^ (n * n + 1 + (n - 1)) := by rw [pow_add, pow_add]
    _ ≤ b ^ (N * N + N + 1) := by
        apply pow_le_pow_right₀ h1b
        have : n * n ≤ N * N := Nat.mul_le_mul hn hn
        omega

theorem matrix_linear_le_of_det_abs_lem_2 (N : ℕ) : ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) (X : ℕ), D.n ≤ N → IsPolynomialRingsNeZeroPred D → |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X →
    ∀ (Z : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ), MatrixLinearReductionNs D Z y →
      ∃ P : matrixLinearDef_768 D.n, ∀ i, euclid_norm_eq_lem_8 D y (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (P.1ᵀ i))) ≤ (X + Z + 2) ^ c :=
  ⟨N * N + N + 1, fun D X hn hS hX Z y hT => matrix_linear_le_of_det_abs_lem_6 N D X hn hS hX Z y hT⟩

def matrixLinearDef_272 (D : PolynomialRingsNs280) (i : Fin D.n) : CoreArithmeticNs1920 D.n ℝ := (D.L.c i).map (Int.cast : ℤ → ℝ)
def sumDef_308 (D : PolynomialRingsNs280) (a b : IsPolynomialRingsEqPred490 D.n ℝ) : ℝ := a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ b

theorem sum_eq_lem_2126 (D : PolynomialRingsNs280) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℝ x = ∑ i, x i • matrixLinearDef_272 D i := rfl

theorem sum_eq_lem_2112 (D : PolynomialRingsNs280) (i j : Fin D.n) :
    matrixLinearDef_272 D i * matrixLinearDef_272 D j - matrixLinearDef_272 D j * matrixLinearDef_272 D i = ∑ k, ((D.L.c i k j : ℤ) : ℝ) • matrixLinearDef_272 D k := by
  ext p q
  have h := congrFun (congrFun (D.L.jac i j) p) q
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [matrixLinearDef_272, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact_mod_cast h

theorem matrix_linear_eq_lem_3070 (D : PolynomialRingsNs280) (v w : IsPolynomialRingsEqPred490 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ v *ᵥ w) = ad D.L ℝ v * ad D.L ℝ w - ad D.L ℝ w * ad D.L ℝ v := by
  have e1 : ad D.L ℝ v * ad D.L ℝ w = ∑ i, ∑ j, (v i * w j) • (matrixLinearDef_272 D i * matrixLinearDef_272 D j) := by
    rw [sum_eq_lem_2126, sum_eq_lem_2126, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have e2 : ad D.L ℝ w * ad D.L ℝ v = ∑ i, ∑ j, (v i * w j) • (matrixLinearDef_272 D j * matrixLinearDef_272 D i) := by
    rw [sum_eq_lem_2126, sum_eq_lem_2126, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (w _) (v _)]
  have matrix_linear_eq_lem_9940 : ∑ i, ∑ j, (v i * w j) • (matrixLinearDef_272 D i * matrixLinearDef_272 D j - matrixLinearDef_272 D j * matrixLinearDef_272 D i) =
      ∑ k, (∑ i, ∑ j, v i * w j * (D.L.c i k j : ℝ)) • matrixLinearDef_272 D k := by
    simp only [sum_eq_lem_2112, Finset.smul_sum, smul_smul, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  rw [matrix_linear_eq_lem_9940, sum_eq_lem_2126]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp only [Matrix.mulVec, dotProduct, sum_eq_lem_2126, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matrixLinearDef_272,
    Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem matrix_eq_lem_2740 (D : PolynomialRingsNs280) (a b : IsPolynomialRingsEqPred490 D.n ℝ) : sumDef_308 D a b = (ad D.L ℝ a * ad D.L ℝ b).trace := by
  rw [sum_eq_lem_2126, sum_eq_lem_2126, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  simp only [sumDef_308, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : (matrix_linear_mem_lem_2370 D.L ℝ) i j = (matrixLinearDef_272 D i * matrixLinearDef_272 D j).trace := by
    simp only [matrix_linear_mem_lem_2370, Matrix.of_apply, matrixLinearDef_272, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
    push_cast
    rfl
  rw [this]
  ring

theorem matrix_eq_lem_2932 (D : PolynomialRingsNs280) (a b : IsPolynomialRingsEqPred490 D.n ℝ) : sumDef_308 D a b = sumDef_308 D b a := by
  rw [matrix_eq_lem_2740, matrix_eq_lem_2740, Matrix.trace_mul_comm]

theorem matrix_linear_eq_lem_7210 (D : PolynomialRingsNs280) (v a b : IsPolynomialRingsEqPred490 D.n ℝ) :
    sumDef_308 D (ad D.L ℝ v *ᵥ a) b = -sumDef_308 D a (ad D.L ℝ v *ᵥ b) := by
  rw [matrix_eq_lem_2740, matrix_eq_lem_2740, matrix_linear_eq_lem_3070, matrix_linear_eq_lem_3070]
  simp only [sub_mul, mul_sub, Matrix.trace_sub]
  have h1 := Matrix.trace_mul_cycle (ad D.L ℝ a) (ad D.L ℝ b) (ad D.L ℝ v)
  simp only [mul_assoc] at h1 ⊢
  rw [← h1]
  ring

theorem matrix_linear_eq_lem_7286 (D : PolynomialRingsNs280) (x z : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℝ (x + z) = ad D.L ℝ x + ad D.L ℝ z := by
  simp only [sum_eq_lem_2126, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem matrix_linear_eq_lem_6288 (D : PolynomialRingsNs280) (x z : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℝ (x - z) = ad D.L ℝ x - ad D.L ℝ z := by
  simp only [sum_eq_lem_2126, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem matrix_eq_lem_2264 (D : PolynomialRingsNs280) (x z : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℝ x *ᵥ z = -(ad D.L ℝ z *ᵥ x) := by
  ext k
  simp only [sum_eq_lem_2126, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, matrixLinearDef_272, Matrix.map_apply,
    smul_eq_mul, Pi.neg_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.L.alt j i k]
  push_cast
  ring

theorem matrix_linear_eq_lem_5234 (D : PolynomialRingsNs280) (y u w : IsPolynomialRingsEqPred490 D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ w + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ w) := by
  rw [matrix_linear_eq_lem_3070, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

def matrixLinearDef_818 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2

theorem matrix_linear_mem_lem_1150 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := by
  have h1 : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset (matrix_linear_nonempty_lem_12 D.L) D.y₀ hy
  simp only [matrix_linear_nonempty_lem_12, Set.mem_ofPred_eq] at h1
  exact h1.1

theorem matrix_linear_eq_lem_1070 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : matrixLinearDef_818 D y * matrixLinearDef_818 D y = 1 := by
  have h3 := matrix_linear_mem_lem_1150 D hy
  set A := ad D.L ℝ y
  have val_fld_5760 : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  calc matrixLinearDef_818 D y * matrixLinearDef_818 D y = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
        simp only [matrixLinearDef_818, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
        module
    _ = 1 := by rw [val_fld_5760, add_neg_cancel, smul_zero, add_zero]

theorem matrix_linear_mem_lem_560 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.exp_norm_exists_lem_6 y = -(matrix_linear_mem_lem_2370 D.L ℝ * matrixLinearDef_818 D y) := rfl

theorem matrix_linear_eq_lem_264 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ v)) = -(ad D.L ℝ y *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, ← matrix_linear_mem_lem_1150 D hy]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem matrix_linear_eq_lem_7822 (D : PolynomialRingsNs280) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℝ (-x) = -ad D.L ℝ x := by
  simp only [sum_eq_lem_2126, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem matrix_linear_eq_zero_lem_918 (D : PolynomialRingsNs280) (t : ℝ) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℝ (t • x) = t • ad D.L ℝ x := by
  simp only [sum_eq_lem_2126, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem matrix_linear_eq_zero_lem_1380 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (u w : IsPolynomialRingsEqPred490 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) = 0 := by
  have d : ∀ a b, ad D.L ℝ y *ᵥ (ad D.L ℝ a *ᵥ b) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ a) *ᵥ b + ad D.L ℝ a *ᵥ (ad D.L ℝ y *ᵥ b) := fun a b => matrix_linear_eq_lem_5234 D y a b
  have matrix_linear_eq_lem_12938 := matrix_linear_eq_lem_264 D hy
  have e1 := d u w
  have e2 := d (ad D.L ℝ y *ᵥ u) w
  have matrix_linear_eq_lem_9940 := d u (ad D.L ℝ y *ᵥ w)
  have matrix_linear_eq_lem_662 := d (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) w
  have matrix_linear_eq_lem_8308 := d (ad D.L ℝ y *ᵥ u) (ad D.L ℝ y *ᵥ w)
  have core_arithmetic_eq_lem_18972 := d u (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  have h_step_hyp_46682 : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [e1, Matrix.mulVec_add, e2, matrix_linear_eq_lem_9940]
    module
  have h_step_hyp_15564 : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w))) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u))) *ᵥ w
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w))
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) := by
    rw [h_step_hyp_46682, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972]
    module
  have h := matrix_linear_eq_lem_12938 (ad D.L ℝ u *ᵥ w)
  rw [h_step_hyp_15564, e1, matrix_linear_eq_lem_12938 u, matrix_linear_eq_lem_12938 w, matrix_linear_eq_lem_7822, Matrix.neg_mulVec, Matrix.mulVec_neg] at h
  have h3 : (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) = 0 := by
    linear_combination (norm := module) h
  have h_eq_hyp_9622 := congrArg (fun z => (3 : ℝ)⁻¹ • z) h3
  simpa [smul_smul] using h_eq_hyp_9622

theorem matrix_linear_eq_lem_11152 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (u w : IsPolynomialRingsEqPred490 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  have h := matrix_linear_eq_zero_lem_1380 D hy (ad D.L ℝ y *ᵥ u) w
  rw [matrix_linear_eq_lem_264 D hy, matrix_linear_eq_lem_7822, Matrix.neg_mulVec] at h
  linear_combination (norm := module) -h

theorem matrix_eq_lem_1260 {m : ℕ} (t : ℝ) (M : CoreArithmeticNs1920 m ℝ) (v : Fin m → ℝ) : (t • M) *ᵥ v = t • (M *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem matrix_linear_eq_lem_13422 (D : PolynomialRingsNs280) (y z : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrixLinearDef_818 D y *ᵥ z = z + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ z)) := by
  rw [matrixLinearDef_818, Matrix.add_mulVec, Matrix.one_mulVec, matrix_eq_lem_1260, pow_two, ← Matrix.mulVec_mulVec]

theorem matrix_linear_eq_lem_3220 (D : PolynomialRingsNs280) (y u w : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
      + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  rw [matrix_linear_eq_lem_5234 D y u w, Matrix.mulVec_add, matrix_linear_eq_lem_5234 D y (ad D.L ℝ y *ᵥ u) w, matrix_linear_eq_lem_5234 D y u (ad D.L ℝ y *ᵥ w)]
  module

theorem matrix_linear_eq_lem_2700 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (u w : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrixLinearDef_818 D y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (matrixLinearDef_818 D y *ᵥ u) *ᵥ (matrixLinearDef_818 D y *ᵥ w) := by
  rw [matrix_linear_eq_lem_13422, matrix_linear_eq_lem_13422, matrix_linear_eq_lem_13422, matrix_linear_eq_lem_3220, matrix_linear_eq_lem_7286, matrix_linear_eq_zero_lem_918, Matrix.add_mulVec, matrix_eq_lem_1260, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← matrix_linear_eq_lem_11152 D hy]
  module

theorem matrix_linear_eq_lem_9460 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) :
    ad D.L ℝ (matrixLinearDef_818 D y *ᵥ v) = matrixLinearDef_818 D y * ad D.L ℝ v * matrixLinearDef_818 D y := by
  have H : ∀ w, (matrixLinearDef_818 D y * ad D.L ℝ v * matrixLinearDef_818 D y) *ᵥ w = ad D.L ℝ (matrixLinearDef_818 D y *ᵥ v) *ᵥ w := by
    intro w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matrix_linear_eq_lem_2700 D hy, Matrix.mulVec_mulVec w (matrixLinearDef_818 D y) (matrixLinearDef_818 D y),
      matrix_linear_eq_lem_1070 D hy, Matrix.one_mulVec]
  ext i j
  have := congrFun (H (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this.symm

theorem matrix_linear_eq_lem_2728 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (a b : IsPolynomialRingsEqPred490 D.n ℝ) :
    sumDef_308 D (matrixLinearDef_818 D y *ᵥ a) (matrixLinearDef_818 D y *ᵥ b) = sumDef_308 D a b := by
  rw [matrix_eq_lem_2740, matrix_eq_lem_2740, matrix_linear_eq_lem_9460 D hy, matrix_linear_eq_lem_9460 D hy]
  have hθ := matrix_linear_eq_lem_1070 D hy
  set θ := matrixLinearDef_818 D y
  have e : θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by
    calc θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * ad D.L ℝ a * (θ * θ) * ad D.L ℝ b * θ := by
          simp only [mul_assoc]
      _ = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by rw [hθ, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, hθ, one_mul]

def matrixLinearDef_1074 (D : PolynomialRingsNs280) (y a b : IsPolynomialRingsEqPred490 D.n ℝ) : ℝ := a ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ b

theorem matrix_mem_lem_24 (D : PolynomialRingsNs280) (y a b : IsPolynomialRingsEqPred490 D.n ℝ) : matrixLinearDef_1074 D y a b = -sumDef_308 D a (matrixLinearDef_818 D y *ᵥ b) := by
  simp only [matrixLinearDef_1074, matrix_linear_mem_lem_560, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, sumDef_308]

theorem matrix_linear_eq_lem_1574 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (a b : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrixLinearDef_1074 D y a b = matrixLinearDef_1074 D y b a := by
  rw [matrix_mem_lem_24, matrix_mem_lem_24, ← matrix_linear_eq_lem_2728 D hy a, Matrix.mulVec_mulVec, matrix_linear_eq_lem_1070 D hy, Matrix.one_mulVec,
    matrix_eq_lem_2932]

theorem matrix_linear_eq_lem_12762 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (v a b : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrixLinearDef_1074 D y (ad D.L ℝ v *ᵥ a) b = -matrixLinearDef_1074 D y a (ad D.L ℝ (matrixLinearDef_818 D y *ᵥ v) *ᵥ b) := by
  rw [matrix_mem_lem_24, matrix_mem_lem_24, matrix_linear_eq_lem_7210, matrix_linear_eq_lem_9460 D hy]
  have e : matrixLinearDef_818 D y *ᵥ ((matrixLinearDef_818 D y * ad D.L ℝ v * matrixLinearDef_818 D y) *ᵥ b) = ad D.L ℝ v *ᵥ (matrixLinearDef_818 D y *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, matrix_linear_eq_lem_1070 D hy, one_mul, ← Matrix.mulVec_mulVec]
  rw [e]

theorem matrix_linear_le_lem_1278 {m : ℕ} (M : CoreArithmeticNs1920 m ℝ) (hs : ∀ a b, a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a) (hp : ∀ v, 0 ≤ v ⬝ᵥ M *ᵥ v)
    (a b : Fin m → ℝ) : (a ⬝ᵥ M *ᵥ b) ^ 2 ≤ (a ⬝ᵥ M *ᵥ a) * (b ⬝ᵥ M *ᵥ b) := by
  set A := a ⬝ᵥ M *ᵥ a
  set B := a ⬝ᵥ M *ᵥ b
  set C := b ⬝ᵥ M *ᵥ b
  have hq : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have h := hp (a + t • b)
    have e : (a + t • b) ⬝ᵥ M *ᵥ (a + t • b) = A + 2 * t * B + t ^ 2 * C := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, A, B, C, hs b a]
      ring
    linarith
  have hC : 0 ≤ C := hp b
  rcases eq_or_lt_of_le hC with val_fld_5594 | h_mvpoly_poly_ne_zero_hyp_6
  · by_cases hB : B = 0
    · rw [hB, ← val_fld_5594]; simp
    · exfalso
      have h := hq (-(A + 1) / (2 * B))
      have e : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * C = -1 := by
        rw [← val_fld_5594]; field_simp; ring
      linarith
  · have h := hq (-B / C)
    have e : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp; ring
    rw [e] at h
    have : B ^ 2 / C ≤ A := by linarith
    rw [div_le_iff₀ h_mvpoly_poly_ne_zero_hyp_6] at this
    linarith

theorem matrix_linear_le_lem_2030 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ matrixLinearDef_1074 D y v v := by
  have := (matrix_linear_mem_lem_412 D hy).posSemidef.dotProduct_mulVec_nonneg v
  simpa [matrixLinearDef_1074] using this

theorem matrix_linear_le_lem_256 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (a b : IsPolynomialRingsEqPred490 D.n ℝ) :
    sumDef_308 D a b ^ 2 ≤ matrixLinearDef_1074 D y a a * matrixLinearDef_1074 D y b b := by
  have h := matrix_linear_le_lem_1278 (D.exp_norm_exists_lem_6 y) (fun a b => matrix_linear_eq_lem_1574 D hy a b) (fun v => matrix_linear_le_lem_2030 D hy v) a (matrixLinearDef_818 D y *ᵥ b)
  have e1 : a ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ (matrixLinearDef_818 D y *ᵥ b) = -sumDef_308 D a b := by
    rw [← matrixLinearDef_1074, matrix_mem_lem_24, Matrix.mulVec_mulVec, matrix_linear_eq_lem_1070 D hy, Matrix.one_mulVec]
  have e2 : (matrixLinearDef_818 D y *ᵥ b) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ (matrixLinearDef_818 D y *ᵥ b) = matrixLinearDef_1074 D y b b := by
    rw [← matrixLinearDef_1074, matrix_mem_lem_24, matrix_mem_lem_24, Matrix.mulVec_mulVec, matrix_linear_eq_lem_1070 D hy, Matrix.one_mulVec, matrix_eq_lem_2932]
  rw [e1, e2, neg_sq] at h
  simpa [matrixLinearDef_1074] using h

theorem abs_eq_lem_740 : ∀ m : ℕ, ∀ Q : CoreArithmeticNs1920 m ℝ, Q.PosDef → ∃ R : CoreArithmeticNs1920 m ℝ, Q = Rᵀ * R := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨0, by ext i; exact i.elim0⟩
  | succ m ih =>
    intro Q hQ
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have h_lt_hyp_742 : ∀ v, v ≠ 0 → 0 < matrixLinearDef_1372 Q v := fun v core_arithmetic_eq_lem_15176 => by
      have := hQ.dotProduct_mulVec_pos core_arithmetic_eq_lem_15176
      simpa [matrixLinearDef_1372] using this
    set l := Q 0 0 with hl
    have h_lt_hyp_852 : 0 < l := hQ.diag_pos
    set Q' : CoreArithmeticNs1920 m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have coreArithmeticDef_2274 : ∀ (t : ℝ) (w : Fin m → ℝ), matrixLinearDef_1372 Q (Fin.cons t w) = l * (t + β w) ^ 2 + matrixLinearDef_1372 Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have core_arithmetic_prop_lem_2620 : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [core_arithmetic_prop_lem_2620, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [matrixLinearDef_1372, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have h_step_hyp_55984 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have h_step_hyp_56960 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos h_step_hyp_55984 fun w hw => ?_
      have coeff_ne_zero_of_val_lem : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := h_lt_hyp_742 _ coeff_ne_zero_of_val_lem
      rw [coreArithmeticDef_2274] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [matrixLinearDef_1372] using h1
    obtain ⟨S, hS⟩ := ih Q' h_step_hyp_56960
    have polynomial_rings_eq_lem_5442 : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt h_lt_hyp_852.le
    have h_sqrt_le_hyp_68 : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr h_lt_hyp_852).ne'
    let R : CoreArithmeticNs1920 (m + 1) ℝ := Matrix.of (Fin.cons (Fin.cons (Real.sqrt l) (fun j => Q 0 j.succ / Real.sqrt l))
      (fun i => Fin.cons 0 (S i)))
    refine ⟨R, ?_⟩
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · simp [R, polynomial_rings_eq_lem_5442, l]
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hsym i.succ 0]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
      have h2 : Q' i j = ∑ k, S k i * S k j := by
        rw [hS]; simp [Matrix.mul_apply]
      rw [← h2]
      simp only [hQ', Matrix.of_apply]
      rw [hsym i.succ 0]
      field_simp
      rw [Real.sq_sqrt h_lt_hyp_852.le]
      ring

theorem matrix_linear_le_lem_164 {m : ℕ} (N : CoreArithmeticNs1920 m ℝ) (z : Fin m → ℝ) :
    (N *ᵥ z) ⬝ᵥ (N *ᵥ z) ≤ (Nᵀ * N).trace * (z ⬝ᵥ z) := by
  have e : (Nᵀ * N).trace = ∑ i, ∑ j, N i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp [sq]
  rw [e, Finset.sum_mul]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (N i) z
  simpa [sq] using h

theorem matrix_linear_eq_lem_1126 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) :
    (ad D.L ℝ v)ᵀ * D.exp_norm_exists_lem_6 y = -(D.exp_norm_exists_lem_6 y * ad D.L ℝ (matrixLinearDef_818 D y *ᵥ v)) := by
  ext i j
  have h := matrix_linear_eq_lem_12762 D hy v (Pi.single i 1) (Pi.single j 1)
  simp only [matrixLinearDef_1074, Matrix.mulVec_single_one, Matrix.col_apply] at h
  have e1 : ((ad D.L ℝ v)ᵀ * D.exp_norm_exists_lem_6 y) i j = (ad D.L ℝ v).col i ⬝ᵥ (D.exp_norm_exists_lem_6 y).col j := by
    simp [Matrix.mul_apply, dotProduct]
  have e2 : (D.exp_norm_exists_lem_6 y * ad D.L ℝ (matrixLinearDef_818 D y *ᵥ v)) i j =
      Pi.single i 1 ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ (ad D.L ℝ (matrixLinearDef_818 D y *ᵥ v)).col j := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Matrix.neg_apply, e1, e2]
  exact h

theorem matrix_linear_le_lem_624 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (v w : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrixLinearDef_1074 D y (ad D.L ℝ v *ᵥ w) (ad D.L ℝ v *ᵥ w) ≤ matrixLinearDef_1074 D y v v * matrixLinearDef_1074 D y w w := by
  have hpd := matrix_linear_mem_lem_412 D hy
  obtain ⟨R, hR⟩ := abs_eq_lem_740 D.n (D.exp_norm_exists_lem_6 y) hpd
  have diff_det_eq_of_matrix_lem_6 : IsUnit R.det := by
    have h := hpd.det_pos
    rw [hR, Matrix.det_mul, Matrix.det_transpose] at h
    exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h)
  have h1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R diff_det_eq_of_matrix_lem_6
  have h2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R diff_det_eq_of_matrix_lem_6
  set T := ad D.L ℝ v
  set N := R * T * R⁻¹
  have hnq : ∀ z, matrixLinearDef_1074 D y z z = (R *ᵥ z) ⬝ᵥ (R *ᵥ z) := by
    intro z
    have := matrix_linear_eq_lem_12842 1 R z
    simp only [Matrix.mul_one] at this
    rw [matrixLinearDef_1074, hR]
    simpa [matrixLinearDef_1372] using this
  have hN : N *ᵥ (R *ᵥ w) = R *ᵥ (T *ᵥ w) := by
    simp only [N, Matrix.mulVec_mulVec, mul_assoc, h2, mul_one]
  have hF := matrix_linear_le_lem_164 N (R *ᵥ w)
  rw [hN, ← hnq, ← hnq] at hF
  have matrix_linear_mem_lem_1702 : (Nᵀ * N).trace = matrixLinearDef_1074 D y v v := by
    have hadj := matrix_linear_eq_lem_1126 D hy v
    have e : Nᵀ * N = (R⁻¹)ᵀ * (Tᵀ * D.exp_norm_exists_lem_6 y * T) * R⁻¹ := by
      simp only [N, Matrix.transpose_mul, hR, mul_assoc]
    have h_eq_hyp_3164 : Tᵀ * D.exp_norm_exists_lem_6 y * T = -(D.exp_norm_exists_lem_6 y * ad D.L ℝ (matrixLinearDef_818 D y *ᵥ v) * T) := by
      rw [hadj, Matrix.neg_mul]
    have h_eq_hyp_2992 : (R⁻¹)ᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    have matrix_linear_eq_lem_9940 : (R⁻¹)ᵀ * (Tᵀ * D.exp_norm_exists_lem_6 y * T) * R⁻¹ = -(R * (ad D.L ℝ (matrixLinearDef_818 D y *ᵥ v) * T) * R⁻¹) := by
      rw [h_eq_hyp_3164, hR]
      calc (R⁻¹)ᵀ * -(Rᵀ * R * ad D.L ℝ (matrixLinearDef_818 D y *ᵥ v) * T) * R⁻¹
          = -(((R⁻¹)ᵀ * Rᵀ) * R * (ad D.L ℝ (matrixLinearDef_818 D y *ᵥ v) * T) * R⁻¹) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
        _ = -(R * (ad D.L ℝ (matrixLinearDef_818 D y *ᵥ v) * T) * R⁻¹) := by rw [h_eq_hyp_2992, one_mul]
    rw [e, matrix_linear_eq_lem_9940, Matrix.trace_neg, Matrix.trace_mul_cycle, h2, one_mul, ← matrix_eq_lem_2740, matrix_eq_lem_2932, matrix_mem_lem_24]
  rw [matrix_linear_mem_lem_1702] at hF
  exact hF

theorem matrix_eq_lem_600 (D : PolynomialRingsNs280) (a b c : IsPolynomialRingsEqPred490 D.n ℝ) : sumDef_308 D a (b + c) = sumDef_308 D a b + sumDef_308 D a c := by
  simp [sumDef_308, Matrix.mulVec_add, dotProduct_add]
theorem matrix_eq_lem_1572 (D : PolynomialRingsNs280) (a b : IsPolynomialRingsEqPred490 D.n ℝ) (t : ℝ) : sumDef_308 D a (t • b) = t * sumDef_308 D a b := by
  simp [sumDef_308, Matrix.mulVec_smul, dotProduct_smul]
theorem matrix_linear_eq_lem_13360 (D : PolynomialRingsNs280) (a b c : IsPolynomialRingsEqPred490 D.n ℝ) : sumDef_308 D (a + b) c = sumDef_308 D a c + sumDef_308 D b c := by
  simp [sumDef_308, add_dotProduct]

theorem matrix_linear_eq_lem_5182 (D : PolynomialRingsNs280) (x w : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrixLinearDef_1074 D x w w = -sumDef_308 D w w + 2 * sumDef_308 D (ad D.L ℝ x *ᵥ w) (ad D.L ℝ x *ᵥ w) := by
  rw [matrix_mem_lem_24, matrix_linear_eq_lem_13422, matrix_eq_lem_600, matrix_eq_lem_1572, matrix_eq_lem_2932 D w (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w)),
    matrix_linear_eq_lem_7210]
  ring

theorem matrix_linear_eq_zero_lem_370 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℝ y *ᵥ y = 0 := by
  have h := matrix_eq_lem_2264 D y y
  have : (2 : ℝ) • (ad D.L ℝ y *ᵥ y) = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  have h2 := congrArg (fun z => (2 : ℝ)⁻¹ • z) this
  simpa [smul_smul] using h2

theorem matrix_eq_lem_2314 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrixLinearDef_818 D y *ᵥ y = y := by
  rw [matrix_linear_eq_lem_13422, matrix_linear_eq_zero_lem_370, Matrix.mulVec_zero, smul_zero, add_zero]

theorem matrix_linear_eq_lem_1182 (D : PolynomialRingsNs280) (y a b c : IsPolynomialRingsEqPred490 D.n ℝ) : matrixLinearDef_1074 D y (a + b) c = matrixLinearDef_1074 D y a c + matrixLinearDef_1074 D y b c := by
  simp [matrixLinearDef_1074, add_dotProduct]
theorem matrix_eq_lem_506 (D : PolynomialRingsNs280) (y a b c : IsPolynomialRingsEqPred490 D.n ℝ) : matrixLinearDef_1074 D y a (b + c) = matrixLinearDef_1074 D y a b + matrixLinearDef_1074 D y a c := by
  simp [matrixLinearDef_1074, Matrix.mulVec_add, dotProduct_add]
theorem matrix_linear_eq_lem_7464 (D : PolynomialRingsNs280) (y a b c : IsPolynomialRingsEqPred490 D.n ℝ) : matrixLinearDef_1074 D y (a - b) c = matrixLinearDef_1074 D y a c - matrixLinearDef_1074 D y b c := by
  simp [matrixLinearDef_1074, sub_dotProduct]
theorem matrix_le_lem_32 (D : PolynomialRingsNs280) (y a b c : IsPolynomialRingsEqPred490 D.n ℝ) : matrixLinearDef_1074 D y a (b - c) = matrixLinearDef_1074 D y a b - matrixLinearDef_1074 D y a c := by
  simp [matrixLinearDef_1074, Matrix.mulVec_sub, dotProduct_sub]

theorem matrix_linear_le_lem_2284 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (w : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrixLinearDef_1074 D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) ≤ matrixLinearDef_1074 D y w w := by
  have hadj : ∀ a b, matrixLinearDef_1074 D y (ad D.L ℝ y *ᵥ a) b = -matrixLinearDef_1074 D y a (ad D.L ℝ y *ᵥ b) := by
    intro a b
    have := matrix_linear_eq_lem_12762 D hy y a b
    rwa [matrix_eq_lem_2314] at this
  have matrix_linear_eq_lem_12938 := matrix_linear_eq_lem_264 D hy w
  have hneg : ∀ a b, matrixLinearDef_1074 D y a (-b) = -matrixLinearDef_1074 D y a b := fun a b => by simp [matrixLinearDef_1074, Matrix.mulVec_neg]
  have h1 : matrixLinearDef_1074 D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) =
      -matrixLinearDef_1074 D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := hadj w (ad D.L ℝ y *ᵥ w)
  have h2 : matrixLinearDef_1074 D y (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) =
      -matrixLinearDef_1074 D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [hadj (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)), matrix_linear_eq_lem_12938, hneg, neg_neg, h1]
  have h3 := matrix_linear_le_lem_2030 D hy (w + ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  rw [matrix_linear_eq_lem_1182, matrix_eq_lem_506, matrix_eq_lem_506, h2,
    matrix_linear_eq_lem_1574 D hy (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) w] at h3
  rw [h1]
  linarith

theorem matrix_linear_le_lem_2130 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (a b : IsPolynomialRingsEqPred490 D.n ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : matrixLinearDef_1074 D y a a * matrixLinearDef_1074 D y b b ≤ s ^ 2) : sumDef_308 D a b ≤ s := by
  have h1 := (matrix_linear_le_lem_256 D hy a b).trans h
  nlinarith

theorem matrix_linear_le_lem_346 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (x w : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrixLinearDef_1074 D x w w ≤ (1 + 4 * √(matrixLinearDef_1074 D y (x - y) (x - y)) + 2 * matrixLinearDef_1074 D y (x - y) (x - y)) * matrixLinearDef_1074 D y w w := by
  set d := matrixLinearDef_1074 D y (x - y) (x - y)
  set s := matrixLinearDef_1074 D y w w
  have hd : 0 ≤ d := matrix_linear_le_lem_2030 D hy _
  have hs : 0 ≤ s := matrix_linear_le_lem_2030 D hy _
  have hx : ad D.L ℝ x = ad D.L ℝ y + ad D.L ℝ (x - y) := by rw [← matrix_linear_eq_lem_7286]; congr 1; abel
  set a := ad D.L ℝ y *ᵥ w
  set b := ad D.L ℝ (x - y) *ᵥ w
  have hxw : ad D.L ℝ x *ᵥ w = a + b := by rw [hx, Matrix.add_mulVec]
  have ha : matrixLinearDef_1074 D y a a ≤ s := matrix_linear_le_lem_2284 D hy w
  have hb : matrixLinearDef_1074 D y b b ≤ d * s := matrix_linear_le_lem_624 D hy (x - y) w
  have ha0 : 0 ≤ matrixLinearDef_1074 D y a a := matrix_linear_le_lem_2030 D hy _
  have polynomial_rings_eq_lem_496 : 0 ≤ matrixLinearDef_1074 D y b b := matrix_linear_le_lem_2030 D hy _
  have artin_galois_eq_lem_3870 : 0 ≤ √d := Real.sqrt_nonneg d
  have hsq : √d ^ 2 = d := Real.sq_sqrt hd
  have hab : sumDef_308 D a b ≤ s * √d := by
    apply matrix_linear_le_lem_2130 D hy a b (by positivity)
    calc matrixLinearDef_1074 D y a a * matrixLinearDef_1074 D y b b ≤ s * (d * s) := mul_le_mul ha hb polynomial_rings_eq_lem_496 hs
      _ = (s * √d) ^ 2 := by rw [mul_pow, hsq]; ring
  have h_ne_zero_hyp_1932 : sumDef_308 D b b ≤ d * s := by
    apply matrix_linear_le_lem_2130 D hy b b (by positivity)
    calc matrixLinearDef_1074 D y b b * matrixLinearDef_1074 D y b b ≤ (d * s) * (d * s) := mul_le_mul hb hb polynomial_rings_eq_lem_496 (by positivity)
      _ = (d * s) ^ 2 := by ring
  have hy' := matrix_linear_eq_lem_5182 D y w
  have hx' := matrix_linear_eq_lem_5182 D x w
  rw [hxw, matrix_linear_eq_lem_13360, matrix_eq_lem_600, matrix_eq_lem_600, matrix_eq_lem_2932 D b a] at hx'
  have : matrixLinearDef_1074 D x w w = s + 2 * (2 * sumDef_308 D a b + sumDef_308 D b b) := by
    rw [hx']
    have : s = -sumDef_308 D w w + 2 * sumDef_308 D a a := hy'
    rw [this]
    ring
  rw [this]
  nlinarith

theorem matrix_eq_lem_2768 (D : PolynomialRingsNs280) (v : IsPolynomialRingsEqPred490 D.n ℤ) : ad D.L ℝ (matrixLinearDef_646 v) = matrixLinearDef_784 (ad D.L ℤ v) := by
  ext p q
  simp only [ad, matrixLinearDef_646, matrixLinearDef_784, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

theorem matrix_eq_lem_504 {m : ℕ} (A B : CoreArithmeticNs1920 m ℤ) : matrixLinearDef_784 (A * B) = matrixLinearDef_784 A * matrixLinearDef_784 B := by
  ext i j
  simp only [matrixLinearDef_784, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

theorem matrix_linear_eq_lem_312 (D : PolynomialRingsNs280) (g : CoreArithmeticNs1920 D.n ℝ) (h : ∀ i, g * matrixLinearDef_272 D i = ad D.L ℝ (g *ᵥ Pi.single i 1) * g)
    (x : IsPolynomialRingsEqPred490 D.n ℝ) : g * ad D.L ℝ x = ad D.L ℝ (g *ᵥ x) * g := by
  have hx : g *ᵥ x = ∑ i, x i • (g *ᵥ Pi.single i 1) := by
    ext k
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]
  have hsum : ∀ (f : Fin D.n → IsPolynomialRingsEqPred490 D.n ℝ), ad D.L ℝ (∑ i, f i) = ∑ i, ad D.L ℝ (f i) := by
    intro f
    simp only [sum_eq_lem_2126, Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [hx, hsum, sum_eq_lem_2126 D x, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, h i, matrix_linear_eq_zero_lem_918, smul_mul_assoc]

theorem matrix_linear_eq_lem_2982 (D : PolynomialRingsNs280) (γ : matrixLinearDef_768 D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (x : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrixLinearDef_784 γ.1 * ad D.L ℝ x = ad D.L ℝ (matrixLinearDef_784 γ.1 *ᵥ x) * matrixLinearDef_784 γ.1 := by
  apply matrix_linear_eq_lem_312
  intro i
  have hi := congrArg matrixLinearDef_784 (h (Pi.single i 1))
  have e1 : matrixLinearDef_272 D i = ad D.L ℝ (matrixLinearDef_646 (Pi.single i 1)) := by
    rw [matrix_eq_lem_2768]
    ext p q
    simp [matrixLinearDef_272, matrixLinearDef_784, ad, Pi.single_apply, Matrix.sum_apply]
  have e2 : matrixLinearDef_784 γ.1 *ᵥ Pi.single i 1 = matrixLinearDef_646 (γ.1 *ᵥ Pi.single i 1) := by
    rw [matrix_linear_eq_lem_3942]
    congr 1
    ext k
    simp [matrixLinearDef_646, Pi.single_apply]
  rw [e1, e2, matrix_eq_lem_2768, matrix_eq_lem_2768]
  rw [← matrix_eq_lem_504, ← matrix_eq_lem_504, hi]

theorem matrix_linear_eq_lem_4054 {m : ℕ} (γ : matrixLinearDef_768 m) : matrixLinearDef_784 γ.1 * matrixLinearDef_784 (γ⁻¹).1 = 1 ∧ matrixLinearDef_784 (γ⁻¹).1 * matrixLinearDef_784 γ.1 = 1 := by
  constructor
  · rw [← matrix_eq_lem_504, ← Units.val_mul, mul_inv_cancel, Units.val_one]; simp [matrixLinearDef_784]
  · rw [← matrix_eq_lem_504, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp [matrixLinearDef_784]

theorem matrix_linear_eq_lem_2632 (D : PolynomialRingsNs280) (γ : matrixLinearDef_768 D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (a b : IsPolynomialRingsEqPred490 D.n ℝ) :
    sumDef_308 D (matrixLinearDef_784 γ.1 *ᵥ a) (matrixLinearDef_784 γ.1 *ᵥ b) = sumDef_308 D a b := by
  obtain ⟨h1, h2⟩ := matrix_linear_eq_lem_4054 γ
  set g := matrixLinearDef_784 γ.1
  set g' := matrixLinearDef_784 (γ⁻¹).1
  have hc : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g' := by
    intro x
    rw [matrix_linear_eq_lem_2982 D γ h x, mul_assoc, h1, mul_one]
  rw [matrix_eq_lem_2740, matrix_eq_lem_2740, hc, hc]
  have e : g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by
    calc g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * ad D.L ℝ a * (g' * g) * ad D.L ℝ b * g' := by
          simp only [mul_assoc]
      _ = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by rw [h2, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, h2, one_mul]

theorem matrix_linear_eq_lem_10474 (D : PolynomialRingsNs280) (γ : matrixLinearDef_768 D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (y v : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrixLinearDef_1074 D (matrixLinearDef_784 γ.1 *ᵥ y) (matrixLinearDef_784 γ.1 *ᵥ v) (matrixLinearDef_784 γ.1 *ᵥ v) = matrixLinearDef_1074 D y v v := by
  rw [matrix_linear_eq_lem_5182, matrix_linear_eq_lem_5182]
  have e : ad D.L ℝ (matrixLinearDef_784 γ.1 *ᵥ y) *ᵥ (matrixLinearDef_784 γ.1 *ᵥ v) = matrixLinearDef_784 γ.1 *ᵥ (ad D.L ℝ y *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, matrix_linear_eq_lem_2982 D γ h y]
  rw [e, matrix_linear_eq_lem_2632 D γ h, matrix_linear_eq_lem_2632 D γ h]

theorem matrix_linear_le_lem_1334 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (γ : matrixLinearDef_768 D.n)
    (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (v : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrixLinearDef_1074 D y v v ≤ (1 + 4 * √(matrixLinearDef_1074 D y (matrixLinearDef_784 γ.1 *ᵥ y - y) (matrixLinearDef_784 γ.1 *ᵥ y - y)) +
      2 * matrixLinearDef_1074 D y (matrixLinearDef_784 γ.1 *ᵥ y - y) (matrixLinearDef_784 γ.1 *ᵥ y - y)) * matrixLinearDef_1074 D y (matrixLinearDef_784 γ.1 *ᵥ v) (matrixLinearDef_784 γ.1 *ᵥ v) := by
  have := matrix_linear_le_lem_346 D hy (matrixLinearDef_784 γ.1 *ᵥ y) (matrixLinearDef_784 γ.1 *ᵥ v)
  rwa [matrix_linear_eq_lem_10474 D γ h] at this

theorem matrix_linear_eq_lem_9712 (D : PolynomialRingsNs280) {M : ℕ} {γ : matrixLinearDef_768 D.n} (hγ : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ MatrixLinearNs774 M γ.1 1 := by
  induction hγ using Subgroup.closure_induction with
  | mem g hg => exact ⟨hg.1.1, hg.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul g k _ _ hg hk =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · rw [Units.val_mul, mul_assoc, hk.1 x, ← mul_assoc, hg.1, mul_assoc, Matrix.mulVec_mulVec]
    · have e : (g * k).1 - 1 = g.1 * (k.1 - 1) + (g.1 - 1) := by rw [Units.val_mul]; noncomm_ring
      rw [e, Matrix.add_apply, Matrix.mul_apply]
      exact dvd_add (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hk.2 l j) _) (hg.2 i j)
  | inv g _ hg =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · have h1 : g.1 * (g⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hx := hg.1 ((g⁻¹).1 *ᵥ x)
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at hx
      calc (g⁻¹).1 * ad D.L ℤ x = (g⁻¹).1 * (ad D.L ℤ x * g.1) * (g⁻¹).1 := by
            rw [mul_assoc, mul_assoc, h1, mul_one]
        _ = (g⁻¹).1 * (g.1 * ad D.L ℤ ((g⁻¹).1 *ᵥ x)) * (g⁻¹).1 := by rw [hx]
        _ = ad D.L ℤ ((g⁻¹).1 *ᵥ x) * (g⁻¹).1 := by simp only [← mul_assoc]; rw [h2, one_mul]
    · have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have e : (g⁻¹).1 - 1 = -((g⁻¹).1 * (g.1 - 1)) := by rw [mul_sub, h2, mul_one]; abel
      rw [e, Matrix.neg_apply, Matrix.mul_apply, dvd_neg]
      exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hg.2 l j) _

theorem matrix_eq_lem_2180 (D : PolynomialRingsNs280) (y v : IsPolynomialRingsEqPred490 D.n ℝ) (t : ℝ) : matrixLinearDef_1074 D y (t • v) (t • v) = t ^ 2 * matrixLinearDef_1074 D y v v := by
  simp [matrixLinearDef_1074, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

theorem matrix_le_lem_162 (D : PolynomialRingsNs280) (y v : IsPolynomialRingsEqPred490 D.n ℝ) : matrixLinearDef_1074 D y (-v) (-v) = matrixLinearDef_1074 D y v v := by
  simp [matrixLinearDef_1074, Matrix.mulVec_neg]

theorem matrix_linear_le_lem_646 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (a b : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrixLinearDef_1074 D y (a - b) (a - b) ≤ 2 * matrixLinearDef_1074 D y a a + 2 * matrixLinearDef_1074 D y b b := by
  have h := matrix_linear_le_lem_2030 D hy (a + b)
  have e1 : matrixLinearDef_1074 D y (a + b) (a + b) = matrixLinearDef_1074 D y a a + 2 * matrixLinearDef_1074 D y a b + matrixLinearDef_1074 D y b b := by
    rw [matrix_linear_eq_lem_1182, matrix_eq_lem_506, matrix_eq_lem_506, matrix_linear_eq_lem_1574 D hy b a]; ring
  have e2 : matrixLinearDef_1074 D y (a - b) (a - b) = matrixLinearDef_1074 D y a a - 2 * matrixLinearDef_1074 D y a b + matrixLinearDef_1074 D y b b := by
    rw [matrix_linear_eq_lem_7464, matrix_le_lem_32, matrix_le_lem_32, matrix_linear_eq_lem_1574 D hy b a]; ring
  rw [e2]
  rw [e1] at h
  have := matrix_linear_le_lem_2030 D hy a
  have := matrix_linear_le_lem_2030 D hy b
  linarith

theorem matrix_linear_le_lem_2326 (d : ℝ) (hd : 0 ≤ d) : 1 + 4 * √d + 2 * d ≤ 3 + 4 * d := by
  have h := Real.sq_sqrt hd
  have h0 := Real.sqrt_nonneg d
  nlinarith [sq_nonneg (√d - 1)]

theorem matrix_linear_le_lem_2278 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : matrixLinearDef_768 D.n} (hγ : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M)
    (u : IsPolynomialRingsEqPred490 D.n ℝ) : matrixLinearDef_1074 D y (matrixLinearDef_784 γ.1 *ᵥ u) (matrixLinearDef_784 γ.1 *ᵥ u) ≤
      16 * (1 + matrixLinearDef_1074 D y (matrixLinearDef_784 γ.1 *ᵥ y - y) (matrixLinearDef_784 γ.1 *ᵥ y - y)) ^ 2 * matrixLinearDef_1074 D y u u := by
  set d := matrixLinearDef_1074 D y (matrixLinearDef_784 γ.1 *ᵥ y - y) (matrixLinearDef_784 γ.1 *ᵥ y - y)
  have hd : 0 ≤ d := matrix_linear_le_lem_2030 D hy _
  have hA := (matrix_linear_eq_lem_9712 D hγ).1
  have hA' := (matrix_linear_eq_lem_9712 D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := matrix_linear_eq_lem_4054 γ
  set d' := matrixLinearDef_1074 D y (matrixLinearDef_784 (γ⁻¹).1 *ᵥ y - y) (matrixLinearDef_784 (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := matrix_linear_le_lem_2030 D hy _
  have hinv := matrix_linear_le_lem_1334 D hy γ hA (matrixLinearDef_784 (γ⁻¹).1 *ᵥ y - y)
  have e : matrixLinearDef_784 γ.1 *ᵥ (matrixLinearDef_784 (γ⁻¹).1 *ᵥ y - y) = -(matrixLinearDef_784 γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, matrix_le_lem_162] at hinv
  have hF := matrix_linear_le_lem_2326 d hd
  have h_le_hyp_2808 : d' ≤ (3 + 4 * d) * d := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have h_le_hyp_9106 := matrix_linear_le_lem_1334 D hy γ⁻¹ hA' (matrixLinearDef_784 γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at h_le_hyp_9106
  have hF' := matrix_linear_le_lem_2326 d' hd'
  have hu := matrix_linear_le_lem_2030 D hy u
  have core_arithmetic_exists_lem_630 : matrixLinearDef_1074 D y (matrixLinearDef_784 γ.1 *ᵥ u) (matrixLinearDef_784 γ.1 *ᵥ u) ≤ (3 + 4 * d') * matrixLinearDef_1074 D y u u :=
    h_le_hyp_9106.trans (mul_le_mul_of_nonneg_right hF' hu)
  have : 3 + 4 * d' ≤ 16 * (1 + d) ^ 2 := by nlinarith
  exact core_arithmetic_exists_lem_630.trans (mul_le_mul_of_nonneg_right this hu)

theorem matrix_det_abs_ne_lem_2 {m : ℕ} (A : CoreArithmeticNs1920 m ℤ) : matrixLinearDef_784 (A - 1) = matrixLinearDef_784 A - 1 := by
  ext i j
  simp [matrixLinearDef_784, Matrix.one_apply]

theorem matrix_linear_le_of_det_abs_lem_4 (N : ℕ) (D : PolynomialRingsNs280) (X : ℕ) (hn : D.n ≤ N) (hS : IsPolynomialRingsNeZeroPred D) (hX : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (hT : MatrixLinearReductionNs D Z y) (γ : matrixLinearDef_768 D.n) (hγ : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (coeff_ne_zero_of_val_lem : γ ≠ 1) :
    (M : ℝ) ≤ (X + Z + 2) ^ (N * N + N + 8) * (1 + derivDef_10 D y (arithmeticAction γ y)) ^ (N * N + N + 8) := by
  obtain ⟨P, hP⟩ := matrix_linear_le_of_det_abs_lem_6 N D X hn hS hX Z y hT
  have hy := hT.1
  have h_step_hyp_16906 : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * matrixLinearDef_1074 D y (matrixLinearDef_646 a) (matrixLinearDef_646 a) := by
    intro a ha
    have := hT.2 a ha
    rw [det_abs_exists_lem] at this
    exact this
  set b : ℝ := X + Z + 2
  set d := derivDef_10 D y (arithmeticAction γ y)
  have h_diff_on_diff_hyp_6 : d = matrixLinearDef_1074 D y (matrixLinearDef_784 γ.1 *ᵥ y - y) (matrixLinearDef_784 γ.1 *ᵥ y - y) := rfl
  have hd : 0 ≤ d := matrix_linear_le_lem_2030 D hy _
  have h_step_hyp_61424 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_diff_hyp : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  have h_le_hyp_776 : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  rcases Nat.eq_zero_or_pos M with prop_fld_1538 | h_lt_hyp_2154
  · rw [prop_fld_1538, Nat.cast_zero]; positivity
  have h_mem_hyp_1704 := (matrix_linear_eq_lem_9712 D hγ).2
  set G : CoreArithmeticNs1920 D.n ℤ := γ.1 - 1
  obtain ⟨i, hi⟩ : ∃ i, G *ᵥ matrixLinearDef_1070 P.1 i ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push_neg at core_arithmetic_eq_lem_7230
    apply coeff_ne_zero_of_val_lem
    have h_eq_hyp_2758 : G * P.1 = 0 := by
      ext k i
      have := congrFun (core_arithmetic_eq_lem_7230 i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, matrixLinearDef_1070] using this
    have hG : G = 0 := by
      have : G = G * P.1 * (P⁻¹).1 := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [this, h_eq_hyp_2758, zero_mul]
    apply Units.ext
    rw [Units.val_one]
    exact sub_eq_zero.mp hG
  set v := matrixLinearDef_1070 P.1 i
  set w := G *ᵥ v
  have log_height_le_lem_26 : ∀ k, (M : ℤ) ∣ w k := by
    intro k
    simp only [w, Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (h_mem_hyp_1704 k j) _
  set a : Fin D.n → ℤ := fun k => w k / M
  have hwa : matrixLinearDef_646 w = (M : ℝ) • matrixLinearDef_646 a := by
    ext k
    simp only [matrixLinearDef_646, Pi.smul_apply, smul_eq_mul, a]
    rw [← Int.cast_natCast, ← Int.cast_mul, Int.mul_ediv_cancel' (log_height_le_lem_26 k)]
  have ha0 : a ≠ 0 := by
    intro h
    apply hi
    ext k
    have := Int.mul_ediv_cancel' (log_height_le_lem_26 k)
    have hk := congrFun h k
    simp only [a, Pi.zero_apply] at hk
    rw [hk, mul_zero] at this
    simp [w, ← this]
  have hw1 := h_step_hyp_16906 a ha0
  have hwv : matrixLinearDef_646 w = matrixLinearDef_784 γ.1 *ᵥ matrixLinearDef_646 v - matrixLinearDef_646 v := by
    rw [matrix_linear_eq_lem_3942, matrix_det_abs_ne_lem_2, Matrix.sub_mulVec, Matrix.one_mulVec]
  have core_arithmetic_eq_lem_15176 : matrixLinearDef_1074 D y (matrixLinearDef_646 v) (matrixLinearDef_646 v) ≤ b ^ (N * N + N + 1) := by
    have := hP i
    rw [det_abs_exists_lem] at this
    exact this
  have abs_sum_le_lem_246 := matrix_linear_le_lem_2030 D hy (matrixLinearDef_646 v)
  have mvpoly_poly_ideal_exists_lem_42 := matrix_linear_le_lem_2278 D hy hγ (matrixLinearDef_646 v)
  rw [← h_diff_on_diff_hyp_6] at mvpoly_poly_ideal_exists_lem_42
  have coreArithmeticDef_1500 := matrix_linear_le_lem_646 D hy (matrixLinearDef_784 γ.1 *ᵥ matrixLinearDef_646 v) (matrixLinearDef_646 v)
  rw [← hwv, hwa, matrix_eq_lem_2180] at coreArithmeticDef_1500
  set q := matrixLinearDef_1074 D y (matrixLinearDef_646 a) (matrixLinearDef_646 a)
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := matrix_linear_le_lem_2030 D hy _
  have h_le_hyp_750 : (1 : ℝ) ≤ M := by exact_mod_cast h_lt_hyp_2154
  have hbe : (0 : ℝ) ≤ b ^ (N * N + N + 1) := by positivity
  have h_le_hyp_7908 : (1 : ℝ) ≤ (1 + d) ^ 2 := by nlinarith
  have hM2 : (M : ℝ) ^ 2 * q ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) := by
    have h1 : matrixLinearDef_1074 D y (matrixLinearDef_784 γ.1 *ᵥ matrixLinearDef_646 v) (matrixLinearDef_784 γ.1 *ᵥ matrixLinearDef_646 v) ≤ 16 * (1 + d) ^ 2 * b ^ (N * N + N + 1) :=
      mvpoly_poly_ideal_exists_lem_42.trans (mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176 (by positivity))
    nlinarith
  have hM3 : (M : ℝ) ^ 2 ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := by
    have : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (Z * q) := le_mul_of_one_le_right (by positivity) hw1
    nlinarith
  have h_le_hyp_6800 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have complex_analytic_lt_lem_12 : (34 : ℝ) ≤ b ^ 6 := by
    have : (2 : ℝ) ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ (by norm_num) h2b 6
    norm_num at this
    linarith
  have hfin : (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := by
    calc (M : ℝ) ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := h_le_hyp_6800.trans hM3
      _ ≤ b ^ 6 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * b := by gcongr
      _ = b ^ (N * N + N + 8) * (1 + d) ^ 2 := by ring
  calc (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := hfin
    _ ≤ b ^ (N * N + N + 8) * (1 + d) ^ (N * N + N + 8) := by
        gcongr
        · linarith
        · omega

def IsMatrixLinearDvdPred {m : ℕ} (d : ℤ) (A : CoreArithmeticNs1920 m ℤ) : Prop := ∀ i j, d ∣ A i j

theorem matrix_eq_lem_1336 {m : ℕ} {d : ℤ} {A B : CoreArithmeticNs1920 m ℤ} (hA : IsMatrixLinearDvdPred d A) (hB : IsMatrixLinearDvdPred d B) : IsMatrixLinearDvdPred d (A + B) :=
  fun i j => by rw [Matrix.add_apply]; exact dvd_add (hA i j) (hB i j)
theorem matrix_eq_lem_1730 {m : ℕ} {d : ℤ} {A : CoreArithmeticNs1920 m ℤ} (hA : IsMatrixLinearDvdPred d A) : IsMatrixLinearDvdPred d (-A) :=
  fun i j => by rw [Matrix.neg_apply]; exact (hA i j).neg_right
theorem matrix_dvd_lem_14 {m : ℕ} {d e : ℤ} {A B : CoreArithmeticNs1920 m ℤ} (hA : IsMatrixLinearDvdPred d A) (hB : IsMatrixLinearDvdPred e B) : IsMatrixLinearDvdPred (d * e) (A * B) :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => mul_dvd_mul (hA i k) (hB k j)
theorem matrix_linear_eq_lem_2724 {m : ℕ} {d e : ℤ} {A : CoreArithmeticNs1920 m ℤ} (h : d ∣ e) (hA : IsMatrixLinearDvdPred e A) : IsMatrixLinearDvdPred d A :=
  fun i j => h.trans (hA i j)
theorem matrix_eq_lem_2680 {m : ℕ} {d : ℤ} {A : CoreArithmeticNs1920 m ℤ} (c : ℤ) (hA : IsMatrixLinearDvdPred d A) : IsMatrixLinearDvdPred d (c • A) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (hA i j) c

theorem matrix_linear_prop_lem_76 {m : ℕ} {d : ℤ} {X : CoreArithmeticNs1920 m ℤ} (hX : IsMatrixLinearDvdPred d X) (q : ℕ) :
    IsMatrixLinearDvdPred (d ^ 2) ((1 + X) ^ q - 1 - (q : ℤ) • X) := by
  induction q with
  | zero => intro i j; simp
  | succ q ih =>
    have e : (1 + X) ^ (q + 1) - 1 - ((q + 1 : ℕ) : ℤ) • X =
        (1 + X) * ((1 + X) ^ q - 1 - (q : ℤ) • X) + (q : ℤ) • (X * X) := by
      rw [pow_succ']
      push_cast
      simp only [add_smul, one_smul, mul_sub, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        smul_add]
      abel
    rw [e]
    refine matrix_eq_lem_1336 ?_ (matrix_eq_lem_2680 _ (by rw [sq]; exact matrix_dvd_lem_14 hX hX))
    have h1 : IsMatrixLinearDvdPred (1 : ℤ) (1 + X) := fun i j => one_dvd _
    simpa using matrix_dvd_lem_14 h1 ih

theorem matrix_linear_eq_zero_lem_778 {m : ℕ} {X : CoreArithmeticNs1920 m ℤ} (h : ∀ t : ℕ, IsMatrixLinearDvdPred (3 ^ t) X) : X = 0 := by
  ext i j
  have hd := h (X i j).natAbs i j
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_pow]
  exact Nat.lt_pow_self (by norm_num)

theorem matrix_linear_prop_of_coprime_lem {m : ℕ} {X : CoreArithmeticNs1920 m ℤ} {t : ℕ} (ht : 1 ≤ t) (hX : IsMatrixLinearDvdPred (3 ^ t) X) (q : ℕ)
    (hq : (1 + X) ^ q = 1) (hq3 : q.Coprime 3 ∨ q = 3) : IsMatrixLinearDvdPred (3 ^ (t + 1)) X := by
  intro i j
  obtain ⟨h, hh⟩ := hX i j
  have h_step_hyp_30752 : (3 : ℤ) ∣ 3 ^ t := dvd_pow_self 3 (by omega)
  have h_eq_hyp_6138 : (3 : ℤ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  suffices (3 : ℤ) ∣ h by
    obtain ⟨k, hk⟩ := this
    rw [hh, hk, pow_succ]
    exact ⟨k, by ring⟩
  rcases hq3 with matrix_linear_eq_lem_10524 | rfl
  · have hR := matrix_linear_prop_lem_76 hX q i j
    rw [hq] at hR
    have e : ((1 : CoreArithmeticNs1920 m ℤ) - 1 - (q : ℤ) • X) i j = -(q * X i j) := by
      rw [sub_self, zero_sub, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    rw [e, dvd_neg, hh, ← pow_mul, show t * 2 = t + t by ring, pow_add,
      show (q : ℤ) * (3 ^ t * h) = 3 ^ t * (q * h) by ring] at hR
    have h2 := (mul_dvd_mul_iff_left h_eq_hyp_6138).mp hR
    have h3 : (3 : ℤ) ∣ q * h := h_step_hyp_30752.trans h2
    rcases Int.prime_three.dvd_or_dvd h3 with h4 | h4
    · exfalso
      have h5 : (3 : ℕ) ∣ q := by exact_mod_cast h4
      have core_arithmetic_eq_lem_23628 := Nat.Coprime.coprime_dvd_left h5 matrix_linear_eq_lem_10524
      norm_num at core_arithmetic_eq_lem_23628
    · exact h4
  · have matrix_linear_eq_lem_9940 : (1 + X) ^ 3 = 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X := by
      simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_one]
      module
    rw [matrix_linear_eq_lem_9940] at hq
    have hq' : (3 : ℤ) • X = -((3 : ℤ) • (X * X) + X * X * X) := by
      rw [← sub_eq_zero]
      have : 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X - 1 = 0 := by rw [hq, sub_self]
      rw [← this]
      abel
    have h_step_hyp_30444 : IsMatrixLinearDvdPred (3 ^ (t + t)) (X * X) := by rw [pow_add]; exact matrix_dvd_lem_14 hX hX
    have core_arithmetic_eq_lem_3242 : IsMatrixLinearDvdPred (3 ^ (t + 2)) ((3 : ℤ) • (X * X)) := by
      intro a b
      rw [Matrix.smul_apply, smul_eq_mul]
      have : (3 : ℤ) ^ (t + 2) ∣ 3 * 3 ^ (t + t) := by
        rw [← pow_succ']
        exact pow_dvd_pow 3 (by omega)
      exact this.trans (mul_dvd_mul_left 3 (h_step_hyp_30444 a b))
    have has_deriv_eq_lem_62 : IsMatrixLinearDvdPred (3 ^ (t + 2)) (X * X * X) := by
      have := matrix_dvd_lem_14 h_step_hyp_30444 hX
      refine matrix_linear_eq_lem_2724 ?_ this
      rw [← pow_add]
      exact pow_dvd_pow 3 (by omega)
    have hsum := (matrix_eq_lem_1730 (matrix_eq_lem_1336 core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62)) i j
    rw [← hq', Matrix.smul_apply, smul_eq_mul, hh, pow_succ, pow_succ,
      show (3 : ℤ) * (3 ^ t * h) = (3 ^ t * 3) * h by ring] at hsum
    exact (mul_dvd_mul_iff_left (mul_ne_zero h_eq_hyp_6138 (by norm_num))).mp hsum

theorem matrix_linear_eq_zero_of_coprime_lem {m : ℕ} {X : CoreArithmeticNs1920 m ℤ} (hX : IsMatrixLinearDvdPred 3 X) (q : ℕ) (hq : (1 + X) ^ q = 1)
    (hq3 : q.Coprime 3 ∨ q = 3) : X = 0 := by
  apply matrix_linear_eq_zero_lem_778
  intro t
  induction t with
  | zero => intro i j; simp
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simpa using hX
    · exact matrix_linear_prop_of_coprime_lem h ih q hq hq3

theorem matrix_linear_eq_lem_4760 {m : ℕ} {X : CoreArithmeticNs1920 m ℤ} (hX : IsMatrixLinearDvdPred 3 X) (k : ℕ) : IsMatrixLinearDvdPred 3 ((1 + X) ^ k - 1) := by
  have h := matrix_linear_prop_lem_76 hX k
  have : (1 + X) ^ k - 1 = ((1 + X) ^ k - 1 - (k : ℤ) • X) + (k : ℤ) • X := by abel
  rw [this]
  exact matrix_eq_lem_1336 (matrix_linear_eq_lem_2724 (dvd_pow_self 3 (by norm_num)) h) (matrix_eq_lem_2680 _ hX)

theorem matrix_linear_eq_lem_5602 {m : ℕ} (g : CoreArithmeticNs1920 m ℤ) (hg : IsMatrixLinearDvdPred 3 (g - 1)) (k : ℕ) (hk : 0 < k) (hgk : g ^ k = 1) : g = 1 := by
  have hX : ∀ j, IsMatrixLinearDvdPred 3 ((1 + (g ^ j - 1)) - 1) := by
    intro j
    have e : g ^ j = (1 + (g - 1)) ^ j := by abel_nf
    rw [add_sub_cancel, e]
    exact matrix_linear_eq_lem_4760 hg j
  have hX' : ∀ j, IsMatrixLinearDvdPred 3 (g ^ j - 1) := fun j => by simpa using hX j
  obtain ⟨s, r, hr, h_le_hyp_5810⟩ : ∃ s r, r.Coprime 3 ∧ k = 3 ^ s * r :=
    ⟨k.factorization 3, k / 3 ^ k.factorization 3,
      Nat.coprime_ordCompl Nat.prime_three hk.ne' |>.symm, (Nat.ordProj_mul_ordCompl_eq_self k 3).symm⟩
  subst h_le_hyp_5810
  have h1 : g ^ (3 ^ s) = 1 := by
    have hm := matrix_linear_eq_zero_of_coprime_lem (hX' (3 ^ s)) r (by rw [add_sub_cancel, ← pow_mul, hgk]) (Or.inl hr)
    exact sub_eq_zero.mp hm
  clear hgk hk
  induction s with
  | zero => simpa using h1
  | succ s ih =>
    apply ih
    have hm := matrix_linear_eq_zero_of_coprime_lem (hX' (3 ^ s)) 3 (by rw [add_sub_cancel, ← pow_mul, ← pow_succ, h1]) (Or.inr rfl)
    exact sub_eq_zero.mp hm

theorem matrix_det_eq_lem_114 {m : ℕ} (Q : CoreArithmeticNs1920 (m + 1) ℝ) (hQ : Q.PosDef) :
    (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).PosDef ∧
    Q.det = Q 0 0 * (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).det := by
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have h_lt_hyp_742 : ∀ v, v ≠ 0 → 0 < matrixLinearDef_1372 Q v := fun v core_arithmetic_eq_lem_15176 => by
      have := hQ.dotProduct_mulVec_pos core_arithmetic_eq_lem_15176
      simpa [matrixLinearDef_1372] using this
    set l := Q 0 0 with hl
    have h_lt_hyp_852 : 0 < l := hQ.diag_pos
    set Q' : CoreArithmeticNs1920 m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have coreArithmeticDef_2274 : ∀ (t : ℝ) (w : Fin m → ℝ), matrixLinearDef_1372 Q (Fin.cons t w) = l * (t + β w) ^ 2 + matrixLinearDef_1372 Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have core_arithmetic_prop_lem_2620 : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [core_arithmetic_prop_lem_2620, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [matrixLinearDef_1372, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have h_step_hyp_55984 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have h_step_hyp_56960 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos h_step_hyp_55984 fun w hw => ?_
      have coeff_ne_zero_of_val_lem : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := h_lt_hyp_742 _ coeff_ne_zero_of_val_lem
      rw [coreArithmeticDef_2274] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [matrixLinearDef_1372] using h1
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    refine ⟨h_step_hyp_56960, ?_⟩
    have diff_det_eq_of_matrix_lem_6 : Q.det = l * Q'.det := by
        let E : CoreArithmeticNs1920 (m + 1) ℝ := Matrix.of fun i j =>
          if j = 0 then (if i = 0 then 1 else -(Q i 0 / l)) else (if i = j then 1 else 0)
        have hE : E.det = 1 := by
          rw [← Matrix.det_transpose, det_eq_of_matrix_lem_72 _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
          have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
            ext i j
            simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
          rw [hsub]
          simp [E]
        have h_le_hyp_1350 : (E * Q).det = l * Q'.det := by
          rw [det_eq_of_matrix_lem_72]
          · congr 1
            · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
            · congr 1
              ext i j
              simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
              ring
          · intro i
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
            field_simp
            ring
        rw [← h_le_hyp_1350, Matrix.det_mul E Q, hE, one_mul]
    exact diff_det_eq_of_matrix_lem_6

theorem det_abs_prod_le_lem : ∀ m : ℕ, ∀ G : CoreArithmeticNs1920 m ℝ, G.PosDef → G.det ≤ ∏ i, G i i := by
  intro m
  induction m with
  | zero => intro G _; simp
  | succ m ih =>
    intro G hG
    obtain ⟨hpd, diff_det_eq_of_matrix_lem_6⟩ := matrix_det_eq_lem_114 G hG
    have hsym : ∀ i j, G i j = G j i := fun i j => by
      have := hG.isHermitian.apply i j
      simpa using this.symm
    have hl : 0 < G 0 0 := hG.diag_pos
    rw [diff_det_eq_of_matrix_lem_6, Fin.prod_univ_succ]
    apply mul_le_mul_of_nonneg_left _ hl.le
    refine (ih _ hpd).trans (Finset.prod_le_prod₀ (fun i _ => hpd.diag_pos.le) (fun i _ => ?_))
    simp only [Matrix.of_apply]
    rw [hsym i.succ 0]
    have : 0 ≤ G 0 i.succ * G 0 i.succ / G 0 0 := div_nonneg (mul_self_nonneg _) hl.le
    linarith

theorem abs_le_of_det_lem (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (h_step_hyp_29404 : 1 ≤ (D.exp_norm_exists_lem_6 y).det) (P : matrixLinearDef_768 D.n) {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hP : ∀ j, matrixLinearDef_1074 D y (matrixLinearDef_646 (matrixLinearDef_1070 P.1 j)) (matrixLinearDef_646 (matrixLinearDef_1070 P.1 j)) ≤ T)
    (v : Fin D.n → ℤ) (core_arithmetic_eq_lem_15176 : matrixLinearDef_1074 D y (matrixLinearDef_646 v) (matrixLinearDef_646 v) ≤ R) (i : Fin D.n) :
    |((((P⁻¹).1 *ᵥ v) i : ℤ) : ℝ)| ≤ (R + T) ^ D.n := by
  set a := (P⁻¹).1 *ᵥ v with ha
  have hPa : P.1 *ᵥ a = v := by
    rw [ha, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  set U := P.1.updateCol i v with h_step_hyp_7584
  have hU : U.det = P.1.det * a i := by
    rw [h_step_hyp_7584, ← Matrix.cramer_apply, ← hPa, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul]
    have : (P.1.det • (1 : CoreArithmeticNs1920 D.n ℤ)) *ᵥ a = P.1.det • a := by
      ext k
      simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    rw [this, Pi.smul_apply, smul_eq_mul]
  have hdP : P.1.det ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (matrix_det_eq_lem_12 P) with h1 | h1 <;> simp [h1]
  have hai : a i ^ 2 = U.det ^ 2 := by rw [hU, mul_pow, hdP, one_mul]
  have hRT : 0 ≤ R + T := by linarith
  have hbound : ((U.det : ℤ) : ℝ) ^ 2 ≤ (R + T) ^ D.n := by
    by_cases h0 : U.det = 0
    · rw [h0]; simp; positivity
    · set SchemesCurvesNs752 := matrixLinearDef_784 U
      have hdU : SchemesCurvesNs752.det = (U.det : ℝ) := det_eq_lem_48 U
      have hinj : Function.Injective SchemesCurvesNs752.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det SchemesCurvesNs752).mpr (isUnit_iff_ne_zero.mpr (by rw [hdU]; exact_mod_cast h0)))
      have hG := (matrix_linear_mem_lem_412 D hy).conjTranspose_mul_mul_same hinj
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hG
      have hH := det_abs_prod_le_lem D.n _ hG
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdU] at hH
      have hdiag : ∀ j, (SchemesCurvesNs752ᵀ * D.exp_norm_exists_lem_6 y * SchemesCurvesNs752) j j ≤ R + T := by
        intro j
        have e : (SchemesCurvesNs752ᵀ * D.exp_norm_exists_lem_6 y * SchemesCurvesNs752) j j = matrixLinearDef_1074 D y (SchemesCurvesNs752 *ᵥ Pi.single j 1) (SchemesCurvesNs752 *ᵥ Pi.single j 1) := by
          rw [matrixLinearDef_1074, ← matrixLinearDef_1372, ← matrix_linear_eq_lem_12842]
          simp [matrixLinearDef_1372, Matrix.mulVec_single_one]
        have e2 : SchemesCurvesNs752 *ᵥ Pi.single j 1 = if j = i then matrixLinearDef_646 v else matrixLinearDef_646 (matrixLinearDef_1070 P.1 j) := by
          ext k
          simp only [SchemesCurvesNs752, Matrix.mulVec_single_one, Matrix.col_apply, matrixLinearDef_784, Matrix.map_apply, h_step_hyp_7584,
            Matrix.updateCol_apply]
          split_ifs <;> simp [matrixLinearDef_646, matrixLinearDef_1070]
        rw [e, e2]
        split_ifs
        · linarith
        · linarith [hP j]
      have mvpoly_poly_tot_deg_le_lem_206 : ∏ j, (SchemesCurvesNs752ᵀ * D.exp_norm_exists_lem_6 y * SchemesCurvesNs752) j j ≤ (R + T) ^ D.n := by
        calc ∏ j, (SchemesCurvesNs752ᵀ * D.exp_norm_exists_lem_6 y * SchemesCurvesNs752) j j ≤ ∏ _j : Fin D.n, (R + T) :=
              Finset.prod_le_prod₀ (fun j _ => hG.diag_pos.le) (fun j _ => hdiag j)
          _ = (R + T) ^ D.n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsq : (0 : ℝ) ≤ (U.det : ℝ) ^ 2 := sq_nonneg _
      nlinarith
  have habs : |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := by
    have h1 : |a i| ≤ |a i| ^ 2 := Int.le_self_sq _
    rw [sq_abs] at h1
    have h2 : ((|a i| : ℤ) : ℝ) ≤ ((a i ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using h2
  calc |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := habs
    _ = ((U.det : ℤ) : ℝ) ^ 2 := by exact_mod_cast hai
    _ ≤ (R + T) ^ D.n := hbound

theorem matrix_linear_le_lem_1860 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : matrixLinearDef_768 D.n} (hγ : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M)
    {δ : ℝ} (prop_fld_1244 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : matrixLinearDef_1074 D y (matrixLinearDef_784 γ.1 *ᵥ y - y) (matrixLinearDef_784 γ.1 *ᵥ y - y) ≤ δ) (u : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrixLinearDef_1074 D y (matrixLinearDef_784 γ.1 *ᵥ u) (matrixLinearDef_784 γ.1 *ᵥ u) ≤ (1 + 26 * √δ) * matrixLinearDef_1074 D y u u := by
  set d := matrixLinearDef_1074 D y (matrixLinearDef_784 γ.1 *ᵥ y - y) (matrixLinearDef_784 γ.1 *ᵥ y - y)
  have core_arithmetic_exists_lem_828 : 0 ≤ d := matrix_linear_le_lem_2030 D hy _
  have hA := (matrix_linear_eq_lem_9712 D hγ).1
  have hA' := (matrix_linear_eq_lem_9712 D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := matrix_linear_eq_lem_4054 γ
  set d' := matrixLinearDef_1074 D y (matrixLinearDef_784 (γ⁻¹).1 *ᵥ y - y) (matrixLinearDef_784 (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := matrix_linear_le_lem_2030 D hy _
  have hinv := matrix_linear_le_lem_1334 D hy γ hA (matrixLinearDef_784 (γ⁻¹).1 *ᵥ y - y)
  have e : matrixLinearDef_784 γ.1 *ᵥ (matrixLinearDef_784 (γ⁻¹).1 *ᵥ y - y) = -(matrixLinearDef_784 γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, matrix_le_lem_162] at hinv
  have hF := matrix_linear_le_lem_2326 d core_arithmetic_exists_lem_828
  have h_le_hyp_2808 : d' ≤ 7 * δ := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have h_le_hyp_9106 := matrix_linear_le_lem_1334 D hy γ⁻¹ hA' (matrixLinearDef_784 γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at h_le_hyp_9106
  have hu := matrix_linear_le_lem_2030 D hy u
  have hs : √d' ≤ 3 * √δ := by
    rw [show (3 : ℝ) * √δ = √(9 * δ) by rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_mem_hyp_26 : δ ≤ √δ := by
    have h := Real.sq_sqrt prop_fld_1244
    have h0 := Real.sqrt_nonneg δ
    have : √δ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1
    nlinarith
  have hfac : 1 + 4 * √d' + 2 * d' ≤ 1 + 26 * √δ := by nlinarith
  exact h_le_hyp_9106.trans (mul_le_mul_of_nonneg_right hfac hu)

theorem matrix_linear_le_lem_2178 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : matrixLinearDef_768 D.n} (hγ : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M)
    {δ : ℝ} (prop_fld_1244 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : matrixLinearDef_1074 D y (matrixLinearDef_784 γ.1 *ᵥ y - y) (matrixLinearDef_784 γ.1 *ᵥ y - y) ≤ δ) (v : Fin D.n → ℤ) (j : ℕ) :
    matrixLinearDef_1074 D y (matrixLinearDef_646 ((γ ^ j).1 *ᵥ v)) (matrixLinearDef_646 ((γ ^ j).1 *ᵥ v)) ≤
      (1 + 26 * √δ) ^ j * matrixLinearDef_1074 D y (matrixLinearDef_646 v) (matrixLinearDef_646 v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : matrixLinearDef_646 ((γ ^ (j + 1)).1 *ᵥ v) = matrixLinearDef_784 γ.1 *ᵥ matrixLinearDef_646 ((γ ^ j).1 *ᵥ v) := by
      rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, matrix_linear_eq_lem_3942]
    rw [e]
    have h := matrix_linear_le_lem_1860 D hy hγ prop_fld_1244 hδ1 hd (matrixLinearDef_646 ((γ ^ j).1 *ᵥ v))
    have hpos : 0 ≤ 1 + 26 * √δ := by positivity
    calc _ ≤ (1 + 26 * √δ) * matrixLinearDef_1074 D y (matrixLinearDef_646 ((γ ^ j).1 *ᵥ v)) (matrixLinearDef_646 ((γ ^ j).1 *ᵥ v)) := h
      _ ≤ (1 + 26 * √δ) * ((1 + 26 * √δ) ^ j * matrixLinearDef_1074 D y (matrixLinearDef_646 v) (matrixLinearDef_646 v)) :=
          mul_le_mul_of_nonneg_left ih hpos
      _ = (1 + 26 * √δ) ^ (j + 1) * matrixLinearDef_1074 D y (matrixLinearDef_646 v) (matrixLinearDef_646 v) := by ring

theorem exp_le_lem_382 (ε : ℝ) (hε : 0 ≤ ε) (j : ℕ) (hj : ε * j ≤ 1) : (1 + ε) ^ j ≤ 3 := by
  have h1 : (1 + ε) ^ j ≤ Real.exp ε ^ j := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp ε
    linarith
  have h2 : Real.exp ε ^ j = Real.exp (j * ε) := (Real.exp_nat_mul ε j).symm
  have h3 : Real.exp (j * ε) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h4 := Real.exp_one_lt_d9
  linarith

theorem matrix_linear_exists_of_det_lem (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (h_step_hyp_29404 : 1 ≤ (D.exp_norm_exists_lem_6 y).det) (P : matrixLinearDef_768 D.n) {T : ℝ}
    (hT : 0 ≤ T) (hP : ∀ j, matrixLinearDef_1074 D y (matrixLinearDef_646 (matrixLinearDef_1070 P.1 j)) (matrixLinearDef_646 (matrixLinearDef_1070 P.1 j)) ≤ T)
    (γ : matrixLinearDef_768 D.n) (K J : ℕ) (hK : (4 * T) ^ D.n ≤ K) (matrix_eq_zero_lem_168 : J = (2 * K + 1) ^ D.n)
    (h_step_hyp_10712 : ∀ j ≤ J, ∀ i, matrixLinearDef_1074 D y (matrixLinearDef_646 ((γ ^ j).1 *ᵥ matrixLinearDef_1070 P.1 i))
      (matrixLinearDef_646 ((γ ^ j).1 *ᵥ matrixLinearDef_1070 P.1 i)) ≤ 3 * T) (i : Fin D.n) :
    ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ matrixLinearDef_1070 P.1 i = matrixLinearDef_1070 P.1 i := by
  set box : Finset (Fin D.n → ℤ) := Finset.Icc (fun _ => -(K : ℤ)) (fun _ => (K : ℤ))
  have hcard : box.card = (2 * K + 1) ^ D.n := by
    rw [Pi.card_Icc]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  let f : ℕ → Fin D.n → ℤ := fun j => (P⁻¹).1 *ᵥ ((γ ^ j).1 *ᵥ matrixLinearDef_1070 P.1 i)
  have hmaps : ∀ j ∈ Finset.range (J + 1), f j ∈ box := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mem_Icc]
    have hc := abs_le_of_det_lem D hy h_step_hyp_29404 P hT (by linarith) (hP) _ (h_step_hyp_10712 j hj' i)
    have hb : ∀ k, |((f j k : ℤ) : ℝ)| ≤ K := fun k => by
      have := hc k
      have e : (3 * T + T) = 4 * T := by ring
      rw [e] at this
      exact this.trans hK
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := (abs_le.mp (hb k)).1; exact_mod_cast this
    · have := (abs_le.mp (hb k)).2; exact_mod_cast this
  have hlt : box.card < (Finset.range (J + 1)).card := by rw [hcard, Finset.card_range, ← matrix_eq_zero_lem_168]; omega
  obtain ⟨mvpolyPolyDef_950, hj1, core_arithmetic_eq_lem_9840, hj2, coeff_ne_zero_of_val_lem, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have h_inj_hyp_2 : ∀ u w : Fin D.n → ℤ, (P⁻¹).1 *ᵥ u = (P⁻¹).1 *ᵥ w → u = w := by
    intro u w h
    have := congrArg (fun z => P.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
  have hfix : ∀ a b, a < b → (γ ^ a).1 *ᵥ matrixLinearDef_1070 P.1 i = (γ ^ b).1 *ᵥ matrixLinearDef_1070 P.1 i →
      (γ ^ (b - a)).1 *ᵥ matrixLinearDef_1070 P.1 i = matrixLinearDef_1070 P.1 i := by
    intro a b hab h
    have e : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [e, Units.val_mul, ← Matrix.mulVec_mulVec] at h
    have := congrArg (fun z => (γ ^ a)⁻¹.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this.symm
  have hJ1 : mvpolyPolyDef_950 ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
  have hJ2 : core_arithmetic_eq_lem_9840 ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
  have heq' := h_inj_hyp_2 _ _ heq
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
  · exact ⟨core_arithmetic_eq_lem_9840 - mvpolyPolyDef_950, by omega, by omega, hfix mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 h heq'⟩
  · exact ⟨mvpolyPolyDef_950 - core_arithmetic_eq_lem_9840, by omega, by omega, hfix core_arithmetic_eq_lem_9840 mvpolyPolyDef_950 h heq'.symm⟩

theorem matrix_linear_le_of_det_abs_lem (N : ℕ) (D : PolynomialRingsNs280) (X : ℕ) (hn : D.n ≤ N) (hS : IsPolynomialRingsNeZeroPred D) (hX : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (hT : MatrixLinearReductionNs D Z y) (γ : matrixLinearDef_768 D.n) (hγ : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (coeff_ne_zero_of_val_lem : γ ≠ 1) (h3 : 3 ∣ M) :
    1 ≤ (X + Z + 2) ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) * derivDef_10 D y (arithmeticAction γ y) := by
  obtain ⟨P, hP0⟩ := matrix_linear_le_of_det_abs_lem_6 N D X hn hS hX Z y hT
  have hy := hT.1
  set b : ℝ := X + Z + 2 with hb
  set T : ℝ := b ^ (N * N + N + 1) with h_step_hyp_60652
  have hP : ∀ j, matrixLinearDef_1074 D y (matrixLinearDef_646 (matrixLinearDef_1070 P.1 j)) (matrixLinearDef_646 (matrixLinearDef_1070 P.1 j)) ≤ T := by
    intro j
    have := hP0 j
    rw [det_abs_exists_lem] at this
    exact this
  have h_step_hyp_61424 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_diff_hyp : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by rw [hb]; linarith
  have h2b : (2 : ℝ) ≤ b := by rw [hb]; linarith
  have val_fld_2864 : 0 ≤ T := by positivity
  have val_fld_5822 : 1 ≤ T := one_le_pow₀ h1b
  have h_step_hyp_29404 : 1 ≤ (D.exp_norm_exists_lem_6 y).det := by
    rw [det_abs_eq_lem_12 D hy]
    have hpos := (matrix_linear_mem_lem_412 D hy).det_pos
    rw [det_abs_eq_lem_12 D hy] at hpos
    have h_step_hyp_11710 : (matrix_linear_mem_lem_2370 D.L ℤ).det ≠ 0 := by
      intro h0; rw [h0] at hpos; simp at hpos
    have := Int.one_le_abs h_step_hyp_11710
    have h' : ((1 : ℤ) : ℝ) ≤ ((|(matrix_linear_mem_lem_2370 D.L ℤ).det| : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h'
  set A : ℝ := (4 * T) ^ D.n
  have h_ne_zero_hyp_1368 : 0 ≤ A := by positivity
  set K : ℕ := ⌈A⌉₊
  set J : ℕ := (2 * K + 1) ^ D.n
  have hK : A ≤ K := Nat.le_ceil A
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have h_le_hyp_13548 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  set B : ℝ := b ^ ((N * N + N + 1 + 2) * N + 3)
  have h_le_hyp_2200 : 4 * T ≤ b ^ (N * N + N + 1 + 2) := by
    rw [pow_add, h_step_hyp_60652]
    have : (4 : ℝ) ≤ b ^ 2 := by nlinarith
    nlinarith [one_le_pow₀ (n := N * N + N + 1) h1b]
  have hA : A ≤ b ^ ((N * N + N + 1 + 2) * N) := by
    calc A = (4 * T) ^ D.n := rfl
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ D.n := pow_le_pow_left₀ (by positivity) h_le_hyp_2200 _
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ N := pow_le_pow_right₀ (one_le_pow₀ h1b) hn
      _ = b ^ ((N * N + N + 1 + 2) * N) := by rw [← pow_mul]
  have hKr : (K : ℝ) ≤ 2 * b ^ ((N * N + N + 1 + 2) * N) := by
    have := Nat.ceil_lt_add_one h_ne_zero_hyp_1368
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    linarith
  have h2K : ((2 * K + 1 : ℕ) : ℝ) ≤ B := by
    push_cast
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    have h_dvd_hyp_98 : (8 : ℝ) ≤ b ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2b 3
      norm_num at this; linarith
    calc 2 * (K : ℝ) + 1 ≤ 5 * b ^ ((N * N + N + 1 + 2) * N) := by linarith
      _ ≤ b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) := by nlinarith
      _ = B := by
          show b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) = b ^ ((N * N + N + 1 + 2) * N + 3)
          rw [← pow_add, Nat.add_comm 3]
  have hJB : (J : ℝ) ≤ B ^ N := by
    have hB1 : (1 : ℝ) ≤ B := one_le_pow₀ h1b
    calc (J : ℝ) = ((2 * K + 1 : ℕ) : ℝ) ^ D.n := by rw [show J = (2 * K + 1) ^ D.n from rfl]; push_cast; ring
      _ ≤ B ^ D.n := pow_le_pow_left₀ (by positivity) h2K _
      _ ≤ B ^ N := pow_le_pow_right₀ hB1 hn
  have hc : (26 * (J : ℝ)) ^ 2 ≤ b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
    have h_step_hyp_48100 : (676 : ℝ) ≤ b ^ 10 := by
      have : (2 : ℝ) ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ (by norm_num) h2b 10
      norm_num at this; linarith
    calc (26 * (J : ℝ)) ^ 2 = 676 * (J : ℝ) ^ 2 := by ring
      _ ≤ b ^ 10 * (B ^ N) ^ 2 := by gcongr
      _ = b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  by_contra hlt
  push_neg at hlt
  set d := derivDef_10 D y (arithmeticAction γ y)
  have core_arithmetic_exists_lem_828 : 0 ≤ d := matrix_linear_le_lem_2030 D hy _
  set δ : ℝ := (1 / (26 * (J : ℝ))) ^ 2
  have prop_fld_1244 : 0 ≤ δ := by positivity
  have h_lt_hyp_600 : (0 : ℝ) < 26 * J := by positivity
  have hδ1 : δ ≤ 1 := by
    have : 1 / (26 * (J : ℝ)) ≤ 1 := by rw [div_le_one h_lt_hyp_600]; linarith
    have h0 : 0 ≤ 1 / (26 * (J : ℝ)) := by positivity
    nlinarith
  have h_nat_deg_le_hyp_34 : d ≤ δ := by
    have hbc : 0 < b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by positivity
    have h1 : d * (26 * (J : ℝ)) ^ 2 ≤ 1 := by
      calc d * (26 * (J : ℝ)) ^ 2 ≤ d * b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) :=
            mul_le_mul_of_nonneg_left hc core_arithmetic_exists_lem_828
        _ ≤ 1 := by linarith
    rw [show δ = 1 / (26 * (J : ℝ)) ^ 2 by show (1 / (26 * (J : ℝ))) ^ 2 = 1 / (26 * (J : ℝ)) ^ 2; rw [div_pow, one_pow]]
    rw [le_div_iff₀ (by positivity)]
    exact h1
  have hsq : √δ = 1 / (26 * (J : ℝ)) := Real.sqrt_sq (by positivity)
  have h_step_hyp_10712 : ∀ j ≤ J, ∀ i, matrixLinearDef_1074 D y (matrixLinearDef_646 ((γ ^ j).1 *ᵥ matrixLinearDef_1070 P.1 i))
      (matrixLinearDef_646 ((γ ^ j).1 *ᵥ matrixLinearDef_1070 P.1 i)) ≤ 3 * T := by
    intro j hj i
    have h := matrix_linear_le_lem_2178 D hy hγ prop_fld_1244 hδ1 h_nat_deg_le_hyp_34 (matrixLinearDef_1070 P.1 i) j
    have hε : 26 * √δ * j ≤ 1 := by
      rw [hsq]
      have : (j : ℝ) ≤ J := by exact_mod_cast hj
      rw [show 26 * (1 / (26 * (J : ℝ))) * j = j / J by field_simp]
      rw [div_le_one (by linarith)]
      exact this
    have h_eq_hyp_9622 := exp_le_lem_382 (26 * √δ) (by positivity) j hε
    have matrix_linear_eq_zero_lem_1390 := matrix_linear_le_lem_2030 D hy (matrixLinearDef_646 (matrixLinearDef_1070 P.1 i))
    calc _ ≤ (1 + 26 * √δ) ^ j * matrixLinearDef_1074 D y (matrixLinearDef_646 (matrixLinearDef_1070 P.1 i)) (matrixLinearDef_646 (matrixLinearDef_1070 P.1 i)) := h
      _ ≤ 3 * T := mul_le_mul h_eq_hyp_9622 (hP i) matrix_linear_eq_zero_lem_1390 (by norm_num)
  have hfix : ∀ i, ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ matrixLinearDef_1070 P.1 i = matrixLinearDef_1070 P.1 i :=
    fun i => matrix_linear_exists_of_det_lem D hy h_step_hyp_29404 P val_fld_2864 hP γ K J hK rfl h_step_hyp_10712 i
  have h_step_hyp_23144 : ∀ i, (γ ^ J.factorial).1 *ᵥ matrixLinearDef_1070 P.1 i = matrixLinearDef_1070 P.1 i := by
    intro i
    obtain ⟨k, schemes_curves_mem_lem_272, h_le_hyp_7752, hk⟩ := hfix i
    obtain ⟨m, hm⟩ := Nat.dvd_factorial schemes_curves_mem_lem_272 h_le_hyp_7752
    rw [hm, pow_mul]
    clear hm
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Units.val_mul, ← Matrix.mulVec_mulVec, hk, ih]
  have hL : (γ ^ J.factorial).1 = 1 := by
    have h1 : (γ ^ J.factorial).1 * P.1 = P.1 := by
      ext k i
      have := congrFun (h_step_hyp_23144 i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, matrixLinearDef_1070] using this
    calc (γ ^ J.factorial).1 = (γ ^ J.factorial).1 * P.1 * (P⁻¹).1 := by
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = 1 := by rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h_mem_hyp_1704 := (matrix_linear_eq_lem_9712 D hγ).2
  have h_step_hyp_42908 : IsMatrixLinearDvdPred 3 (γ.1 - 1) := by
    intro i j
    have := h_mem_hyp_1704 i j
    exact (Int.natCast_dvd_natCast.mpr h3).trans this
  have hg := matrix_linear_eq_lem_5602 γ.1 h_step_hyp_42908 J.factorial (Nat.factorial_pos J) (by rw [← Units.val_pow_eq_pow_val, hL])
  exact coeff_ne_zero_of_val_lem (Units.ext (by rw [hg, Units.val_one]))

theorem matrix_linear_le_lem_478 : IsConvexMeasureExistsPred44 := by
  unfold IsConvexMeasureExistsPred44 ComplexAnalyticNs36
  intro N
  refine ⟨(N * N + N + 1) + (N * N + N + 8) + (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)), ?_⟩
  intro D X hn hS hX M Z y hT
  have h_step_hyp_61424 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_diff_hyp : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ X + Z + 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := matrix_linear_le_of_det_abs_lem_6 N D X hn hS hX Z y hT
    exact ⟨P, fun i => (hP i).trans (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · intro γ hγ coeff_ne_zero_of_val_lem h3
    have core_arithmetic_exists_lem_828 : 0 ≤ derivDef_10 D y (arithmeticAction γ y) := matrix_linear_le_lem_2030 D hT.1 _
    constructor
    · have h := matrix_linear_le_of_det_abs_lem N D X hn hS hX M Z y hT γ hγ coeff_ne_zero_of_val_lem h3
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1b (Nat.le_add_left _ _)) core_arithmetic_exists_lem_828)
    · have h := matrix_linear_le_of_det_abs_lem_4 N D X hn hS hX M Z y hT γ hγ coeff_ne_zero_of_val_lem
      refine h.trans ?_
      have h_step_hyp_30480 : (1 : ℝ) ≤ 1 + derivDef_10 D y (arithmeticAction γ y) := by linarith
      exact mul_le_mul (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ h_step_hyp_30480 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) (by positivity) (by positivity)

end PureShimura.CoreArithmeticNs3740
