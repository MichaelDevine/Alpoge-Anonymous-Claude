import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix
variable {g : ℕ}

private theorem matrix_linear_eq_lem_10236 (c : IsMultiplicativeSpectrumPoint g) : c.1 * (c⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel c)

private theorem matrix_linear_eq_lem_6450 (c : IsMultiplicativeSpectrumPoint g) : (c⁻¹).1 * c.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel c)

private theorem matrix_eq_lem_766 (x y : AbelianHeightsNs14 g ℚ) : toR (x * y) = toR x * toR y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private theorem matrix_eq_lem_772 (x y : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (x * y) = combinatoricsGraphDef_32 x * combinatoricsGraphDef_32 y :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem matrix_linear_exists_lem_1020 (x y : AbelianHeightsNs14 g ℤ) : toR (combinatoricsGraphDef_32 (x * y)) = toR (combinatoricsGraphDef_32 x) * toR (combinatoricsGraphDef_32 y) := by
  rw [matrix_eq_lem_772, matrix_eq_lem_766]

private theorem matrix_linear_exists_lem_88 (z : AbelianHeightsNs14 g ℚ) : ∃ (D : ℕ) (w : AbelianHeightsNs14 g ℤ), 0 < D ∧ combinatoricsGraphDef_32 w = (D : ℚ) • z := by
  set D := ∏ i, ∏ j, (z i j).den
  have hD : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (z i j).den_pos
  have h : ∀ i j, ∃ m : ℤ, (m : ℚ) = D * z i j := by
    intro i j
    obtain ⟨k, hk⟩ : (z i j).den ∣ D :=
      (Finset.dvd_prod_of_mem (fun j => (z i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (z i j).den) (Finset.mem_univ i))
    refine ⟨k * (z i j).num, ?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose w hw using h
  exact ⟨D, Matrix.of w, hD, by ext i j; simp [combinatoricsGraphDef_32, hw]⟩

private theorem abs_le_lem_1262 {P : AbelianHeightsNs14 g ℝ} (hP : P.PosDef) (c : ℝ) :
    {w : AbelianHeightsNs14 g ℤ | (toR (combinatoricsGraphDef_32 w) * (P⁻¹ * (toR (combinatoricsGraphDef_32 w))ᵀ * P)).trace ≤ c}.Finite := by
  have hH := hP.isHermitian
  set U : AbelianHeightsNs14 g ℝ := ↑hH.eigenvectorUnitary with hU
  set s : artinGaloisDef_1040 g → ℝ := fun i => Real.sqrt (hH.eigenvalues i) with hs
  have hd : ∀ i, 0 < hH.eigenvalues i := hP.eigenvalues_pos
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hd i)
  have hss : ∀ i, s i * s i = hH.eigenvalues i := fun i => Real.mul_self_sqrt (hd i).le
  have h_step_hyp_31472 : Uᵀ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hPs : P = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    simpa using this
  set R : AbelianHeightsNs14 g ℝ := diagonal s * Uᵀ with hR
  set h_step_hyp_57264 : AbelianHeightsNs14 g ℝ := U * diagonal (fun i => (s i)⁻¹) with h_integrable_hyp_56
  have h_step_hyp_13826 : R * h_step_hyp_57264 = 1 := by
    rw [hR, h_integrable_hyp_56, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, h_step_hyp_31472, Matrix.one_mul, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs0 i).ne'
  have h_step_hyp_48070 : h_step_hyp_57264 * R = 1 := by
    rw [hR, h_integrable_hyp_56, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have : (fun i => (s i)⁻¹ * s i) = fun _ => (1 : ℝ) := by
      funext i; exact inv_mul_cancel₀ (hs0 i).ne'
    rw [this, diagonal_one, Matrix.one_mul, hUU']
  have h_step_hyp_45974 : Rᵀ * R = P := by
    rw [hR, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal s), diagonal_mul_diagonal, hPs, Matrix.mul_assoc]
    congr 3; funext i; exact hss i
  have h_step_hyp_28026 : P⁻¹ = h_step_hyp_57264 * h_step_hyp_57264ᵀ := by
    apply inv_eq_right_inv
    rw [← h_step_hyp_45974, Matrix.mul_assoc, ← Matrix.mul_assoc R, h_step_hyp_13826, Matrix.one_mul, ← transpose_mul,
      h_step_hyp_48070, transpose_one]
  clear_value R h_step_hyp_57264
  have hQ : ∀ W : AbelianHeightsNs14 g ℝ, (W * (P⁻¹ * Wᵀ * P)).trace =
      ((R * W * h_step_hyp_57264) * (R * W * h_step_hyp_57264)ᵀ).trace := by
    intro W
    rw [h_step_hyp_28026, ← h_step_hyp_45974, transpose_mul, transpose_mul]
    have e1 : W * (h_step_hyp_57264 * h_step_hyp_57264ᵀ * Wᵀ * (Rᵀ * R)) = (W * (h_step_hyp_57264 * h_step_hyp_57264ᵀ * Wᵀ * Rᵀ)) * R := by
      simp only [Matrix.mul_assoc]
    have e2 : R * W * h_step_hyp_57264 * (h_step_hyp_57264ᵀ * (Wᵀ * Rᵀ)) = R * (W * (h_step_hyp_57264 * h_step_hyp_57264ᵀ * Wᵀ * Rᵀ)) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, trace_mul_comm]
  have hsq : ∀ X : AbelianHeightsNs14 g ℝ, ∀ a b, |X a b| ≤ 1 + (X * Xᵀ).trace := by
    intro X a b
    have matrix_linear_mem_lem_1702 : (X * Xᵀ).trace = ∑ i, ∑ j, X i j * X i j := by
      simp [trace, mul_apply]
    have hle : X a b * X a b ≤ ∑ i, ∑ j, X i j * X i j := by
      have h1 : X a b * X a b ≤ ∑ j, X a j * X a j :=
        Finset.single_le_sum (f := fun j => X a j * X a j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ b)
      have h2 : ∑ j, X a j * X a j ≤ ∑ i, ∑ j, X i j * X i j :=
        Finset.single_le_sum (f := fun i => ∑ j, X i j * X i j)
          (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ a)
      linarith
    rw [matrix_linear_mem_lem_1702]
    nlinarith [sq_abs (X a b), sq_nonneg (|X a b| - 1)]
  set IsMvpolyPolyCardExistsPred10 : artinGaloisDef_1040 g → artinGaloisDef_1040 g → ℝ := fun i j => (1 + c) * ∑ a, ∑ b, |h_step_hyp_57264 i a| * |R b j| with supp_coeff_le_of_mvpoly_poly_lem_80
  refine (Set.finite_Icc (fun i j => -⌈IsMvpolyPolyCardExistsPred10 i j⌉) (fun i j => ⌈IsMvpolyPolyCardExistsPred10 i j⌉) :
    (Set.Icc _ _ : Set (artinGaloisDef_1040 g → artinGaloisDef_1040 g → ℤ)).Finite).subset ?_
  intro w hw
  set W := toR (combinatoricsGraphDef_32 w) with hW
  set X := R * W * h_step_hyp_57264 with hX
  have h_eq_hyp_8822 : W = h_step_hyp_57264 * X * R := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_step_hyp_48070, Matrix.one_mul, Matrix.mul_assoc,
      h_step_hyp_48070, Matrix.mul_one]
  have h_card_eq_hyp_30 : (X * Xᵀ).trace ≤ c := by rw [hX, ← hQ]; exact hw
  have h_step_hyp_1538 : ∀ i j, |(w i j : ℝ)| ≤ IsMvpolyPolyCardExistsPred10 i j := by
    intro i j
    have h_eq_hyp_58 : (w i j : ℝ) = W i j := by rw [hW]; exact (Rat.cast_intCast _).symm
    rw [h_eq_hyp_58, h_eq_hyp_8822]
    simp only [mul_apply]
    calc |∑ b, (∑ a, h_step_hyp_57264 i a * X a b) * R b j|
        ≤ ∑ b, |(∑ a, h_step_hyp_57264 i a * X a b) * R b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, (∑ a, |h_step_hyp_57264 i a| * (1 + c)) * |R b j| := by
          gcongr with b _
          rw [abs_mul]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]
          gcongr
          exact (hsq X a b).trans (by linarith)
      _ = IsMvpolyPolyCardExistsPred10 i j := by
          rw [supp_coeff_le_of_mvpoly_poly_lem_80]
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h := (abs_le.1 (h_step_hyp_1538 i j)).1
    have : -(⌈IsMvpolyPolyCardExistsPred10 i j⌉ : ℝ) ≤ w i j := le_trans (neg_le_neg (Int.le_ceil _)) h
    exact_mod_cast this
  · have h := (abs_le.1 (h_step_hyp_1538 i j)).2
    exact Int.cast_le.1 (h.trans (Int.le_ceil _))

private theorem matrix_dvd_lem_8 (β : IsMultiplicativeSpectrumPoint g) (h : TensorLiouvilleNs68 4 β.1 1 ∨ TensorLiouvilleNs68 4 β.1 (-1)) (p q : artinGaloisDef_1040 g × artinGaloisDef_1040 g) :
    (4 : ℤ) ∣ ((Matrix.of fun p q : artinGaloisDef_1040 g × artinGaloisDef_1040 g => β.1 p.1 q.1 * (β⁻¹ : IsMultiplicativeSpectrumPoint g).1 q.2 p.2) - 1) p q := by
  have absDef_164 : ∀ A B : AbelianHeightsNs14 g ℤ, TensorLiouvilleNs68 4 A B →
      A.map (Int.castRingHom (ZMod 4)) = B.map (Int.castRingHom (ZMod 4)) := by
    intro A B hAB
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((A - B) i j) 4).2 (by exact_mod_cast hAB i j)
    simpa [sub_eq_zero] using this
  obtain ⟨s, hs, hss⟩ : ∃ s : ZMod 4, β.1.map (Int.castRingHom (ZMod 4)) = s • 1 ∧ s * s = 1 := by
    rcases h with h | h
    · exact ⟨1, by simpa using absDef_164 _ _ h, by decide⟩
    · refine ⟨-1, ?_, by decide⟩
      rw [absDef_164 _ _ h]
      ext i j
      by_cases hij : i = j <;> simp [hij]
  have hinv : (β⁻¹ : IsMultiplicativeSpectrumPoint g).1.map (Int.castRingHom (ZMod 4)) = s • 1 := by
    have h1 := congrArg (Matrix.map · (Int.castRingHom (ZMod 4))) (matrix_linear_eq_lem_6450 β)
    simp only [Matrix.map_mul, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.map_one,
      map_zero, map_one] at h1
    calc (β⁻¹ : IsMultiplicativeSpectrumPoint g).1.map (Int.castRingHom (ZMod 4))
        = (s * s) • (β⁻¹ : IsMultiplicativeSpectrumPoint g).1.map (Int.castRingHom (ZMod 4)) := by rw [hss, one_smul]
      _ = s • 1 := by rw [mul_smul, h1]
  have he : ∀ (A : AbelianHeightsNs14 g ℤ), A.map (Int.castRingHom (ZMod 4)) = s • 1 → ∀ i j,
      (A i j : ZMod 4) = s * (1 : AbelianHeightsNs14 g (ZMod 4)) i j := by
    intro A hA i j
    simpa using congrFun (congrFun hA i) j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1
  obtain ⟨p1, p2⟩ := p
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := q
  simp only [Matrix.sub_apply, Matrix.of_apply, Int.cast_sub, Int.cast_mul, he _ hs, he _ hinv,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : p1 = witt_subspace_eq_lem_336 <;> by_cases h2 : p2 = core_arithmetic_exists_lem_182
  · simp [h1, h2, hss]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]

private theorem matrix_eq_lem_886 (β : IsMultiplicativeSpectrumPoint g) (m : AbelianHeightsNs14 g ℤ) :
    (Matrix.of fun p q : artinGaloisDef_1040 g × artinGaloisDef_1040 g => β.1 p.1 q.1 * (β⁻¹ : IsMultiplicativeSpectrumPoint g).1 q.2 p.2) *ᵥ
      (fun p => m p.1 p.2) = fun p => (β.1 * m * (β⁻¹).1) p.1 p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem matrix_eq_lem_232 (β : IsMultiplicativeSpectrumPoint g) (w : AbelianHeightsNs14 g ℤ) (n : ℕ) :
    (Matrix.of fun p q : artinGaloisDef_1040 g × artinGaloisDef_1040 g => β.1 p.1 q.1 * (β⁻¹ : IsMultiplicativeSpectrumPoint g).1 q.2 p.2) ^ n *ᵥ
      (fun p => w p.1 p.2) = fun p => ((β ^ n).1 * w * ((β ^ n)⁻¹).1) p.1 p.2 := by
  induction n with
  | zero => funext p; simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, matrix_eq_lem_886, pow_succ', _root_.mul_inv_rev]
    simp only [Submonoid.coe_mul, Matrix.mul_assoc]

private theorem matrix_linear_eq_lem_11196 (hL2 : ArtinGaloisNs94) (β : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    matrixMatrixDef_250 (arithmeticAction β.1 τ) = (toR (combinatoricsGraphDef_32 (β⁻¹).1))ᵀ * matrixMatrixDef_250 τ * toR (combinatoricsGraphDef_32 (β⁻¹).1) := by
  have hα := ((hL2 g).2.1 β).1
  have hcx := (((hL2 g).2.2.2 _ hα).2 τ hτ).2.1
  have h_step_hyp_1140 : toR (combinatoricsGraphDef_32 β.1) * toR (combinatoricsGraphDef_32 (β⁻¹).1) = 1 := by
    rw [← matrix_linear_exists_lem_1020, matrix_linear_eq_lem_10236]; simp [toR, combinatoricsGraphDef_32]
  have hinv : (toR (combinatoricsGraphDef_32 β.1))⁻¹ = toR (combinatoricsGraphDef_32 (β⁻¹).1) := Matrix.inv_eq_right_inv h_step_hyp_1140
  have mvpoly_poly_submodule_exists_lem_6 : (toR (combinatoricsGraphDef_32 β.1))ᵀ * J (Fin g) ℝ * toR (combinatoricsGraphDef_32 β.1) = J (Fin g) ℝ := by
    have h' := congrArg (fun m => toR (combinatoricsGraphDef_32 m)) (SymplecticGroup.mem_iff'.1 β.2)
    have matrix_eq_zero_lem_168 : toR (combinatoricsGraphDef_32 (J (Fin g) ℤ)) = J (Fin g) ℝ := by
      exact (congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.map_J (Fin g) (Int.castRingHom ℚ))).trans
        (Matrix.map_J (Fin g) (Rat.castHom ℝ))
    have hT : toR (combinatoricsGraphDef_32 β.1ᵀ) = (toR (combinatoricsGraphDef_32 β.1))ᵀ := by simp [toR, combinatoricsGraphDef_32, Matrix.transpose_map]
    simpa only [matrix_linear_exists_lem_1020, matrix_eq_zero_lem_168, hT] using h'
  have matrix_eq_zero_lem_168 : J (Fin g) ℝ * toR (combinatoricsGraphDef_32 β.1) = (toR (combinatoricsGraphDef_32 (β⁻¹).1))ᵀ * J (Fin g) ℝ := by
    calc J (Fin g) ℝ * toR (combinatoricsGraphDef_32 β.1)
        = (toR (combinatoricsGraphDef_32 β.1) * toR (combinatoricsGraphDef_32 (β⁻¹).1))ᵀ * J (Fin g) ℝ * toR (combinatoricsGraphDef_32 β.1) := by
          rw [h_step_hyp_1140, Matrix.transpose_one, Matrix.one_mul]
      _ = (toR (combinatoricsGraphDef_32 (β⁻¹).1))ᵀ * ((toR (combinatoricsGraphDef_32 β.1))ᵀ * J (Fin g) ℝ * toR (combinatoricsGraphDef_32 β.1)) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (toR (combinatoricsGraphDef_32 (β⁻¹).1))ᵀ * J (Fin g) ℝ := by rw [mvpoly_poly_submodule_exists_lem_6]
  rw [matrixMatrixDef_250, matrixMatrixDef_250, (hL2 g).1, hcx, hinv]
  calc -(J (Fin g) ℝ * (toR (combinatoricsGraphDef_32 β.1) * artinGaloisDef_132 τ * toR (combinatoricsGraphDef_32 (β⁻¹).1)))
      = -(J (Fin g) ℝ * toR (combinatoricsGraphDef_32 β.1) * artinGaloisDef_132 τ * toR (combinatoricsGraphDef_32 (β⁻¹).1)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [matrix_eq_zero_lem_168]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

private theorem matrix_linear_eq_lem_7886 {𝔩 : Lie g} {β : IsMultiplicativeSpectrumPoint g} (h : CoreArithmeticNs3204 (combinatoricsGraphDef_32 β.1) 𝔩 𝔩) {W : AbelianHeightsNs14 g ℝ}
    (hW : ∀ A ∈ 𝔩, W * toR A = toR A * W) (A : AbelianHeightsNs14 g ℚ) (hA : A ∈ 𝔩) :
    toR (combinatoricsGraphDef_32 β.1) * W * toR (combinatoricsGraphDef_32 (β⁻¹).1) * toR A = toR A * (toR (combinatoricsGraphDef_32 β.1) * W * toR (combinatoricsGraphDef_32 (β⁻¹).1)) := by
  have h_step_hyp_9322 : combinatoricsGraphDef_32 β.1 * combinatoricsGraphDef_32 (β⁻¹).1 = 1 := by rw [← matrix_eq_lem_772, matrix_linear_eq_lem_10236]; simp [combinatoricsGraphDef_32]
  have hA' : combinatoricsGraphDef_32 (β⁻¹).1 * A * combinatoricsGraphDef_32 β.1 ∈ 𝔩 := by
    apply (h _).2
    rw [Matrix.inv_eq_right_inv h_step_hyp_9322]
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, h_step_hyp_9322, Matrix.one_mul, Matrix.mul_assoc, h_step_hyp_9322, Matrix.mul_one]
  have hc := hW _ hA'
  simp only [matrix_eq_lem_766] at hc
  have hR1 : toR (combinatoricsGraphDef_32 β.1) * toR (combinatoricsGraphDef_32 (β⁻¹).1) = 1 := by rw [← matrix_eq_lem_766, h_step_hyp_9322]; simp [toR]
  calc toR (combinatoricsGraphDef_32 β.1) * W * toR (combinatoricsGraphDef_32 (β⁻¹).1) * toR A
      = toR (combinatoricsGraphDef_32 β.1) * (W * (toR (combinatoricsGraphDef_32 (β⁻¹).1) * toR A * toR (combinatoricsGraphDef_32 β.1))) * toR (combinatoricsGraphDef_32 (β⁻¹).1) := by
        simp only [Matrix.mul_assoc, hR1, Matrix.mul_one]
    _ = toR (combinatoricsGraphDef_32 β.1) * (toR (combinatoricsGraphDef_32 (β⁻¹).1) * toR A * toR (combinatoricsGraphDef_32 β.1) * W) * toR (combinatoricsGraphDef_32 (β⁻¹).1) := by
        rw [hc]
    _ = toR A * (toR (combinatoricsGraphDef_32 β.1) * W * toR (combinatoricsGraphDef_32 (β⁻¹).1)) := by
        simp only [← Matrix.mul_assoc, hR1, Matrix.one_mul]

private theorem matrix_linear_eq_lem_112 (val_fld_5668 : coefficientNorm) (hL2 : ArtinGaloisNs94) (val_fld_3424 : ArtinGaloisNs3142) {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} {β : IsMultiplicativeSpectrumPoint g}
    (hN : ArtinGaloisNs1668 𝔩 τ) (h_mem_hyp_2884 : arithmeticAction β.1 τ ∈ submoduleAbsDef 𝔩 τ) {W : AbelianHeightsNs14 g ℝ}
    (hW : ∀ A ∈ 𝔩, toR (combinatoricsGraphDef_32 β.1) * W * toR (combinatoricsGraphDef_32 (β⁻¹).1) * toR A =
      toR A * (toR (combinatoricsGraphDef_32 β.1) * W * toR (combinatoricsGraphDef_32 (β⁻¹).1))) :
    (toR (combinatoricsGraphDef_32 β.1) * W * toR (combinatoricsGraphDef_32 (β⁻¹).1) * ((matrixMatrixDef_250 τ)⁻¹ *
      (toR (combinatoricsGraphDef_32 β.1) * W * toR (combinatoricsGraphDef_32 (β⁻¹).1))ᵀ * matrixMatrixDef_250 τ)).trace = (W * ((matrixMatrixDef_250 τ)⁻¹ * Wᵀ * matrixMatrixDef_250 τ)).trace := by
  have h_dvd_hyp_98 := (val_fld_3424 g 𝔩 τ _ hN hW).2 _ h_mem_hyp_2884
  rw [matrix_linear_eq_lem_11196 hL2 β hN.1] at h_dvd_hyp_98
  set B := toR (combinatoricsGraphDef_32 β.1) with hB
  set CoreArithmeticNs3880 := toR (combinatoricsGraphDef_32 (β⁻¹).1) with hBi
  set P := matrixMatrixDef_250 τ with hP
  have hR1 : B * CoreArithmeticNs3880 = 1 := by rw [hB, hBi, ← matrix_linear_exists_lem_1020, matrix_linear_eq_lem_10236]; simp [toR, combinatoricsGraphDef_32]
  have h_le_hyp_668 : CoreArithmeticNs3880 * B = 1 := by rw [hB, hBi, ← matrix_linear_exists_lem_1020, matrix_linear_eq_lem_6450]; simp [toR, combinatoricsGraphDef_32]
  have val_fld_6406 : Bᵀ * CoreArithmeticNs3880ᵀ = 1 := by rw [← Matrix.transpose_mul, h_le_hyp_668, Matrix.transpose_one]
  have diff_det_eq_of_matrix_lem_6 : IsUnit P.det := by rw [((val_fld_5668 g).1 τ hN.1).2.2.2.1]; exact isUnit_one
  have h_eq_hyp_7050 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P diff_det_eq_of_matrix_lem_6
  have hinv : (CoreArithmeticNs3880ᵀ * P * CoreArithmeticNs3880)⁻¹ = B * P⁻¹ * Bᵀ := by
    apply Matrix.inv_eq_left_inv
    calc B * P⁻¹ * Bᵀ * (CoreArithmeticNs3880ᵀ * P * CoreArithmeticNs3880) = B * (P⁻¹ * (Bᵀ * CoreArithmeticNs3880ᵀ) * P) * CoreArithmeticNs3880 := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [val_fld_6406, Matrix.mul_one, h_eq_hyp_7050, Matrix.mul_one, hR1]
  rw [hinv] at h_dvd_hyp_98
  rw [← h_dvd_hyp_98]
  have h_step_hyp_42246 : ∀ M : AbelianHeightsNs14 g ℝ, CoreArithmeticNs3880 * (B * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h_le_hyp_668, Matrix.one_mul]
  have h_step_hyp_55402 : ∀ M : AbelianHeightsNs14 g ℝ, Bᵀ * (CoreArithmeticNs3880ᵀ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, val_fld_6406, Matrix.one_mul]
  have key : B * W * CoreArithmeticNs3880 * (B * P⁻¹ * Bᵀ * (B * W * CoreArithmeticNs3880)ᵀ * (CoreArithmeticNs3880ᵀ * P * CoreArithmeticNs3880)) =
      B * (W * (P⁻¹ * Wᵀ * P)) * CoreArithmeticNs3880 := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, h_step_hyp_42246, h_step_hyp_55402]
  rw [key, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h_le_hyp_668, Matrix.one_mul]

theorem PolynomialRingsNs642.matrix_linear_mem_lem_802 : coefficientNorm → ArtinGaloisNs94 → ArtinGaloisNs1838 → MatrixLinearNs2856 → PolynomialRingsNs1912 → PolynomialRingsNs2336 → ArtinGaloisNs3142 → MatrixStruct112 → ArtinGaloisNs674 := by
  intro val_fld_5668 hL2 _ _ val_fld_4048 val_fld_5648 val_fld_3424 val_fld_4204 g 𝔩 τ β hT hws
  have hα : combinatoricsGraphDef_32 β.1 ∈ symplecticGroup (Fin g) ℚ := ((hL2 g).2.1 β).1
  have hτ : τ ∈ absDef_314 g := hT.1.1
  have hact : arithmeticAction β.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 β.1) := funext ((hL2 g).1 β.1)
  obtain ⟨h_step_hyp_27536, h_mem_hyp_1386⟩ := (val_fld_5648 g _ hα).1 𝔩
  obtain ⟨-, -, h_prod_mem_hyp_4⟩ := (val_fld_5648 g _ hα).2.2 𝔩 h_step_hyp_27536 h_mem_hyp_1386
  obtain ⟨-, hT', -, h_step_hyp_6472, -⟩ := h_prod_mem_hyp_4 τ hτ
  have hT'' := hT' hT
  have h_step_hyp_1536 : submoduleAbsDef h_step_hyp_27536 (artinGaloisDef_1512 (combinatoricsGraphDef_32 β.1) τ) = submoduleAbsDef 𝔩 τ := by rw [← h_step_hyp_6472, ← hact, hws]
  have h1 : 𝔩 ≤ h_step_hyp_27536 := ((val_fld_4048 g 𝔩 τ).2 hT).2.2 h_step_hyp_27536 _ hT''.1 h_step_hyp_1536.ge
  have h2 : h_step_hyp_27536 ≤ 𝔩 := ((val_fld_4048 g h_step_hyp_27536 _).2 hT'').2.2 𝔩 τ hT.1 h_step_hyp_1536.le
  have h_step_hyp_24128 : CoreArithmeticNs3204 (combinatoricsGraphDef_32 β.1) 𝔩 𝔩 := by rwa [le_antisymm h2 h1] at h_mem_hyp_1386
  refine ⟨h_step_hyp_24128, fun hβ z hz => ?_⟩
  have h_mem_hyp_2746 : τ ∈ submoduleAbsDef 𝔩 τ := ⟨hτ, by simp⟩
  have h_mem_hyp_2884 : arithmeticAction β.1 τ ∈ submoduleAbsDef 𝔩 τ := hws ▸ ⟨τ, h_mem_hyp_2746, rfl⟩
  obtain ⟨D, w, hD, hw⟩ := matrix_linear_exists_lem_88 z
  have hwc : ∀ A ∈ 𝔩, toR (combinatoricsGraphDef_32 w) * toR A = toR A * toR (combinatoricsGraphDef_32 w) := by
    intro A hA
    rw [← matrix_eq_lem_766, ← matrix_eq_lem_766, hw, Matrix.smul_mul, Matrix.mul_smul, hz A hA]
  set Q : AbelianHeightsNs14 g ℝ → ℝ := fun W => (W * ((matrixMatrixDef_250 τ)⁻¹ * Wᵀ * matrixMatrixDef_250 τ)).trace with hQ
  set f : ℕ → AbelianHeightsNs14 g ℤ := fun n => (β ^ n).1 * w * ((β ^ n)⁻¹).1 with hf
  have h_step_hyp_10712 : ∀ n, (∀ A ∈ 𝔩, toR (combinatoricsGraphDef_32 (f n)) * toR A = toR A * toR (combinatoricsGraphDef_32 (f n))) ∧
      Q (toR (combinatoricsGraphDef_32 (f n))) = Q (toR (combinatoricsGraphDef_32 w)) := by
    intro n
    induction n with
    | zero => simpa [hf] using hwc
    | succ n ih =>
      have matrix_eq_lem_1888 : f (n + 1) = β.1 * f n * (β⁻¹).1 := by
        simp only [hf, pow_succ', _root_.mul_inv_rev, Submonoid.coe_mul, Matrix.mul_assoc]
      have hc := matrix_linear_eq_lem_7886 h_step_hyp_24128 ih.1
      rw [matrix_eq_lem_1888, matrix_linear_exists_lem_1020, matrix_linear_exists_lem_1020]
      exact ⟨hc, (matrix_linear_eq_lem_112 val_fld_5668 hL2 val_fld_3424 hT.1 h_mem_hyp_2884 hc).trans ih.2⟩
  obtain ⟨a, b, hab, hfab⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := f)
    (t := {w' : AbelianHeightsNs14 g ℤ | Q (toR (combinatoricsGraphDef_32 w')) ≤ Q (toR (combinatoricsGraphDef_32 w))}) (fun n => (h_step_hyp_10712 n).2.le)
    (abs_le_lem_1262 ((val_fld_5668 g).1 τ hτ).2.2.1 _)
  have h_step_hyp_41612 : ∀ (c : IsMultiplicativeSpectrumPoint g) (x y : AbelianHeightsNs14 g ℤ), c.1 * x * (c⁻¹).1 = c.1 * y * (c⁻¹).1 → x = y := by
    intro c x y h
    have := congrArg (fun m => (c⁻¹).1 * m * c.1) h
    simpa only [Matrix.mul_assoc, matrix_linear_eq_lem_6450, Matrix.mul_one, ← Matrix.mul_assoc (c⁻¹).1,
      Matrix.one_mul] using this
  have hfix : (β ^ (b - a)).1 * w * ((β ^ (b - a))⁻¹).1 = w := by
    apply h_step_hyp_41612 (β ^ a)
    have hb : β ^ b = β ^ a * β ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
    have := hfab.symm
    simp only [hf, hb, _root_.mul_inv_rev, Submonoid.coe_mul] at this
    simpa only [Matrix.mul_assoc] using this
  have core_arithmetic_eq_lem_15176 := matrix_eq_lem_232 β w (b - a)
  rw [hfix] at core_arithmetic_eq_lem_15176
  have h_eq_hyp_9214 := val_fld_4204 (artinGaloisDef_1040 g × artinGaloisDef_1040 g) _ (fun p => w p.1 p.2) (b - a) (matrix_dvd_lem_8 β hβ)
    (Nat.sub_pos_of_lt hab) core_arithmetic_eq_lem_15176
  rw [← pow_one (Matrix.of _), matrix_eq_lem_232, pow_one] at h_eq_hyp_9214
  have h_mem_hyp_2432 : β.1 * w * (β⁻¹).1 = w := by
    ext i j
    exact congrFun h_eq_hyp_9214 (i, j)
  have h_step_hyp_46220 : β.1 * w = w * β.1 := by
    calc β.1 * w = β.1 * w * ((β⁻¹).1 * β.1) := by rw [matrix_linear_eq_lem_6450, Matrix.mul_one]
      _ = w * β.1 := by rw [← Matrix.mul_assoc, h_mem_hyp_2432]
  have hq := congrArg combinatoricsGraphDef_32 h_step_hyp_46220
  rw [matrix_eq_lem_772, matrix_eq_lem_772, hw, Matrix.smul_mul, Matrix.mul_smul] at hq
  exact smul_right_injective _ (by exact_mod_cast hD.ne') hq

end MatrixLinearNs2372
