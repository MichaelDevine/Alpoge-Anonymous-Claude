module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic318
import Proofs.CoreArithmetic.AbelianHeightsMatrixDetZmod
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart67

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma zmod_iff_of_matrix_lem {ι : Type} [DecidableEq ι] (n : ℕ)
    (γ : Matrix ι ι ℤ) : CoreArithmeticNs3394 n γ ↔ γ.map (Int.cast : ℤ → ZMod n) = 1 := by
  constructor
  · intro h
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (h i j)
    rw [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this]
    by_cases hij : i = j <;> simp [one_apply, hij]
  · intro h i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1
    have := congrFun (congrFun h i) j
    rw [Matrix.map_apply] at this
    rw [Matrix.sub_apply, Int.cast_sub, this]
    by_cases hij : i = j <;> simp [one_apply, hij]

private lemma matrix_linear_prop_of_matrix_lem_70 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {γ δ : Matrix ι ι ℤ} (hγ : CoreArithmeticNs3394 n γ) (hδ : CoreArithmeticNs3394 n δ) :
    CoreArithmeticNs3394 n (γ * δ) := by
  rw [zmod_iff_of_matrix_lem] at hγ hδ ⊢
  have := Matrix.map_mul (f := Int.castRingHom (ZMod n)) (L := γ) (M := δ)
  simp only [Int.coe_castRingHom] at this
  rw [this, hγ, hδ, Matrix.one_mul]

private lemma matrix_linear_prop_of_matrix_lem_132 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hA : CoreArithmeticNs3394 2 A) (hB : ∀ i j, (2 : ℤ) ∣ B i j) (hC : ∀ i j, (2 : ℤ) ∣ C i j)
    (hD : CoreArithmeticNs3394 2 D) : CoreArithmeticNs3394 2 (fromBlocks A B C D) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa [one_apply] using hA i j
  · simpa [one_apply] using hB i j
  · simpa [one_apply] using hC i j
  · simpa [one_apply] using hD i j

private lemma matrix_linear_eq_of_matrix_lem_1316 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma matrix_linear_eq_of_matrix_lem_602 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma matrix_linear_eq_of_matrix_lem_1058 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma matrix_linear_eq_of_matrix_det_lem_90 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hu : IsUnit (matrixMatrixDef_60 γ₂ τ).det) :
    matrixMatrixDef_60 (γ₁ * γ₂) τ =
      matrixMatrixDef_60 γ₁ (matrixMatrixDef_20 γ₂ τ) * matrixMatrixDef_60 γ₂ τ := by
  have mvpoly_poly_coeff_eq_lem_106 : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) =
      γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
    simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := matrixMatrixDef_20 γ₂ τ with hτ₂
  set Q₂ := matrixMatrixDef_60 γ₂ τ with hQ₂
  have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
    rw [hτ₂, matrixMatrixDef_20, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have h_step_hyp_4788 : matrixMatrixDef_60 γ₁ τ₂ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
  have h_step_hyp_58392 : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
  have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
      G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
  rw [matrixMatrixDef_60, mvpoly_poly_coeff_eq_lem_106, matrix_linear_eq_of_matrix_lem_602, matrix_linear_eq_of_matrix_lem_1058, h_step_hyp_4788, h2, h1, h_step_hyp_58392]
  noncomm_ring

private def matrixDetZmodDef_2 (a : ZMod 4) : ℂ := if a = 1 then 1 else -1

private lemma det_zmod_eq_of_matrix_lem_6 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    matrixDetZmodDef γ = matrixDetZmodDef_2 ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) := rfl

private lemma matrix_linear_eq_of_zmod_lem_176 {a b : ZMod 4} (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) :
    matrixDetZmodDef_2 (a * b) = matrixDetZmodDef_2 a * matrixDetZmodDef_2 b := by
  have e : (3 : ZMod 4) * 3 = 1 := by decide
  have n : (3 : ZMod 4) ≠ 1 := by decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [matrixDetZmodDef_2, e, n]

private lemma matrix_linear_prop_of_matrix_lem_52 {n : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CoreArithmeticNs3394 n γ) : CoreArithmeticNs3394 n γ.toBlocks₂₂ := fun i j => by
  simpa [toBlocks₂₂, one_apply] using h (Sum.inr i) (Sum.inr j)

private lemma det_zmod_eq_of_matrix_lem {n : ℕ} {D : Matrix (Fin g) (Fin g) ℤ}
    (h : CoreArithmeticNs3394 n D) : ((D.det : ℤ) : ZMod n) = 1 := by
  rw [zmod_iff_of_matrix_lem] at h
  have := RingHom.map_det (Int.castRingHom (ZMod n)) D
  simp only [Int.coe_castRingHom, RingHom.mapMatrix_apply] at this
  rw [this, h, det_one]

private lemma det_zmod_eq_of_matrix_lem_10 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CoreArithmeticNs3394 2 γ) :
    ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 ∨ ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 3 := by
  have h2 := det_zmod_eq_of_matrix_lem (matrix_linear_prop_of_matrix_lem_52 h)
  have h2' : γ.toBlocks₂₂.det % 2 = 1 := by
    have := (ZMod.intCast_eq_intCast_iff' (γ.toBlocks₂₂.det) 1 2).1 (by simpa using h2)
    simpa using this
  have h4 : γ.toBlocks₂₂.det % 4 = 1 ∨ γ.toBlocks₂₂.det % 4 = 3 := by omega
  rw [← ZMod.intCast_mod (γ.toBlocks₂₂.det) 4]
  have matrix_linear_eq_lem_662 : ((4 : ℕ) : ℤ) = 4 := rfl
  rcases h4 with h4 | h4 <;> rw [matrix_linear_eq_lem_662, h4] <;> simp

private lemma matrix_linear_dvd_of_matrix_lem_6 {M N : Matrix (Fin g) (Fin g) ℤ} (hM : ∀ i j, (2 : ℤ) ∣ M i j)
    (hN : ∀ i j, (2 : ℤ) ∣ N i j) (i j : Fin g) : (4 : ℤ) ∣ (M * N) i j := by
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => by
    have := mul_dvd_mul (hM i k) (hN k j)
    norm_num at this
    exact this

private lemma matrix_linear_eq_of_matrix_lem_1356 {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : CoreArithmeticNs3394 2 γ) (hδ : CoreArithmeticNs3394 2 δ) :
    matrixDetZmodDef (γ * δ) = matrixDetZmodDef γ * matrixDetZmodDef δ := by
  have hC : ∀ i j, (2 : ℤ) ∣ γ.toBlocks₂₁ i j := fun i j => by
    simpa [toBlocks₂₁, one_apply] using hγ (Sum.inr i) (Sum.inl j)
  have hB : ∀ i j, (2 : ℤ) ∣ δ.toBlocks₁₂ i j := fun i j => by
    simpa [toBlocks₁₂, one_apply] using hδ (Sum.inl i) (Sum.inr j)
  have witt_subspace_eq_zero_lem_174 : (γ.toBlocks₂₁ * δ.toBlocks₁₂).map (Int.cast : ℤ → ZMod 4) = 0 := by
    ext i j
    rw [Matrix.map_apply, Matrix.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast matrix_linear_dvd_of_matrix_lem_6 hC hB i j)
  have hmul : ∀ M N : Matrix (Fin g) (Fin g) ℤ,
      (M * N).map (Int.cast : ℤ → ZMod 4) =
        M.map (Int.cast : ℤ → ZMod 4) * N.map (Int.cast : ℤ → ZMod 4) := fun M N => by
    simpa using Matrix.map_mul (f := Int.castRingHom (ZMod 4)) (L := M) (M := N)
  have diff_det_eq_of_matrix_lem_6 : ∀ M : Matrix (Fin g) (Fin g) ℤ,
      ((M.det : ℤ) : ZMod 4) = (M.map (Int.cast : ℤ → ZMod 4)).det := fun M => by
    simpa using RingHom.map_det (Int.castRingHom (ZMod 4)) M
  have key : (((γ * δ).toBlocks₂₂.det : ℤ) : ZMod 4) =
      ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) * ((δ.toBlocks₂₂.det : ℤ) : ZMod 4) := by
    rw [diff_det_eq_of_matrix_lem_6, diff_det_eq_of_matrix_lem_6, diff_det_eq_of_matrix_lem_6, matrix_linear_eq_of_matrix_lem_1316, Matrix.map_add _ Int.cast_add, witt_subspace_eq_zero_lem_174, zero_add, hmul,
      det_mul]
  rw [det_zmod_eq_of_matrix_lem_6, det_zmod_eq_of_matrix_lem_6, det_zmod_eq_of_matrix_lem_6, key,
    matrix_linear_eq_of_zmod_lem_176 (det_zmod_eq_of_matrix_lem_10 hγ) (det_zmod_eq_of_matrix_lem_10 hδ)]

private lemma matrix_linear_eq_of_matrix_lem_66 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CoreArithmeticNs3394 4 γ) : matrixDetZmodDef γ = 1 := by
  rw [det_zmod_eq_of_matrix_lem_6, det_zmod_eq_of_matrix_lem (matrix_linear_prop_of_matrix_lem_52 h)]
  simp [matrixDetZmodDef_2]

private lemma matrix_linear_prop_of_matrix_lem_162 {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hnm : n ∣ m) (h : CoreArithmeticNs3394 m γ) : CoreArithmeticNs3394 n γ := fun i j =>
  dvd_trans (Int.natCast_dvd_natCast.2 hnm) (h i j)

private lemma matrix_linear_prop_of_matrix_det_lem_90 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (h : CoreArithmeticNs3394 2 U) : CoreArithmeticNs3394 2 (U⁻¹)ᵀ := by
  rw [zmod_iff_of_matrix_lem] at h ⊢
  have hm := Matrix.map_mul (f := Int.castRingHom (ZMod 2)) (L := U) (M := U⁻¹)
  rw [mul_nonsing_inv _ hU] at hm
  have hm' : (U⁻¹).map (Int.cast : ℤ → ZMod 2) = 1 := by
    have h' : U.map (Int.castRingHom (ZMod 2)) = 1 := by simpa using h
    rw [h', Matrix.one_mul] at hm
    simpa using hm.symm
  rw [Matrix.transpose_map, hm', transpose_one]

private lemma matrix_linear_mem_of_matrix_lem_16 {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CoreArithmeticNs1756 δ) : δ ∈ symplecticGroup (Fin g) ℤ ∧ CoreArithmeticNs3394 2 δ := by
  have h1 : CoreArithmeticNs3394 2 (1 : Matrix (Fin g) (Fin g) ℤ) := fun i j => by simp
  have h0 : ∀ i j, (2 : ℤ) ∣ (0 : Matrix (Fin g) (Fin g) ℤ) i j := fun i j => by simp
  have h2 : ∀ (B : Matrix (Fin g) (Fin g) ℤ) i j, (2 : ℤ) ∣ (2 • B) i j := fun B i j => by
    simp [Matrix.smul_apply]
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, hU, polynomial_rings_le_lem_644, rfl⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp, by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp⟩,
      matrix_linear_prop_of_matrix_lem_132 h1 (h2 B) h0 h1⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp, by simp⟩,
      matrix_linear_prop_of_matrix_lem_132 h1 h0 (h2 B) h1⟩
  · have hinv : U * U⁻¹ = 1 := mul_nonsing_inv _ hU
    exact ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
      rw [← transpose_mul, mul_eq_one_comm.1 hinv]; simp⟩,
      matrix_linear_prop_of_matrix_lem_132 polynomial_rings_le_lem_644 h0 h0 (matrix_linear_prop_of_matrix_det_lem_90 hU polynomial_rings_le_lem_644)⟩

private lemma det_eq_of_matrix_lem_98 (hT : IsMatrixDetExistsPred26)
    (hL : IsMatrixDetExistsPred10) (hU : IsMatrixDetExistsPred44)
    {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h : CoreArithmeticNs1756 δ) :
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ, IsMatrixPropPred14 δ τ s ∧
      s ^ 2 = matrixDetZmodDef δ * (matrixMatrixDef_60 δ τ).det := by
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, diff_det_eq_of_matrix_lem_6, polynomial_rings_le_lem_644, rfl⟩
  · obtain ⟨τ, hτ, s, hs, core_arithmetic_eq_lem_15176⟩ := hT g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [core_arithmetic_eq_lem_15176, det_zmod_eq_of_matrix_lem_6, toBlocks_fromBlocks₂₂, det_one]
    simp [matrixDetZmodDef_2]
  · obtain ⟨τ, hτ, s, hs, core_arithmetic_eq_lem_15176⟩ := hL g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [core_arithmetic_eq_lem_15176, det_zmod_eq_of_matrix_lem_6, toBlocks_fromBlocks₂₂, det_one]
    simp [matrixDetZmodDef_2]
  · obtain ⟨τ, hτ, s, hs, core_arithmetic_eq_lem_15176⟩ := hU g U diff_det_eq_of_matrix_lem_6 polynomial_rings_le_lem_644
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [core_arithmetic_eq_lem_15176, det_zmod_eq_of_matrix_lem_6, toBlocks_fromBlocks₂₂, det_transpose]
    have hm : U.det * (U⁻¹).det = 1 := by rw [← det_mul, mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6, det_one]
    congr 1
    rcases Int.isUnit_iff.1 diff_det_eq_of_matrix_lem_6 with h1 | h1
    · have : (U⁻¹).det = 1 := by rw [h1] at hm; omega
      rw [this, h1]
      simp [matrixDetZmodDef_2]
    · have : (U⁻¹).det = -1 := by rw [h1] at hm; omega
      have n : (-1 : ZMod 4) ≠ 1 := by decide
      rw [this, h1]
      simp [matrixDetZmodDef_2, n]

private lemma matrix_eq_lem_2674 (g : ℕ) : Siegel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

theorem matrix_det_eq_lem_76 : IsCoreArithmeticEqPred802 := by
  intro hC h_eq_hyp_8192 h_step_hyp_20206 hT hL hU g
  have h_step_hyp_13392 : ∀ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, CoreArithmeticNs1756 δ →
      ∀ τ, Siegel τ → ∀ s, IsMatrixPropPred14 δ τ s →
        s ^ 2 = matrixDetZmodDef δ * (matrixMatrixDef_60 δ τ).det := by
    intro δ hδ τ hτ s hs
    obtain ⟨mvpoly_poly_submodule_exists_lem_6, h2⟩ := matrix_linear_mem_of_matrix_lem_16 hδ
    obtain ⟨c, hc⟩ := hC g δ mvpoly_poly_submodule_exists_lem_6 h2
    obtain ⟨τ₀, h_step_hyp_15398, s₀, hs₀, core_arithmetic_eq_lem_15176⟩ := det_eq_of_matrix_lem_98 hT hL hU hδ
    have h_matrix_det_eq_zero_hyp : (matrixMatrixDef_60 δ τ₀).det ≠ 0 :=
      (matrix_linear_eq_lem_14128 g δ mvpoly_poly_submodule_exists_lem_6 τ₀ h_step_hyp_15398).1.ne_zero
    have hc0 : c = matrixDetZmodDef δ := by
      have h := hc τ₀ h_step_hyp_15398 s₀ hs₀
      rw [core_arithmetic_eq_lem_15176] at h
      exact (mul_right_cancel₀ h_matrix_det_eq_zero_hyp h).symm
    rw [hc τ hτ s hs, hc0]
  have key : ∀ δ ∈ Submonoid.closure {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ |
      CoreArithmeticNs1756 δ}, δ ∈ symplecticGroup (Fin g) ℤ ∧ CoreArithmeticNs3394 2 δ ∧
        ∀ τ, Siegel τ → ∀ s, IsMatrixPropPred14 δ τ s →
          s ^ 2 = matrixDetZmodDef δ * (matrixMatrixDef_60 δ τ).det := by
    intro δ hδ
    induction hδ using Submonoid.closure_induction_left with
    | one =>
      have h1 : CoreArithmeticNs1756 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
        Or.inl ⟨0, Matrix.isSymm_zero, by simp [fromBlocks_one]⟩
      exact ⟨(matrix_linear_mem_of_matrix_lem_16 h1).1, (matrix_linear_mem_of_matrix_lem_16 h1).2, h_step_hyp_13392 1 h1⟩
    | mul_left x hx y hy ih =>
      obtain ⟨h_step_hyp_10008, hy2, h_step_hyp_55972⟩ := ih
      obtain ⟨h_step_hyp_29854, hx2⟩ := matrix_linear_mem_of_matrix_lem_16 hx
      have hxy : x * y ∈ symplecticGroup (Fin g) ℤ := mul_mem h_step_hyp_29854 h_step_hyp_10008
      have hxy2 : CoreArithmeticNs3394 2 (x * y) := matrix_linear_prop_of_matrix_lem_70 hx2 hy2
      refine ⟨hxy, hxy2, fun τ hτ s hs => ?_⟩
      obtain ⟨h_eq_hyp_5396, h_eq_hyp_3946, -⟩ := matrix_linear_eq_lem_14128 g y h_step_hyp_10008 τ hτ
      have h_step_hyp_306 : IsUnit (matrixMatrixDef_60 y τ).det := h_eq_hyp_5396
      have hyS : Siegel (matrixMatrixDef_20 y τ) := h_eq_hyp_3946
      obtain ⟨s₂, -, hs₂⟩ := core_arithmetic_ne_zero_of_matrix_lem_8 h_step_hyp_10008 hy2 hτ
      obtain ⟨s₁, -, hs₁⟩ := core_arithmetic_ne_zero_of_matrix_lem_8 h_step_hyp_29854 hx2 hyS
      have h12 := h_eq_hyp_8192 g x y h_step_hyp_29854 h_step_hyp_10008 τ hτ s₁ s₂ hs₁ hs₂
      obtain ⟨c, hc⟩ := hC g (x * y) hxy hxy2
      have hss : s ^ 2 = (s₁ * s₂) ^ 2 := by rw [hc τ hτ s hs, hc τ hτ _ h12]
      rw [hss, mul_pow, h_step_hyp_13392 x hx _ hyS s₁ hs₁, h_step_hyp_55972 τ hτ s₂ hs₂, matrix_linear_eq_of_matrix_det_lem_90 x y τ h_step_hyp_306,
        det_mul, matrix_linear_eq_of_matrix_lem_1356 hx2 hy2]
      ring
  intro γ hγ h4
  have h2 : CoreArithmeticNs3394 2 γ := matrix_linear_prop_of_matrix_lem_162 (by norm_num) h4
  obtain ⟨-, -, hQ⟩ := key γ (h_step_hyp_20206 g γ hγ h2)
  have hτ := matrix_eq_lem_2674 g
  obtain ⟨s, -, hs⟩ := core_arithmetic_ne_zero_of_matrix_lem_8 hγ h2 hτ
  refine ⟨_, hτ, s, hs, ?_⟩
  rw [hQ _ hτ s hs, matrix_linear_eq_of_matrix_lem_66 h4, one_mul]

end Arithmetic2.AbelianHeights
