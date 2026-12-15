import Mathlib
import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10
import Proofs.MatrixLinear.RCardLeMatrix

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix

theorem matrix_eq_lem_1308 {j : ℕ} (T : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosSemidef) :
    ∃ F : Matrix (Fin j) (Fin j) ℝ, Fᵀ * F = T := by
  classical
  have hspec := hT.1.spectral_theorem
  set U : Matrix (Fin j) (Fin j) ℝ := (hT.1.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  set Dg : Matrix (Fin j) (Fin j) ℝ := diagonal (fun i => √(hT.1.eigenvalues i)) with h_eq_hyp_986
  have hst : (star U)ᵀ = U := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  have h_eq_hyp_594 : Dg * Dg = diagonal (RCLike.ofReal ∘ hT.1.eigenvalues) := by
    rw [h_eq_hyp_986, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Real.mul_self_sqrt (hT.eigenvalues_nonneg i)]
  refine ⟨Dg * star U, ?_⟩
  conv_rhs => rw [hspec]
  rw [Unitary.conjStarAlgAut_apply, transpose_mul, hst, h_eq_hyp_986, diagonal_transpose, ← h_eq_hyp_986]
  rw [← h_eq_hyp_594]
  simp only [Matrix.mul_assoc]
  rfl

theorem det_eq_zero_of_matrix_lem_8 {j : ℕ} (W : Matrix (Fin j) (Fin j) ℝ) (hW : W.PosSemidef) :
    1 ≤ (1 + W).det ∧ ((1 + W).det ≤ 1 → W = 0) := by
  classical
  have hH : (1 + W).IsHermitian := (PosSemidef.one.add hW).isHermitian
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix (Fin j) (Fin j) ℝ := (hH.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  have h_step_hyp_31472 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set L : Fin j → ℝ := hH.eigenvalues with hL
  have hD : star U * (1 + W) * U = diagonal (RCLike.ofReal ∘ L) := by
    rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [h_step_hyp_31472, Matrix.mul_one, ← Matrix.mul_assoc, h_step_hyp_31472, Matrix.one_mul]
  have h_step_hyp_6494 : star U * W * U = diagonal (RCLike.ofReal ∘ L) - 1 := by
    rw [← hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h_step_hyp_31472]
    abel
  have h_step_hyp_50324 : (diagonal (RCLike.ofReal ∘ L) - 1 : Matrix (Fin j) (Fin j) ℝ).PosSemidef := by
    rw [← h_step_hyp_6494]
    have h1 := hW.conjTranspose_mul_mul_same U
    rwa [conjTranspose_eq_transpose_of_trivial, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose] at h1
  have h_le_hyp_3908 : ∀ i, 1 ≤ L i := fun i => by
    have h1 := h_step_hyp_50324.diag_nonneg (i := i)
    simp [diagonal, one_apply] at h1
    linarith
  have diff_det_eq_of_matrix_lem_6 : (1 + W).det = ∏ i, L i := by
    rw [hH.det_eq_prod_eigenvalues]
    simp [hL]
  constructor
  · rw [diff_det_eq_of_matrix_lem_6]
    calc (1 : ℝ) = ∏ _i : Fin j, (1 : ℝ) := by simp
      _ ≤ ∏ i, L i := by
        first
        | exact Finset.prod_le_prod₀ (fun i _ => zero_le_one) (fun i _ => h_le_hyp_3908 i)
        | (gcongr with i _; exact h_le_hyp_3908 i)
  · intro hle
    rw [diff_det_eq_of_matrix_lem_6] at hle
    have core_arithmetic_eq_lem_7230 : ∀ i, L i = 1 := by
      intro i
      have h1 : L i * ∏ k ∈ Finset.univ.erase i, L k = ∏ k, L k := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
      have h2 : (1 : ℝ) ≤ ∏ k ∈ Finset.univ.erase i, L k := by
        calc (1 : ℝ) = ∏ _k ∈ Finset.univ.erase i, (1 : ℝ) := by simp
          _ ≤ ∏ k ∈ Finset.univ.erase i, L k := by
            first
            | exact Finset.prod_le_prod₀ (fun k _ => zero_le_one) (fun k _ => h_le_hyp_3908 k)
            | (gcongr with k _; exact h_le_hyp_3908 k)
      have h3 := h_le_hyp_3908 i
      nlinarith
    have hdiag : diagonal (RCLike.ofReal ∘ L) = (1 : Matrix (Fin j) (Fin j) ℝ) := by
      rw [← diagonal_one]
      congr 1
      funext i
      simp [core_arithmetic_eq_lem_7230 i]
    have h0 : star U * W * U = 0 := by rw [h_step_hyp_6494, hdiag, sub_self]
    calc W = U * (star U * W * U) * star U := by
          simp only [Matrix.mul_assoc]
          rw [hUU', Matrix.mul_one, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

theorem det_eq_zero_of_matrix_lem_2 {j : ℕ} (T Z : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosDef) (IsConvexMeasureExistsPred82 : Z.PosSemidef) :
    T.det ≤ (T + Z).det ∧ ((T + Z).det ≤ T.det → Z = 0) := by
  classical
  obtain ⟨F, hF⟩ := matrix_eq_lem_1308 T hT.posSemidef
  have h_lt_hyp_1728 : 0 < T.det := hT.det_pos
  have h_det_ne_zero_hyp_62 : F.det ≠ 0 := by
    intro h
    have h1 : T.det = 0 := by rw [← hF, det_mul, det_transpose, h, mul_zero]
    linarith
  have h_mem_hyp_2596 : IsUnit F.det := isUnit_iff_ne_zero.2 h_det_ne_zero_hyp_62
  have hW : ((F⁻¹)ᵀ * Z * F⁻¹).PosSemidef := by
    have h1 := IsConvexMeasureExistsPred82.conjTranspose_mul_mul_same F⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hZ' : Z = Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [show Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F = (Fᵀ * (F⁻¹)ᵀ) * Z * (F⁻¹ * F) by simp only [Matrix.mul_assoc]]
    rw [← transpose_mul, Matrix.nonsing_inv_mul _ h_mem_hyp_2596, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have h_le_hyp_10418 : T + Z = Fᵀ * (1 + (F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hF, ← hZ']
  have diff_det_eq_of_matrix_lem_6 : (T + Z).det = T.det * (1 + (F⁻¹)ᵀ * Z * F⁻¹).det := by
    rw [h_le_hyp_10418, det_mul, det_mul, ← hF, det_mul, det_transpose]
    ring
  obtain ⟨h1, h2⟩ := det_eq_zero_of_matrix_lem_8 _ hW
  constructor
  · rw [diff_det_eq_of_matrix_lem_6]
    nlinarith
  · intro hle
    rw [diff_det_eq_of_matrix_lem_6] at hle
    have h3 : (1 + (F⁻¹)ᵀ * Z * F⁻¹).det ≤ 1 := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      nlinarith
    rw [hZ', h2 h3, Matrix.mul_zero, Matrix.zero_mul]


theorem det_le_of_matrix_lem_34 {j : ℕ} {A C : Matrix (Fin j) (Fin j) ℝ} (hA : A.PosDef) (h : (C - A).PosSemidef) :
    A.det ≤ C.det := by
  have h1 := (det_eq_zero_of_matrix_lem_2 A (C - A) hA h).1
  rwa [add_sub_cancel] at h1

theorem matrix_linear_prop_lem_1210 {n : ℕ} {c c' : ℝ} (hc' : 0 ≤ c') (hcc : c' ≤ c) {M : CoreArithmeticNs1920 n ℝ} {χ : Fin n → ℝ}
    (h : MatrixLinearNs2372.ConvexMeasureNs1494 c M χ) : MatrixLinearNs2372.ConvexMeasureNs1494 c' M χ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun i j => le_trans (mul_le_mul_of_nonneg_right hcc (abs_nonneg _)) (h3 i j), fun m => ?_⟩
  have hs : 0 ≤ ∑ i, χ i * m i ^ 2 := Finset.sum_nonneg (fun i _ => mul_nonneg (h2 i).le (sq_nonneg _))
  exact le_trans (mul_le_mul_of_nonneg_right hcc hs) (h4 m)

theorem sum_eq_lem_332 {n : ℕ} (χ : Fin n → ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (diagonal χ *ᵥ x) = ∑ i, χ i * x i ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl (fun i _ => by ring)

theorem matrix_linear_prop_lem_2080 {n : ℕ} {c : ℝ} {M : CoreArithmeticNs1920 n ℝ} {χ : Fin n → ℝ} (h : MatrixLinearNs2372.ConvexMeasureNs1494 c M χ) :
    (M - c • diagonal χ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · have hs : Mᵀ = M := h.1
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, diagonal_transpose, hs]
  · have h4 := h.2.2.2 x
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, sum_eq_lem_332, smul_eq_mul]
    linarith

theorem matrix_linear_prop_lem_2312 {n : ℕ} {c : ℝ} (hc : 0 < c) {M : CoreArithmeticNs1920 n ℝ} {χ : Fin n → ℝ} (h : MatrixLinearNs2372.ConvexMeasureNs1494 c M χ) {j : ℕ}
    (hj : j ≤ n) :
    (((j : ℝ) / c) • diagonal (χ ∘ Fin.castLE hj) - M.submatrix (Fin.castLE hj) (Fin.castLE hj)).PosSemidef := by
  have hs : Mᵀ = M := h.1
  have hsym : ∀ a b, M a b = M b a := fun a b => by rw [← transpose_apply M b a, hs]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, diagonal_transpose]
    congr 1
    ext a b
    simp [hsym]
  · rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, sum_eq_lem_332, smul_eq_mul]
    have key : ∀ a b : Fin j, x a * (M (Fin.castLE hj a) (Fin.castLE hj b) * x b) ≤
        (χ (Fin.castLE hj a) * x a ^ 2 + χ (Fin.castLE hj b) * x b ^ 2) / (2 * c) := by
      intro a b
      have e1 := h.2.2.1 (Fin.castLE hj a) (Fin.castLE hj b)
      have e2 := h.2.2.1 (Fin.castLE hj b) (Fin.castLE hj a)
      rw [hsym (Fin.castLE hj b)] at e2
      set m := M (Fin.castLE hj a) (Fin.castLE hj b)
      have h1 : x a * (m * x b) ≤ |m| * ((x a ^ 2 + x b ^ 2) / 2) := by
        have h2 : x a * (m * x b) ≤ |m| * |x a * x b| := by
          calc x a * (m * x b) = m * (x a * x b) := by ring
            _ ≤ |m * (x a * x b)| := le_abs_self _
            _ = |m| * |x a * x b| := abs_mul _ _
        have h3 : |x a * x b| ≤ (x a ^ 2 + x b ^ 2) / 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|x a| - |x b|), sq_abs (x a), sq_abs (x b)]
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
      have h4 : |m| * ((x a ^ 2 + x b ^ 2) / 2) ≤ (χ (Fin.castLE hj a) * x a ^ 2 + χ (Fin.castLE hj b) * x b ^ 2) / (2 * c) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (x a), sq_nonneg (x b), mul_le_mul_of_nonneg_right e1 (sq_nonneg (x a)),
          mul_le_mul_of_nonneg_right e2 (sq_nonneg (x b))]
      exact h1.trans h4
    have hsum : x ⬝ᵥ (M.submatrix (Fin.castLE hj) (Fin.castLE hj) *ᵥ x) ≤
        ∑ a : Fin j, ∑ b : Fin j, (χ (Fin.castLE hj a) * x a ^ 2 + χ (Fin.castLE hj b) * x b ^ 2) / (2 * c) := by
      simp only [dotProduct, mulVec, submatrix_apply, Finset.mul_sum]
      exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => key a b))
    have zmodDef_48 : ∑ a : Fin j, ∑ b : Fin j, (χ (Fin.castLE hj a) * x a ^ 2 + χ (Fin.castLE hj b) * x b ^ 2) / (2 * c) =
        (j : ℝ) / c * ∑ i, (χ ∘ Fin.castLE hj) i * x i ^ 2 := by
      simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Function.comp]
      simp only [← Finset.mul_sum, ← Finset.sum_div]
      field_simp
      ring
    linarith

theorem matrix_linear_le_lem_972 {j n : ℕ} {s : Fin j → Fin n} (hs : StrictMono s) (k : Fin j) : (k : ℕ) ≤ s k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have h1 : s ⟨m, by omega⟩ < s ⟨m + 1, hk⟩ := hs (by simp [Fin.lt_def])
    have h2 := ih (by omega)
    rw [Fin.lt_def] at h1
    simp only at h2 ⊢
    omega

theorem prod_le_of_mono_lem_4 {j n : ℕ} (hj : j ≤ n) {χ : Fin n → ℝ} (hχ : Monotone χ) (hpos : ∀ i, 0 < χ i)
    {s : Fin j → Fin n} (hs : StrictMono s) : ∏ k, χ (Fin.castLE hj k) ≤ ∏ k, χ (s k) := by
  refine Finset.prod_le_prod₀ (fun k _ => (hpos _).le) (fun k _ => hχ (Fin.le_def.2 ?_))
  simpa [Fin.coe_castLE] using matrix_linear_le_lem_972 hs k

theorem matrix_linear_le_lem_2132 {j n : ℕ} {s : Fin j → Fin n} (hs : StrictMono s) :
    ∀ (d a : ℕ) (ha : a + d < j), (s ⟨a, by omega⟩ : ℕ) + d ≤ s ⟨a + d, ha⟩ := by
  intro d
  induction d with
  | zero => intro a ha; simp
  | succ d ih =>
    intro a ha
    have h1 := ih a (by omega)
    have h2 : s ⟨a + d, by omega⟩ < s ⟨a + (d + 1), ha⟩ := hs (by rw [Fin.lt_def]; simp only; omega)
    rw [Fin.lt_def] at h2
    omega

theorem prod_le_of_mono_lem_6 {j n : ℕ} (hj : j ≤ n) {χ : Fin n → ℝ} (hχ : Monotone χ) (hpos : ∀ i, 0 < χ i)
    {s : Fin j → Fin n} (hs : StrictMono s) (coeff_ne_zero_of_val_lem : s ≠ Fin.castLE hj) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → g * χ i ≤ χ i') :
    g * ∏ k, χ (Fin.castLE hj k) ≤ ∏ k, χ (s k) := by
  classical
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      exact absurd (funext (fun k => k.elim0)) coeff_ne_zero_of_val_lem
    · exact h
  set last : Fin j := ⟨j - 1, by omega⟩ with h_step_hyp_25042
  have hlast : j ≤ (s last : ℕ) := by
    by_contra hc
    push_neg at hc
    apply coeff_ne_zero_of_val_lem
    funext k
    apply Fin.ext
    simp only [Fin.coe_castLE]
    have h1 := matrix_linear_le_lem_972 hs k
    have h2 := matrix_linear_le_lem_2132 hs (j - 1 - k) k (by omega)
    have h3 : (⟨(k : ℕ) + (j - 1 - k), by omega⟩ : Fin j) = last := by
      apply Fin.ext; simp only [h_step_hyp_25042]; omega
    have h4 : (⟨(k : ℕ), by omega⟩ : Fin j) = k := rfl
    rw [h3, h4] at h2
    omega
  have hP1 : ∏ k ∈ Finset.univ.erase last, χ (Fin.castLE hj k) ≤ ∏ k ∈ Finset.univ.erase last, χ (s k) :=
    Finset.prod_le_prod₀ (fun k _ => (hpos _).le)
      (fun k _ => hχ (Fin.le_def.2 (by simpa [Fin.coe_castLE] using matrix_linear_le_lem_972 hs k)))
  have hg1 : g * χ (Fin.castLE hj last) ≤ χ (s last) :=
    hg _ _ (by simp only [h_step_hyp_25042, Fin.coe_castLE]; omega) hlast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ last), ← Finset.mul_prod_erase _ (fun k => χ (s k))
    (Finset.mem_univ last), ← mul_assoc]
  exact mul_le_mul hg1 hP1 (Finset.prod_nonneg (fun k _ => (hpos _).le)) (hpos _).le

theorem det_ne_zero_of_matrix_lem_12 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (τ : Fin j → Fin n) (hτ : Function.Injective τ)
    (hd : (B.submatrix τ id).det ≠ 0) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ Set.range s = Set.range τ ∧ (B.submatrix s id).det ≠ 0 := by
  refine ⟨τ ∘ Tuple.sort τ, ?_, ?_, ?_⟩
  · exact (Tuple.monotone_sort τ).strictMono_of_injective (hτ.comp (Tuple.sort τ).injective)
  · exact (Tuple.sort τ).surjective.range_comp τ
  · have h1 : B.submatrix (τ ∘ Tuple.sort τ) id = (B.submatrix τ id).submatrix (Tuple.sort τ) id := by
      ext a b; rfl
    rw [h1, det_permute]
    exact mul_ne_zero (Units.ne_zero _) hd

theorem det_ne_zero_of_matrix_inj_lem_2 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ)
    (hB : Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ (B.submatrix s id).det ≠ 0 := by
  classical
  set CoreArithmeticNs3758 := B.map (Int.cast : ℤ → ℝ) with h_subset_hyp_210
  have hrank : CoreArithmeticNs3758.rank = j := by
    have h1 := LinearMap.finrank_range_add_finrank_ker CoreArithmeticNs3758.mulVecLin
    have hk : LinearMap.ker CoreArithmeticNs3758.mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 hB
    rw [hk, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
    exact h1
  have h_mem_hyp_2074 : Submodule.span ℝ (Set.range CoreArithmeticNs3758.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨b, h_step_hyp_51856, h_eq_hyp_8328, h_eq_hyp_1432⟩ := exists_linearIndependent ℝ (Set.range CoreArithmeticNs3758.row)
  rw [h_mem_hyp_2074] at h_eq_hyp_8328
  have bas := Module.Basis.mk h_eq_hyp_1432 (by rw [Subtype.range_coe, h_eq_hyp_8328])
  have hfin : b.Finite := (Set.finite_range _).subset h_step_hyp_51856
  haveI : Fintype b := hfin.fintype
  have hcard : Fintype.card b = j := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fin_fun]
  let e : Fin j ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ k : Fin j, ∃ i, CoreArithmeticNs3758 i = (e k).1 := fun k => h_step_hyp_51856 (e k).2
  choose τ hτ using hex
  have h_inj_hyp_208 : Function.Injective τ := by
    intro a a' h
    apply e.injective
    apply Subtype.ext
    rw [← hτ a, ← hτ a', h]
  have hli : LinearIndependent ℝ (CoreArithmeticNs3758.submatrix τ id).row := by
    have h1 : (CoreArithmeticNs3758.submatrix τ id).row = (fun v : b => (v : Fin j → ℝ)) ∘ e := by
      funext k
      simp only [Function.comp]
      rw [← hτ k]
      rfl
    rw [h1]
    exact h_eq_hyp_1432.comp e e.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have h_matrix_det_ne_zero_hyp_12 : (CoreArithmeticNs3758.submatrix τ id).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  have diff_det_eq_of_matrix_lem_6 : (B.submatrix τ id).det ≠ 0 := by
    intro h0
    apply h_matrix_det_ne_zero_hyp_12
    have h2 : ((B.submatrix τ id).det : ℝ) = (CoreArithmeticNs3758.submatrix τ id).det := by
      rw [h_subset_hyp_210]
      exact RingHom.map_det (Int.castRingHom ℝ) _
    rw [← h2, h0, Int.cast_zero]
  obtain ⟨s, hs, -, artin_galois_eq_lem_3870⟩ := det_ne_zero_of_matrix_lem_12 B τ h_inj_hyp_208 diff_det_eq_of_matrix_lem_6
  exact ⟨s, hs, artin_galois_eq_lem_3870⟩

theorem det_prod_le_of_matrix_lem_14 {n j : ℕ} (χ : Fin n → ℝ) (hpos : ∀ i, 0 < χ i) (B : Matrix (Fin n) (Fin j) ℤ)
    (s : Fin j → Fin n) (hs : Function.Injective s) (diff_det_eq_of_matrix_lem_6 : (B.submatrix s id).det ≠ 0) :
    ∏ k, χ (s k) ≤ ((B.map (Int.cast : ℤ → ℝ))ᵀ * diagonal χ * B.map Int.cast).det := by
  classical
  set CoreArithmeticNs3758 := B.map (Int.cast : ℤ → ℝ) with h_subset_hyp_210
  set ComplexAnalyticNs18 := CoreArithmeticNs3758.submatrix s id with hBs
  have h_det_hyp_48 : ComplexAnalyticNs18.det = ((B.submatrix s id).det : ℝ) := by
    rw [hBs, h_subset_hyp_210]
    exact (RingHom.map_det (Int.castRingHom ℝ) _).symm
  have h_det_ne_zero_hyp_32 : ComplexAnalyticNs18.det ≠ 0 := by rw [h_det_hyp_48]; exact_mod_cast diff_det_eq_of_matrix_lem_6
  have hsq : (1 : ℝ) ≤ ComplexAnalyticNs18.det ^ 2 := by
    rw [h_det_hyp_48]
    have h1 : (1 : ℤ) ≤ |(B.submatrix s id).det| := Int.one_le_abs diff_det_eq_of_matrix_lem_6
    have h2 : (1 : ℝ) ≤ |((B.submatrix s id).det : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs ((B.submatrix s id).det : ℝ), abs_nonneg ((B.submatrix s id).det : ℝ)]
  set w : Fin n → ℝ := fun i => if i ∈ Finset.univ.image s then χ i else 0 with hw
  have h1 : CoreArithmeticNs3758ᵀ * diagonal w * CoreArithmeticNs3758 = ComplexAnalyticNs18ᵀ * diagonal (χ ∘ s) * ComplexAnalyticNs18 := by
    ext a b
    rw [mul_apply, mul_apply]
    simp only [mul_diagonal, transpose_apply, hBs, submatrix_apply, id, Function.comp]
    calc ∑ i, CoreArithmeticNs3758 i a * w i * CoreArithmeticNs3758 i b = ∑ i, (if i ∈ Finset.univ.image s then CoreArithmeticNs3758 i a * χ i * CoreArithmeticNs3758 i b else 0) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hi : i ∈ Finset.univ.image s <;> simp only [hw, hi, if_true, if_false] <;> ring
      _ = ∑ i ∈ Finset.univ.image s, CoreArithmeticNs3758 i a * χ i * CoreArithmeticNs3758 i b := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ k, CoreArithmeticNs3758 (s k) a * χ (s k) * CoreArithmeticNs3758 (s k) b := Finset.sum_image (fun x _ y _ h => hs h)
  have hsplit : CoreArithmeticNs3758ᵀ * diagonal χ * CoreArithmeticNs3758 = ComplexAnalyticNs18ᵀ * diagonal (χ ∘ s) * ComplexAnalyticNs18 + CoreArithmeticNs3758ᵀ * diagonal (χ - w) * CoreArithmeticNs3758 := by
    rw [← h1, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    congr 3
    funext i
    simp
  have h_step_hyp_50324 : (CoreArithmeticNs3758ᵀ * diagonal (χ - w) * CoreArithmeticNs3758).PosSemidef := by
    have hd : (diagonal (χ - w)).PosSemidef := by
      refine PosSemidef.diagonal (fun i => ?_)
      simp only [Pi.sub_apply, hw, Pi.zero_apply]
      split_ifs <;> linarith [hpos i]
    have h2 := hd.conjTranspose_mul_mul_same CoreArithmeticNs3758
    rwa [conjTranspose_eq_transpose_of_trivial] at h2
  have hA : (ComplexAnalyticNs18ᵀ * diagonal (χ ∘ s) * ComplexAnalyticNs18).PosDef := by
    have hd : (diagonal (χ ∘ s)).PosDef := Matrix.posDef_diagonal_iff.2 (fun i => hpos _)
    have hinj : Function.Injective ComplexAnalyticNs18.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h_det_ne_zero_hyp_32))
    have h2 := hd.conjTranspose_mul_mul_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial] at h2
  have hmono := det_le_of_matrix_lem_34 (C := CoreArithmeticNs3758ᵀ * diagonal χ * CoreArithmeticNs3758) hA (by rw [hsplit, add_sub_cancel_left]; exact h_step_hyp_50324)
  have h_det_ne_zero_hyp_20 : (ComplexAnalyticNs18ᵀ * diagonal (χ ∘ s) * ComplexAnalyticNs18).det = ComplexAnalyticNs18.det ^ 2 * ∏ k, χ (s k) := by
    rw [det_mul, det_mul, det_transpose, det_diagonal]
    simp only [Function.comp]
    ring
  have mvpoly_poly_tot_deg_le_lem_206 : 0 ≤ ∏ k, χ (s k) := Finset.prod_nonneg (fun k _ => (hpos _).le)
  calc ∏ k, χ (s k) ≤ ComplexAnalyticNs18.det ^ 2 * ∏ k, χ (s k) := le_mul_of_one_le_left mvpoly_poly_tot_deg_le_lem_206 hsq
    _ = _ := h_det_ne_zero_hyp_20.symm
    _ ≤ _ := hmono

theorem det_ne_zero_of_matrix_lem_28 {n j : ℕ} (hj : j ≤ n) (B : Matrix (Fin n) (Fin j) ℤ)
    (hK : (B.submatrix (Fin.castLE hj) id).det ≠ 0) (r : Fin n) (hr : j ≤ (r : ℕ)) (artin_galois_le_lem_3434 : B r ≠ 0) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ s ≠ Fin.castLE hj ∧ (B.submatrix s id).det ≠ 0 := by
  classical
  set K : Matrix (Fin j) (Fin j) ℝ := (B.submatrix (Fin.castLE hj) id).map (Int.cast : ℤ → ℝ) with h_step_hyp_26958
  have h_det_ne_zero_hyp_10 : K.det ≠ 0 := by
    have h1 : K.det = ((B.submatrix (Fin.castLE hj) id).det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) _).symm
    rw [h1]
    exact_mod_cast hK
  have hKu : IsUnit K.det := isUnit_iff_ne_zero.2 h_det_ne_zero_hyp_10
  set ℓ : Fin j → ℝ := fun b => (B r b : ℝ) with h_step_hyp_52982
  set lam : Fin j → ℝ := ℓ ᵥ* K⁻¹ with h_step_hyp_52304
  have hℓ : lam ᵥ* K = ℓ := by rw [h_step_hyp_52304, vecMul_vecMul, nonsing_inv_mul _ hKu, vecMul_one]
  have val_fld_4140 : lam ≠ 0 := by
    intro h0
    apply artin_galois_le_lem_3434
    funext b
    have h1 := congrFun hℓ b
    rw [h0, zero_vecMul] at h1
    have h2 : ((B r b : ℤ) : ℝ) = 0 := h1.symm
    exact_mod_cast h2
  obtain ⟨k, hk⟩ : ∃ k, lam k ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact val_fld_4140 (funext hc)
  set τ : Fin j → Fin n := Function.update (Fin.castLE hj) k r with h_step_hyp_22742
  have h_step_hyp_13516 : ∀ i : Fin j, Fin.castLE hj i ≠ r := fun i h => by
    have h1 := i.2
    rw [← h, Fin.coe_castLE] at hr
    omega
  have h_inj_hyp_208 : Function.Injective τ := by
    intro a b hab
    by_cases ha : a = k <;> by_cases hb : b = k
    · rw [ha, hb]
    · rw [h_step_hyp_22742, ha, Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (h_step_hyp_13516 b)
    · rw [h_step_hyp_22742, hb, Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (h_step_hyp_13516 a)
    · rw [h_step_hyp_22742, Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact Fin.castLE_injective hj hab
  have hsub : (B.submatrix τ id).map (Int.cast : ℤ → ℝ) = K.updateRow k ℓ := by
    ext a b
    by_cases ha : a = k
    · subst ha
      simp [h_step_hyp_22742, h_step_hyp_52982, updateRow_self]
    · simp [h_step_hyp_22742, h_step_hyp_26958, ha, updateRow_ne ha]
  have diff_det_eq_of_matrix_lem_6 : (K.updateRow k ℓ).det = lam k * K.det := by
    have h1 : ℓ = ∑ i, lam i • K i := by
      funext b
      rw [← hℓ]
      simp [vecMul, dotProduct, Finset.sum_apply]
    rw [h1, det_updateRow_sum, smul_eq_mul]
  have h_matrix_det_ne_zero_hyp : (B.submatrix τ id).det ≠ 0 := by
    have h1 : ((B.submatrix τ id).det : ℝ) = (K.updateRow k ℓ).det := by
      rw [← hsub]
      exact RingHom.map_det (Int.castRingHom ℝ) _
    intro h0
    rw [h0, Int.cast_zero, diff_det_eq_of_matrix_lem_6] at h1
    exact mul_ne_zero hk h_det_ne_zero_hyp_10 h1.symm
  obtain ⟨s, hs, hrange, artin_galois_eq_lem_3870⟩ := det_ne_zero_of_matrix_lem_12 B τ h_inj_hyp_208 h_matrix_det_ne_zero_hyp
  refine ⟨s, hs, fun h => ?_, artin_galois_eq_lem_3870⟩
  have h1 : r ∈ Set.range s := by
    rw [hrange]
    exact ⟨k, by simp [h_step_hyp_22742]⟩
  obtain ⟨i, hi⟩ := h1
  rw [h] at hi
  exact h_step_hyp_13516 i hi

theorem matrix_linear_eq_zero_of_matrix_lem_76 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (hB : B.rank = j) :
    ∀ v : Fin j → ℤ, B *ᵥ v = 0 → v = 0 := by
  have hli : LinearIndependent ℤ B.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, ← rank_eq_finrank_span_cols, hB]
  intro v core_arithmetic_eq_lem_15176
  have h1 := Fintype.linearIndependent_iff.1 hli v (by
    rw [← core_arithmetic_eq_lem_15176]
    funext a
    simp [mulVec, dotProduct, Finset.sum_apply, col, mul_comm])
  exact funext h1

theorem inj_prop_of_matrix_lem_8 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (hB : ∀ v : Fin j → ℤ, B *ᵥ v = 0 → v = 0) :
    Function.Injective (B.map (Int.cast : ℤ → ℚ)).mulVec := by
  classical
  intro q q' h_step_hyp_62604
  have hq : (B.map (Int.cast : ℤ → ℚ)) *ᵥ (q - q') = 0 := by rw [mulVec_sub, h_step_hyp_62604, sub_self]
  set p := q - q' with hp
  set d : ℕ := ∏ i, (p i).den with hd
  have core_arithmetic_exists_lem_828 : (d : ℚ) ≠ 0 := by
    rw [hd]; push_cast
    exact Finset.prod_ne_zero_iff.2 (fun i _ => by exact_mod_cast (p i).den_nz)
  set v : Fin j → ℤ := fun i => (p i).num * ∏ k ∈ Finset.univ.erase i, ((p k).den : ℤ) with core_arithmetic_eq_lem_15176
  have h_le_hyp_120 : ∀ i, (v i : ℚ) = p i * d := by
    intro i
    rw [core_arithmetic_eq_lem_15176, hd]
    push_cast
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, Rat.mul_den_eq_num]
  have h_step_hyp_31994 : B *ᵥ v = 0 := by
    funext a
    have h1 := congrFun hq a
    have h2 : ((B *ᵥ v) a : ℚ) = (B.map (Int.cast : ℤ → ℚ) *ᵥ p) a * d := by
      simp only [mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul, h_le_hyp_120, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [h1, Pi.zero_apply, zero_mul] at h2
    exact_mod_cast h2
  have h0 := hB v h_step_hyp_31994
  have hp0 : p = 0 := by
    funext i
    have h1 := h_le_hyp_120 i
    rw [h0, Pi.zero_apply, Int.cast_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right core_arithmetic_exists_lem_828
  exact sub_eq_zero.1 hp0

theorem det_ne_zero_of_matrix_inj_lem {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ)
    (hB : Function.Injective (B.map (Int.cast : ℤ → ℚ)).mulVec) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ (B.submatrix s id).det ≠ 0 := by
  classical
  set CoreArithmeticNs3758 := B.map (Int.cast : ℤ → ℚ) with h_subset_hyp_210
  have hrank : CoreArithmeticNs3758.rank = j := by
    have h1 := LinearMap.finrank_range_add_finrank_ker CoreArithmeticNs3758.mulVecLin
    have hk : LinearMap.ker CoreArithmeticNs3758.mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 hB
    rw [hk, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
    exact h1
  have h_mem_hyp_2074 : Submodule.span ℚ (Set.range CoreArithmeticNs3758.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨b, h_step_hyp_51856, h_eq_hyp_8328, h_eq_hyp_1432⟩ := exists_linearIndependent ℚ (Set.range CoreArithmeticNs3758.row)
  rw [h_mem_hyp_2074] at h_eq_hyp_8328
  have bas := Module.Basis.mk h_eq_hyp_1432 (by rw [Subtype.range_coe, h_eq_hyp_8328])
  have hfin : b.Finite := (Set.finite_range _).subset h_step_hyp_51856
  haveI : Fintype b := hfin.fintype
  have hcard : Fintype.card b = j := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fin_fun]
  let e : Fin j ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ k : Fin j, ∃ i, CoreArithmeticNs3758.row i = (e k).1 := fun k => h_step_hyp_51856 (e k).2
  choose τ hτ using hex
  have h_inj_hyp_208 : Function.Injective τ := by
    intro a a' h
    apply e.injective
    apply Subtype.ext
    rw [← hτ a, ← hτ a', h]
  have hli : LinearIndependent ℚ (CoreArithmeticNs3758.submatrix τ id).row := by
    have h1 : (CoreArithmeticNs3758.submatrix τ id).row = (fun v : b => (v : Fin j → ℚ)) ∘ e := by
      funext k
      simp only [Function.comp]
      rw [← hτ k]
      rfl
    rw [h1]
    exact h_eq_hyp_1432.comp e e.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have h_matrix_det_ne_zero_hyp_12 : (CoreArithmeticNs3758.submatrix τ id).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  have diff_det_eq_of_matrix_lem_6 : (B.submatrix τ id).det ≠ 0 := by
    intro h0
    apply h_matrix_det_ne_zero_hyp_12
    have h2 : ((B.submatrix τ id).det : ℚ) = (CoreArithmeticNs3758.submatrix τ id).det := by
      rw [h_subset_hyp_210]
      exact RingHom.map_det (Int.castRingHom ℚ) _
    rw [← h2, h0, Int.cast_zero]
  obtain ⟨s, hs, -, artin_galois_eq_lem_3870⟩ := det_ne_zero_of_matrix_lem_12 B τ h_inj_hyp_208 diff_det_eq_of_matrix_lem_6
  exact ⟨s, hs, artin_galois_eq_lem_3870⟩

theorem det_ne_zero_of_matrix_lem_22 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (hB : B.rank = j) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ (B.submatrix s id).det ≠ 0 :=
  det_ne_zero_of_matrix_inj_lem B (inj_prop_of_matrix_lem_8 B (matrix_linear_eq_zero_of_matrix_lem_76 B hB))

theorem inj_prop_of_matrix_det_lem_6 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (s : Fin j → Fin n) (hs : (B.submatrix s id).det ≠ 0) :
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec := by
  have hdr : ((B.map (Int.cast : ℤ → ℝ)).submatrix s id).det ≠ 0 := by
    have h1 : ((B.map (Int.cast : ℤ → ℝ)).submatrix s id).det = ((B.submatrix s id).det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) _).symm
    rw [h1]
    exact_mod_cast hs
  have hinj := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdr))
  intro v w hvw
  apply hinj
  funext k
  have h1 := congrFun hvw (s k)
  simpa [mulVec, dotProduct] using h1

theorem matrix_linear_le_of_matrix_inj_lem {n j : ℕ} {A C : CoreArithmeticNs1920 n ℝ} {T : ℝ} (hA : A.PosDef) (h_lt_hyp_1882 : (T • C - A).PosSemidef)
    (B : Matrix (Fin n) (Fin j) ℝ) (hB : Function.Injective B.mulVec) : tac_step_4 A B ≤ T ^ j * tac_step_4 C B := by
  unfold tac_step_4
  have h1 : (Bᵀ * A * B).PosDef := by
    have h0 := hA.conjTranspose_mul_mul_same hB
    rwa [conjTranspose_eq_transpose_of_trivial] at h0
  have h2 : (T • (Bᵀ * C * B) - Bᵀ * A * B).PosSemidef := by
    have h0 := h_lt_hyp_1882.conjTranspose_mul_mul_same B
    rw [conjTranspose_eq_transpose_of_trivial] at h0
    convert h0 using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h3 := det_le_of_matrix_lem_34 h1 h2
  rwa [det_smul, Fintype.card_fin] at h3

theorem det_prod_le_of_matrix_lem_8 {n j : ℕ} {c : ℝ} (hc : 0 < c) {M : CoreArithmeticNs1920 n ℝ} {χ : Fin n → ℝ} (hW : MatrixLinearNs2372.ConvexMeasureNs1494 c M χ)
    (B : Matrix (Fin n) (Fin j) ℤ) (s : Fin j → Fin n) (hs : Function.Injective s)
    (diff_det_eq_of_matrix_lem_6 : (B.submatrix s id).det ≠ 0) :
    c ^ j * ∏ k, χ (s k) ≤ ((B.map (Int.cast : ℤ → ℝ))ᵀ * M * B.map Int.cast).det := by
  set CoreArithmeticNs3758 := B.map (Int.cast : ℤ → ℝ) with h_subset_hyp_210
  have hinj := inj_prop_of_matrix_det_lem_6 B s diff_det_eq_of_matrix_lem_6
  have hD : (diagonal χ).PosDef := Matrix.posDef_diagonal_iff.2 hW.2.1
  have hA : (c • (CoreArithmeticNs3758ᵀ * diagonal χ * CoreArithmeticNs3758)).PosDef := by
    have h0 := hD.conjTranspose_mul_mul_same hinj
    rw [conjTranspose_eq_transpose_of_trivial] at h0
    exact h0.smul hc
  have hCA : (CoreArithmeticNs3758ᵀ * M * CoreArithmeticNs3758 - c • (CoreArithmeticNs3758ᵀ * diagonal χ * CoreArithmeticNs3758)).PosSemidef := by
    have h0 := (matrix_linear_prop_lem_2080 hW).conjTranspose_mul_mul_same CoreArithmeticNs3758
    rw [conjTranspose_eq_transpose_of_trivial] at h0
    convert h0 using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h1 := det_le_of_matrix_lem_34 hA hCA
  rw [det_smul, Fintype.card_fin] at h1
  have h2 := det_prod_le_of_matrix_lem_14 χ hW.2.1 B s hs diff_det_eq_of_matrix_lem_6
  calc c ^ j * ∏ k, χ (s k) ≤ c ^ j * (CoreArithmeticNs3758ᵀ * diagonal χ * CoreArithmeticNs3758).det :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := h1

theorem matrix_eq_lem_840 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : MatrixLinearNs2372.matrixMatrixDef_80 (A * B) = MatrixLinearNs2372.matrixMatrixDef_80 A * MatrixLinearNs2372.matrixMatrixDef_80 B := by
  unfold MatrixLinearNs2372.matrixMatrixDef_80
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem mono_exists_lem_2 {n : ℕ} {c : ℝ} (Q : CoreArithmeticNs1920 n ℝ) (P : matrixLinearDef_768 n) (χ : Fin n → ℝ)
    (h : MatrixLinearNs2372.ConvexMeasureNs1494 c ((MatrixLinearNs2372.matrixMatrixDef_80 P.1)ᵀ * Q * MatrixLinearNs2372.matrixMatrixDef_80 P.1) χ) :
    ∃ (P' : matrixLinearDef_768 n) (χ' : Fin n → ℝ), Monotone χ' ∧ MatrixLinearNs2372.ConvexMeasureNs1494 c ((MatrixLinearNs2372.matrixMatrixDef_80 P'.1)ᵀ * Q * MatrixLinearNs2372.matrixMatrixDef_80 P'.1) χ' := by
  classical
  set σ := Tuple.sort χ with hσ
  set U : matrixLinearDef_768 n := (Matrix.permMatrixHom (n := Fin n) (R := ℤ)).toHomUnits σ with hU
  refine ⟨P * U, χ ∘ σ, Tuple.monotone_sort χ, ?_⟩
  set M := (MatrixLinearNs2372.matrixMatrixDef_80 P.1)ᵀ * Q * MatrixLinearNs2372.matrixMatrixDef_80 P.1 with h_step_hyp_22732
  have h_step_hyp_28412 : MatrixLinearNs2372.matrixMatrixDef_80 U.1 = (σ⁻¹).permMatrix ℝ := by
    rw [hU]
    ext a b
    simp [MatrixLinearNs2372.matrixMatrixDef_80, MonoidHom.coe_toHomUnits, permMatrixHom_apply, PEquiv.toMatrix_apply]
  have hM : (MatrixLinearNs2372.matrixMatrixDef_80 (P * U).1)ᵀ * Q * MatrixLinearNs2372.matrixMatrixDef_80 (P * U).1 = M.submatrix σ σ := by
    rw [Units.val_mul, matrix_eq_lem_840, h_step_hyp_28412, transpose_mul, transpose_permMatrix, inv_inv]
    rw [show σ.permMatrix ℝ * (MatrixLinearNs2372.matrixMatrixDef_80 P.1)ᵀ * Q * (MatrixLinearNs2372.matrixMatrixDef_80 P.1 * (σ⁻¹).permMatrix ℝ) =
      σ.permMatrix ℝ * M * (σ⁻¹).permMatrix ℝ by rw [h_step_hyp_22732]; simp only [Matrix.mul_assoc]]
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext a b
    simp [Equiv.Perm.inv_def]
  rw [hM]
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.submatrix σ, fun i => h2 _, fun i k => h3 _ _, fun m => ?_⟩
  have h5 := h4 (m ∘ σ.symm)
  have e1 : ∑ i, (χ ∘ σ) i * m i ^ 2 = ∑ k, χ k * (m ∘ σ.symm) k ^ 2 := by
    rw [← Equiv.sum_comp σ (fun k => χ k * (m ∘ σ.symm) k ^ 2)]
    simp
  have e2 : m ⬝ᵥ (M.submatrix σ σ *ᵥ m) = (m ∘ σ.symm) ⬝ᵥ (M *ᵥ (m ∘ σ.symm)) := by
    simp only [dotProduct, mulVec, submatrix_apply, Function.comp]
    rw [← Equiv.sum_comp σ (fun k => m (σ.symm k) * ∑ x, M k x * m (σ.symm x))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Equiv.sum_comp σ (fun x => M (σ a) x * m (σ.symm x))]
    simp
  rw [e1, e2]
  exact h5

theorem matrix_linear_le_of_matrix_lem_76 {n j : ℕ} {A : CoreArithmeticNs1920 n ℝ} (hA : A.PosDef) (B : Matrix (Fin n) (Fin j) ℝ) : 0 ≤ tac_step_4 A B := by
  unfold tac_step_4
  have h0 := hA.posSemidef.conjTranspose_mul_mul_same B
  rw [conjTranspose_eq_transpose_of_trivial] at h0
  exact h0.det_nonneg

theorem matrix_eq_lem_1644 {n j : ℕ} (hj : j ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    A * (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Fin.castLE hj) = A.submatrix id (Fin.castLE hj) := by
  ext a b
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem det_eq_lem_234 {n j : ℕ} (P : matrixLinearDef_768 n) (hj : j ≤ n) : (P.1.submatrix id (Fin.castLE hj)).rank = j := by
  classical
  have h_val_hyp_196 : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).1 P.isUnit
  rw [← matrix_eq_lem_1644 hj, rank_mul_eq_right_of_isUnit_det _ _ h_val_hyp_196, rank_eq_finrank_span_cols]
  have hli : LinearIndependent ℤ ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Fin.castLE hj)).col := by
    have h1 : ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Fin.castLE hj)).col =
        (Pi.basisFun ℤ (Fin n)) ∘ Fin.castLE hj := by
      funext i a
      simp [col, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [h1]
    exact (Pi.basisFun ℤ (Fin n)).linearIndependent.comp _ (Fin.castLE_injective hj)
  have h2 := (linearIndependent_iff_card_eq_finrank_span.1 hli)
  rw [Fintype.card_fin] at h2
  exact h2.symm

theorem det_eq_of_matrix_lem_92 {n j : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin j) ℝ) :
    tac_step_4 A (R * X) = (Xᵀ * (Rᵀ * A * R) * X).det := by
  unfold tac_step_4
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem prod_le_of_mono_lem {n : ℕ} {c₀ c : ℝ} (hc₀ : 0 < c₀) (hc1 : 1 ≤ c)
    (H1 : ∀ j ≤ n, c₀⁻¹ ^ j ≤ c) (H2 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c)
    (MatrixLinearNs1458 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c₀ ^ j * c)
    (Q : CoreArithmeticNs1920 n ℝ) (hQ : Q.PosDef) (P : matrixLinearDef_768 n) (χ : Fin n → ℝ) (hmono : Monotone χ)
    (h_prod_eq_hyp_8 : MatrixLinearNs2372.ConvexMeasureNs1494 c₀ ((MatrixLinearNs2372.matrixMatrixDef_80 P.1)ᵀ * Q * MatrixLinearNs2372.matrixMatrixDef_80 P.1) χ) :
    ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * coreArithmeticDef_2634 Q j ∧
    coreArithmeticDef_2634 Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : CoreArithmeticNs1920 n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef →
      coreArithmeticDef_2634 Q' j ≤ T ^ j * coreArithmeticDef_2634 Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        coreArithmeticDef_2634 Q' j = tac_step_4 Q' ((MatrixLinearNs2372.matrixMatrixDef_80 P.1).submatrix id (Fin.castLE h))) := by
  classical
  intro j hj
  set R := MatrixLinearNs2372.matrixMatrixDef_80 P.1 with hR
  set M := Rᵀ * Q * R with hM
  have hpos : ∀ i, 0 < χ i := h_prod_eq_hyp_8.2.1
  have h_val_hyp_196 : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).1 P.isUnit
  have h_step_hyp_59672 : IsUnit (P⁻¹).1.det := (Matrix.isUnit_iff_isUnit_det _).1 (P⁻¹).isUnit
  have hsplit : ∀ B : Matrix (Fin n) (Fin j) ℤ, B = P.1 * ((P⁻¹).1 * B) := fun B => by
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have mvpoly_poly_coeff_eq_lem_106 : ∀ B : Matrix (Fin n) (Fin j) ℤ,
      B.map (Int.cast : ℤ → ℝ) = R * ((P⁻¹).1 * B).map Int.cast := fun B => by
    conv_lhs => rw [hsplit B]
    exact Matrix.map_mul (f := Int.castRingHom ℝ)
  have hgd : ∀ (A : CoreArithmeticNs1920 n ℝ) (B : Matrix (Fin n) (Fin j) ℤ), tac_step_4 A (B.map Int.cast) =
      ((((P⁻¹).1 * B).map (Int.cast : ℤ → ℝ))ᵀ * (Rᵀ * A * R) * ((P⁻¹).1 * B).map Int.cast).det := by
    intro A B
    rw [mvpoly_poly_coeff_eq_lem_106 B]
    exact det_eq_of_matrix_lem_92 A R _
  have hrank : ∀ B : Matrix (Fin n) (Fin j) ℤ, B.rank = j → ((P⁻¹).1 * B).rank = j := fun B hB => by
    rw [rank_mul_eq_right_of_isUnit_det _ _ h_step_hyp_59672, hB]
  have h_eq_hyp_580 : (P.1.submatrix id (Fin.castLE hj)).rank = j := det_eq_lem_234 P hj
  have h_eq_hyp_7542 : (P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ) = R.submatrix id (Fin.castLE hj) := rfl
  have h_step_hyp_18504 : ∀ A : CoreArithmeticNs1920 n ℝ, tac_step_4 A (R.submatrix id (Fin.castLE hj)) =
      ((Rᵀ * A * R).submatrix (Fin.castLE hj) (Fin.castLE hj)).det := by
    intro A
    unfold tac_step_4
    congr 1
  haveI coeff_ne_zero_of_val_lem : Nonempty {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j} := ⟨⟨_, h_eq_hyp_580⟩⟩
  have hbdd : ∀ A : CoreArithmeticNs1920 n ℝ, A.PosDef →
      BddBelow (Set.range fun B : {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j} => tac_step_4 A (B.1.map Int.cast)) :=
    fun A hA => ⟨0, by rintro _ ⟨B, rfl⟩; exact matrix_linear_le_of_matrix_lem_76 hA _⟩
  have h_inj_hyp_122 : ∀ B : Matrix (Fin n) (Fin j) ℤ, B.rank = j →
      Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec := fun B hB => by
    obtain ⟨s, -, hs⟩ := det_ne_zero_of_matrix_lem_22 B hB
    exact inj_prop_of_matrix_det_lem_6 B s hs
  have h_inj_hyp_150 : Function.Injective (R.submatrix id (Fin.castLE hj)).mulVec := by
    rw [← h_eq_hyp_7542]; exact h_inj_hyp_122 _ h_eq_hyp_580
  have h_step_hyp_18228 : IsUnit R.det := by
    have h1 : R.det = ((P.1.det : ℤ) : ℝ) := by
      rw [hR]
      exact (RingHom.map_det (Int.castRingHom ℝ) _).symm
    rw [h1]
    exact h_val_hyp_196.map (Int.castRingHom ℝ)
  have h_step_hyp_47946 : M.PosDef := by
    have h_inj_hyp_206 : Function.Injective R.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h_step_hyp_18228)
    have h0 := hQ.conjTranspose_mul_mul_same h_inj_hyp_206
    rwa [conjTranspose_eq_transpose_of_trivial] at h0
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ B : Matrix (Fin n) (Fin j) ℤ, B.rank = j →
      c₀ ^ j * ∏ k, χ (Fin.castLE hj k) ≤ tac_step_4 Q (B.map Int.cast) := fun B hB => by
    obtain ⟨s, hs, artin_galois_eq_lem_3870⟩ := det_ne_zero_of_matrix_lem_22 _ (hrank B hB)
    rw [hgd]
    calc c₀ ^ j * ∏ k, χ (Fin.castLE hj k) ≤ c₀ ^ j * ∏ k, χ (s k) :=
          mul_le_mul_of_nonneg_left (prod_le_of_mono_lem_4 hj hmono hpos hs) (by positivity)
      _ ≤ _ := det_prod_le_of_matrix_lem_8 hc₀ h_prod_eq_hyp_8 _ s hs.injective artin_galois_eq_lem_3870
  have mvpoly_poly_ideal_exists_lem_42 : tac_step_4 Q (R.submatrix id (Fin.castLE hj)) ≤ ((j : ℝ) / c₀) ^ j * ∏ k, χ (Fin.castLE hj k) := by
    rw [h_step_hyp_18504]
    have h_eq_hyp_7144 : (M.submatrix (Fin.castLE hj) (Fin.castLE hj)).PosDef := h_step_hyp_47946.submatrix (Fin.castLE_injective hj)
    have h1 := det_le_of_matrix_lem_34 h_eq_hyp_7144 (matrix_linear_prop_lem_2312 hc₀ h_prod_eq_hyp_8 hj)
    rw [det_smul, det_diagonal, Fintype.card_fin] at h1
    simpa [Function.comp] using h1
  have h_le_hyp_14710 : coreArithmeticDef_2634 Q j ≤ tac_step_4 Q (R.submatrix id (Fin.castLE hj)) := by
    rw [← h_eq_hyp_7542]; exact ciInf_le (hbdd Q hQ) ⟨_, h_eq_hyp_580⟩
  have h_prod_hyp_20 : c₀ ^ j * ∏ k, χ (Fin.castLE hj k) ≤ coreArithmeticDef_2634 Q j := le_ciInf (fun B => polynomial_rings_le_of_mvpoly_poly_lem_152 B.1 B.2)
  have mvpoly_poly_tot_deg_le_lem_206 : 0 < ∏ k, χ (Fin.castLE hj k) := Finset.prod_pos (fun k _ => hpos _)
  have hm0 : ∀ A : CoreArithmeticNs1920 n ℝ, j = 0 → coreArithmeticDef_2634 A j = 1 := by
    intro A hj0
    subst hj0
    unfold coreArithmeticDef_2634
    simp only [tac_step_4, Matrix.det_isEmpty]
    exact ciInf_const
  have hg0 : ∀ A : CoreArithmeticNs1920 n ℝ, j = 0 → tac_step_4 A (R.submatrix id (Fin.castLE hj)) = 1 := by
    intro A hj0
    subst hj0
    simp only [tac_step_4, Matrix.det_isEmpty]
  refine ⟨?_, ?_, fun T Q' hQ' h_step_hyp_5246 => ⟨?_, fun h_eq_hyp_8644 val_fld_2332 => ?_⟩⟩
  · have h1 : ∏ k, χ (Fin.castLE hj k) ≤ c₀⁻¹ ^ j * coreArithmeticDef_2634 Q j := by
      have h2 := mul_le_mul_of_nonneg_left h_prod_hyp_20 (by positivity : (0 : ℝ) ≤ c₀⁻¹ ^ j)
      rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc₀.ne', one_pow, one_mul] at h2
    have h_le_hyp_696 : 0 ≤ coreArithmeticDef_2634 Q j := le_trans (by positivity) h_prod_hyp_20
    exact h1.trans (mul_le_mul_of_nonneg_right (H1 j hj) h_le_hyp_696)
  · exact h_le_hyp_14710.trans (mvpoly_poly_ideal_exists_lem_42.trans (mul_le_mul_of_nonneg_right (H2 j hj) mvpoly_poly_tot_deg_le_lem_206.le))
  · rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hm0 Q' hj0, hm0 Q hj0, hj0, pow_zero, one_mul]
    · set e : Fin n → ℝ := Pi.single (⟨0, by omega⟩ : Fin n) 1 with he
      have he0 : e ≠ 0 := by
        intro h0
        have h1 := congrFun h0 ⟨0, by omega⟩
        simp [he] at h1
      have witt_subspace_eq_lem_336 := hQ.dotProduct_mulVec_pos he0
      have core_arithmetic_exists_lem_182 := hQ'.dotProduct_mulVec_pos he0
      have matrix_linear_ne_zero_lem_334 := h_step_hyp_5246.dotProduct_mulVec_nonneg e
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at matrix_linear_ne_zero_lem_334
      have hT : 0 < T := by nlinarith
      have h1 : ∀ B : {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j},
          coreArithmeticDef_2634 Q' j / T ^ j ≤ tac_step_4 Q (B.1.map Int.cast) := fun B => by
        rw [div_le_iff₀ (by positivity)]
        calc coreArithmeticDef_2634 Q' j ≤ tac_step_4 Q' (B.1.map Int.cast) := ciInf_le (hbdd Q' hQ') B
          _ ≤ T ^ j * tac_step_4 Q (B.1.map Int.cast) := matrix_linear_le_of_matrix_inj_lem hQ' h_step_hyp_5246 _ (h_inj_hyp_122 B.1 B.2)
          _ = _ := mul_comm _ _
      have h2 := le_ciInf h1
      rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  · rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hm0 Q' hj0, hg0 Q' hj0]
    · set e : Fin n → ℝ := Pi.single (⟨0, by omega⟩ : Fin n) 1 with he
      have he0 : e ≠ 0 := by
        intro h0
        have h1 := congrFun h0 ⟨0, by omega⟩
        simp [he] at h1
      have witt_subspace_eq_lem_336 := hQ.dotProduct_mulVec_pos he0
      have core_arithmetic_exists_lem_182 := hQ'.dotProduct_mulVec_pos he0
      have matrix_linear_ne_zero_lem_334 := h_step_hyp_5246.dotProduct_mulVec_nonneg e
      have core_arithmetic_exists_lem_1208 := h_eq_hyp_8644.dotProduct_mulVec_nonneg e
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208
      have hT : 0 < T := by nlinarith
      have val_fld_5822 : 1 ≤ T := by nlinarith
      apply le_antisymm
      · rw [← h_eq_hyp_7542]; exact ciInf_le (hbdd Q' hQ') ⟨_, h_eq_hyp_580⟩
      · refine le_ciInf (fun B => ?_)
        set B' := (P⁻¹).1 * B.1 with hB'
        have h_step_hyp_24652 : B'.rank = j := hrank B.1 B.2
        have IsConvexMeasureExistsPred82 : tac_step_4 Q' (R.submatrix id (Fin.castLE hj)) ≤ T ^ j * (((j : ℝ) / c₀) ^ j * ∏ k, χ (Fin.castLE hj k)) :=
          (matrix_linear_le_of_matrix_inj_lem hQ' h_step_hyp_5246 _ h_inj_hyp_150).trans (mul_le_mul_of_nonneg_left mvpoly_poly_ideal_exists_lem_42 (by positivity))
        by_cases hA : ∃ s : Fin j → Fin n, StrictMono s ∧ s ≠ Fin.castLE hj ∧ (B'.submatrix s id).det ≠ 0
        · obtain ⟨s, hs, hsne, artin_galois_eq_lem_3870⟩ := hA
          have hg : c * T ^ (2 * n) * ∏ k, χ (Fin.castLE hj k) ≤ ∏ k, χ (s k) :=
            prod_le_of_mono_lem_6 hj hmono hpos hs hsne (by positivity) val_fld_2332
          have hX : c₀ ^ j * (c * T ^ (2 * n) * ∏ k, χ (Fin.castLE hj k)) ≤ tac_step_4 Q (B.1.map Int.cast) := by
            rw [hgd]
            exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans (det_prod_le_of_matrix_lem_8 hc₀ h_prod_eq_hyp_8 _ s hs.injective artin_galois_eq_lem_3870)
          have hXY : tac_step_4 Q (B.1.map Int.cast) ≤ T ^ j * tac_step_4 Q' (B.1.map Int.cast) :=
            matrix_linear_le_of_matrix_inj_lem hQ h_eq_hyp_8644 _ (h_inj_hyp_122 B.1 B.2)
          set P0 := ∏ k, χ (Fin.castLE hj k)
          have hZ' : tac_step_4 Q' (R.submatrix id (Fin.castLE hj)) ≤ T ^ j * (c₀ ^ j * c * P0) :=
            IsConvexMeasureExistsPred82.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (MatrixLinearNs1458 j hj) mvpoly_poly_tot_deg_le_lem_206.le) (by positivity))
          have linear_recurrence_eq_lem_486 : T ^ j * tac_step_4 Q' (R.submatrix id (Fin.castLE hj)) ≤ T ^ j * (T ^ j * (c₀ ^ j * c * P0)) :=
            mul_le_mul_of_nonneg_left hZ' (by positivity)
          have linear_recurrence_eq_lem_500 : T ^ j * (T ^ j * (c₀ ^ j * c * P0)) ≤ T ^ (2 * n) * (c₀ ^ j * c * P0) := by
            rw [← mul_assoc, ← pow_add]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ val_fld_5822 (by omega)) (by positivity)
          have linear_recurrence_eq_lem_320 : T ^ (2 * n) * (c₀ ^ j * c * P0) ≤ T ^ j * tac_step_4 Q' (B.1.map Int.cast) := by
            calc T ^ (2 * n) * (c₀ ^ j * c * P0) = c₀ ^ j * (c * T ^ (2 * n) * P0) := by ring
              _ ≤ _ := hX
              _ ≤ _ := hXY
          exact le_of_mul_le_mul_left (linear_recurrence_eq_lem_486.trans (linear_recurrence_eq_lem_500.trans linear_recurrence_eq_lem_320)) (by positivity)
        · push_neg at hA
          obtain ⟨s, hs, artin_galois_eq_lem_3870⟩ := det_ne_zero_of_matrix_lem_22 B' h_step_hyp_24652
          have det_eq_lem_56 : s = Fin.castLE hj := by
            by_contra hc
            exact artin_galois_eq_lem_3870 (hA s hs hc)
          rw [det_eq_lem_56] at artin_galois_eq_lem_3870
          have hL : ∀ r : Fin n, j ≤ (r : ℕ) → B' r = 0 := by
            intro r hr
            by_contra artin_galois_le_lem_3434
            obtain ⟨s', hs', h_step_hyp_47882, h_ne_zero_hyp_2070⟩ := det_ne_zero_of_matrix_lem_28 hj B' artin_galois_eq_lem_3870 r hr artin_galois_le_lem_3434
            exact h_ne_zero_hyp_2070 (hA s' hs' h_step_hyp_47882)
          set K := B'.submatrix (Fin.castLE hj) id with hK
          have h_step_hyp_62222 : B' = (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Fin.castLE hj) * K := by
            ext i b
            by_cases hi : (i : ℕ) < j
            · have hi' : i = Fin.castLE hj ⟨i, hi⟩ := Fin.ext (by simp)
              rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin j)]
              · have norm_le_lem_352 : Fin.castLE hj ⟨i, hi⟩ = i := hi'.symm
                simp only [hK, submatrix_apply]
                rw [norm_le_lem_352, id, Matrix.one_apply_eq, one_mul]
                rfl
              · intro b' _ hb'
                have : i ≠ Fin.castLE hj b' := by
                  intro h
                  apply hb'
                  apply Fin.ext
                  have h5 : (i : ℕ) = (b' : ℕ) := by rw [h, Fin.val_castLE]
                  simp only [Fin.val_mk]
                  omega
                simp [Matrix.one_apply, this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have h0 := congrFun (hL i (not_lt.1 hi)) b
              rw [h0, Matrix.mul_apply]
              symm
              refine Finset.sum_eq_zero (fun b' _ => ?_)
              have : i ≠ Fin.castLE hj b' := by
                intro h
                have := congrArg Fin.val h
                simp at this
                omega
              simp [Matrix.one_apply, this]
          have h_eq_hyp_9552 : B.1 = P.1.submatrix id (Fin.castLE hj) * K := by
            rw [hsplit B.1, ← hB', h_step_hyp_62222, ← Matrix.mul_assoc, matrix_eq_lem_1644]
          have hKr : ((K.det : ℤ) : ℝ) ^ 2 ≥ 1 := by
            have h1 : (1 : ℤ) ≤ |K.det| := Int.one_le_abs artin_galois_eq_lem_3870
            have h2 : (1 : ℝ) ≤ |((K.det : ℤ) : ℝ)| := by exact_mod_cast h1
            nlinarith [sq_abs ((K.det : ℤ) : ℝ), abs_nonneg ((K.det : ℤ) : ℝ)]
          have h_step_hyp_53220 : tac_step_4 Q' (B.1.map Int.cast) =
              ((K.det : ℤ) : ℝ) ^ 2 * tac_step_4 Q' (R.submatrix id (Fin.castLE hj)) := by
            rw [h_eq_hyp_9552, ← h_eq_hyp_7542]
            unfold tac_step_4
            rw [show ((P.1.submatrix id (Fin.castLE hj) * K).map (Int.cast : ℤ → ℝ)) =
              (P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ) * K.map (Int.cast : ℤ → ℝ) from
                Matrix.map_mul (f := Int.castRingHom ℝ)]
            rw [transpose_mul]
            rw [show (K.map (Int.cast : ℤ → ℝ))ᵀ * ((P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ))ᵀ * Q' *
                ((P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ) * K.map (Int.cast : ℤ → ℝ)) =
              (K.map (Int.cast : ℤ → ℝ))ᵀ * (((P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ))ᵀ * Q' *
                (P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ)) * K.map (Int.cast : ℤ → ℝ) by
                simp only [Matrix.mul_assoc]]
            rw [det_mul, det_mul, det_transpose]
            have h3 : (K.map (Int.cast : ℤ → ℝ)).det = ((K.det : ℤ) : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) _).symm
            rw [h3]
            ring
          rw [h_step_hyp_53220]
          have h4 := matrix_linear_le_of_matrix_lem_76 hQ' (R.submatrix id (Fin.castLE hj))
          nlinarith

theorem matrix_linear_prop_of_matrix_lem_222 (hw : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
    ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), MatrixLinearNs2372.ConvexMeasureNs1494 c ((MatrixLinearNs2372.matrixMatrixDef_80 P.1)ᵀ * Q * MatrixLinearNs2372.matrixMatrixDef_80 P.1) χ) : MatrixLinearNs1060 := by
  intro n
  obtain ⟨c₀, hc₀, hW⟩ := hw n
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := ((n : ℝ) + 1) * (c₀⁻¹ + 1) with ha
  have h_lt_hyp_464 : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have polynomial_rings_lt_lem_106 : 1 ≤ a := by rw [ha]; nlinarith
  have hac : c₀⁻¹ ≤ a := by rw [ha]; nlinarith
  have matrix_linear_eq_lem_2406 : ∀ j ≤ n, (j : ℝ) / c₀ ≤ a := fun j hj => by
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
    rw [div_eq_mul_inv, ha]
    nlinarith
  have polynomial_rings_eq_lem_5864 : ∀ j ≤ n, (j : ℝ) / c₀ * c₀⁻¹ ≤ a ^ 2 := fun j hj => by
    calc (j : ℝ) / c₀ * c₀⁻¹ ≤ a * a := mul_le_mul (matrix_linear_eq_lem_2406 j hj) hac (by positivity) (by linarith)
      _ = a ^ 2 := by ring
  set c : ℝ := a ^ (2 * n + 1) with hc
  have h_mem_hyp_1458 : ∀ k, k ≤ 2 * n + 1 → a ^ k ≤ c := fun k hk => pow_le_pow_right₀ polynomial_rings_lt_lem_106 hk
  have hc1 : 1 ≤ c := one_le_pow₀ polynomial_rings_lt_lem_106
  have H1 : ∀ j ≤ n, c₀⁻¹ ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ h_lt_hyp_464.le hac j).trans (h_mem_hyp_1458 j (by omega))
  have H2 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ (by positivity) (matrix_linear_eq_lem_2406 j hj) j).trans (h_mem_hyp_1458 j (by omega))
  have MatrixLinearNs1458 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c₀ ^ j * c := fun j hj => by
    have h1 : ((j : ℝ) / c₀) ^ j = c₀ ^ j * ((j : ℝ) / c₀ * c₀⁻¹) ^ j := by
      rw [mul_pow, ← mul_assoc, mul_comm (c₀ ^ j), mul_assoc, ← mul_pow c₀ c₀⁻¹, mul_inv_cancel₀ hc₀.ne',
        one_pow, mul_one]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((j : ℝ) / c₀ * c₀⁻¹) ^ j ≤ (a ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (polynomial_rings_eq_lem_5864 j hj) j
      _ = a ^ (2 * j) := by rw [← pow_mul]
      _ ≤ c := h_mem_hyp_1458 _ (by omega)
  have hci : c⁻¹ ≤ c₀ := by
    rw [inv_le_comm₀ (by linarith) hc₀]
    exact hac.trans (by simpa using h_mem_hyp_1458 1 (by omega))
  refine ⟨c, hc1, fun Q hQ => ?_⟩
  obtain ⟨P0, prop_fld_28, h_prod_ne_zero_hyp_6⟩ := hW Q hQ
  obtain ⟨P, χ, hmono, h_prod_eq_hyp_8⟩ := mono_exists_lem_2 Q P0 prop_fld_28 h_prod_ne_zero_hyp_6
  exact ⟨P, χ, hmono, matrix_linear_prop_lem_1210 (inv_nonneg.2 (by linarith)) hci h_prod_eq_hyp_8,
    prod_le_of_mono_lem hc₀ hc1 H1 H2 MatrixLinearNs1458 Q hQ P χ hmono h_prod_eq_hyp_8⟩

theorem matrix_linear_eq_lem_11602 : MatrixLinearNs2372.IsArtinGaloisExistsPred504 → MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs1060 := fun red sqrtNormIntegralDef => matrix_linear_prop_of_matrix_lem_222 (fun n => PureShimura.R.core_arithmetic_exists_lem_600 red sqrtNormIntegralDef n)

end PureShimura.CoreArithmeticNs3740
