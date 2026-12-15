module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3132CoreArithmeticMem

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.CoreArithmeticNs3132
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs
open Arithmetic2.CompleteVarieties.CoreArithmeticNs3132 MvPolynomial

theorem polynomial_rings_eq_lem_6402 (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem polynomial_rings_eq_lem_5070 (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, polynomial_rings_eq_lem_6402 hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

private theorem witt_subspace_eq_lem_2582 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem matrix_linear_eq_zero_lem_688 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [witt_subspace_eq_lem_2582 z (zero_mem _)]
  exact map_zero z.φ

private theorem mvpoly_poly_abs_mem_lem_14 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {c : K} (h : c ∈ z.A) (n : ℕ) :
    z.val (c ^ n) = z.val c ^ n := by
  rw [witt_subspace_eq_lem_2582 z (pow_mem h n), witt_subspace_eq_lem_2582 z h, ← map_pow]
  rfl

private theorem mvpoly_poly_prop_lem_306 {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    Bounded2 g (X i ^ a * X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem polynomial_rings_prop_lem_1912 {G : ℕ → ℕ} (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : AlgOfSize g y κ) (hφ : AlgOfSize g y φ) (hh : AlgOfSize g y h) (hj : AlgOfSize g y j)
    (h_ne_zero_hyp_34 : φ ≠ 0) (hj0 : j ≠ 0) :
    AlgOfSize (G (2 * g)) y ((κ / (φ * j)) ^ d * h ^ m) := by
  let E : ArtinGaloisNs758 := ⟨K, Fin n, y, hy⟩
  have h2 : g ≤ 2 * g := by omega
  refine ((hS.2.1 E (2 * g) (Fin 4)).1 ![κ, φ, h, j] _ (fun l => ?_) ?_ :)
  · fin_cases l
    exacts [artin_galois_prop_lem_3028 h2 hκ, artin_galois_prop_lem_3028 h2 hφ, artin_galois_prop_lem_3028 h2 hh, artin_galois_prop_lem_3028 h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      mvpoly_poly_prop_lem_306 _ _ (by omega),
      mvpoly_poly_prop_lem_306 _ _ (by omega), ?_, ?_⟩
    · simp [h_ne_zero_hyp_34, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

private theorem log_le_lem_840 {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have mvpoly_poly_tot_deg_le_lem_206 : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have h_lt_hyp_1466 : 0 < J := by
    rcases matrix_eq_zero_lem_168.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at mvpoly_poly_tot_deg_le_lem_206
      exact absurd mvpoly_poly_tot_deg_le_lem_206 (lt_irrefl 0)
  have h_le_hyp_6706 : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at mvpoly_poly_tot_deg_le_lem_206
      exact absurd mvpoly_poly_tot_deg_le_lem_206 (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have diff_on_diff_exists_lem_8 := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' mvpoly_poly_tot_deg_le_lem_206.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) h_le_hyp_6706.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at diff_on_diff_exists_lem_8
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have matrix_linear_eq_zero_lem_1390 : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at h_le_hyp_6706
          exact absurd h_le_hyp_6706 (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log matrix_linear_eq_zero_lem_1390 hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < den := by linarith
  have h_log_le_hyp_1098 : 0 ≤ Real.log B := Real.log_nonneg hB
  have h_step_hyp_38314 : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have h_eq_hyp_1326 : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right core_arithmetic_exists_lem_828).1 h_eq_hyp_1326
  linarith

variable {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ}

theorem polynomial_rings_prop_of_ideal_lem_34 (hPL : WittSubspaceNs188) (h_step_hyp_33864 : IdealStruct68) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
    (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_step_hyp_15192 : IsValExistsPred82 G) {g : ℕ} (𝒜 : V.MatrixLinearNs52 q s) (h𝒜 : 𝒜.PolynomialRingsNs10 g)
    (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (diff_deriv_eq_lem_12 : ∀ a b, deriv_sum_eq_of_coeff_lem b (𝒜.τ a) = if a = b then 1 else 0) {K : V.SchemesCurvesNs8} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.IsSchemesCurvesIffPred46 (φ • finrankSubmoduleMatrixDef 𝒜.τ)) (hφ : AlgOfSize g 𝒜.τ φ) (hκ : 𝒜.MvpolyPolyStruct58 g K i κ)
    (hU : ∃ x, x ∈ (𝒜.U i).1) {Y W : V.X.IdealSheafData} {c : ℚ≥0} {h j : Fin g → V.K}
    (hYW : IsIdealValProdExistsPred Y c W) (hc : c.num + c.den ≤ g) (hY : IsSumIffPred4 Y (𝒜.U i) h)
    (hW : IsSumIffPred4 W (𝒜.U i) j) (h_step_hyp_12132 : ∀ l, AlgOfSize g 𝒜.τ (h l) ∧ AlgOfSize g 𝒜.τ (j l))
    {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 V.K F) (hz : IsWittSubspaceMemPred14 (G (coreArithmeticDef_2906 G g)) 𝒜.τ z)
    (w : Place F) (hb : ∀ l, w.norm (z.val (𝒜.t i l)) ≤ w.bound (factorial_2 (coreArithmeticDef_2906 G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, AlgOfSize (G (coreArithmeticDef_2906 G g)) 𝒜.τ (u l)) ∧
      (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).matrixDetDef_90 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) - (c : ℝ) * Real.log (⨆ l, w.norm (z.val (h l))) +
          Real.log (⨆ l, w.norm (z.val (j l))) ≤
        Real.log (w.norm (z.val ((artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).matrixDetDef_90 u))) +
          Real.log (w.bound (factorial_2 (G (coreArithmeticDef_2906 G g)))) := by
  obtain ⟨hm, supp_coeff_le_of_mvpoly_poly_lem_80, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have hg1 : g ≤ coreArithmeticDef_2906 G g := by have := (abelian_heights_le_lem_248 hG (fun _ _ => 0) g 0).1; omega
  have h_le_hyp_724 : G g ≤ G (coreArithmeticDef_2906 G g) := hG.1 hg1
  have h2g : G (2 * g) ≤ coreArithmeticDef_2906 G g := by
    have h1 : 2 * g ≤ G (g + 1) := by
      have h3 := hG.2 (g + 1)
      have h4 : (g + 1 + 2) * (g + 1 + 2) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
        rw [← sq]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have h2 := combinatorics_graph_le_lem_1332 hG (G (G (g + 1)))
    have h5 := hG.1 (hG.1 h1)
    show G (2 * g) ≤ G (G (G (g + 1)))
    have core_arithmetic_eq_lem_23628 : G (2 * g) ≤ G (G (g + 1)) := hG.1 h1
    omega
  have h_mem_hyp_4080 : IsWittSubspaceMemPred14 (G g) 𝒜.τ z := core_arithmetic_prop_lem_2374 h_le_hyp_724 hz
  have h_le_hyp_13138 : g ≤ G g := (Nat.le_succ g).trans (combinatorics_graph_le_lem_1332 hG g)
  have h_ne_zero_hyp_34 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_le_hyp_5262 : κ ≠ 0 := polynomial_rings_ne_zero_lem_36 hU hκ.1
  obtain ⟨h_step_hyp_21106, -, -, h_step_hyp_39124⟩ := polynomial_rings_ne_zero_lem_4 hG hS 𝒜.independent h_mem_hyp_4080 hκ.2 h_le_hyp_5262
  obtain ⟨-, h_step_hyp_16314, h_step_hyp_51806, h_step_hyp_6570⟩ := polynomial_rings_ne_zero_lem_4 hG hS 𝒜.independent h_mem_hyp_4080 hφ h_ne_zero_hyp_34
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := h_step_hyp_33864 k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ deriv_sum_eq_of_coeff_lem K φ κ Y W c h j hU
    (𝒜.mvpolyPolyDef_1202 i) diff_deriv_eq_lem_12 hK hκ.1 hYW hY hW
  have : Nonempty (Fin g) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have h_lt_hyp_58 : 0 < w.norm (z.val (j l₀)) :=
    hpos _ (polynomial_rings_ne_zero_lem_4 hG hS 𝒜.independent h_mem_hyp_4080 (h_step_hyp_12132 l₀).2 hl₀).2.2.2
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, matrix_linear_eq_zero_lem_688, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  obtain ⟨-, h_step_hyp_8840, h_step_hyp_60952, h_ne_hyp_74⟩ := polynomial_rings_ne_zero_lem_4 hG hS 𝒜.independent h_mem_hyp_4080 (h_step_hyp_12132 l).2 hjl
  have h_eq_hyp_3898 : (⨆ l', w.norm (z.val (j l'))) = w.norm (z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (z.val (j l'))) (Set.finite_range _).bddAbove l)
  set b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num with h_step_hyp_54758
  have hbs : ∀ i', AlgOfSize (coreArithmeticDef_2906 G g) 𝒜.τ (b i') := fun i' =>
    artin_galois_prop_lem_3028 h2g (polynomial_rings_prop_lem_1912 hS 𝒜.independent (by omega) hκ.2 hφ (h_step_hyp_12132 i').1 (h_step_hyp_12132 l).2 h_ne_zero_hyp_34 hjl)
  have polynomial_rings_eq_lem_496 : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero h_le_hyp_5262 (mul_ne_zero h_ne_zero_hyp_34 hjl))) (pow_ne_zero _ hi₀)
  obtain ⟨u, i', hu, matrix_eq_zero_lem_168, hle⟩ := h_step_hyp_15192 (coreArithmeticDef_2906 G g) (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem) (artinGaloisDef_470 𝒜) s g c.den (𝒜.t i) b
    (artin_galois_prop_lem_1386 h𝒜 (abelian_heights_le_lem_248 hG (fun _ _ => 0) g 0).1 deriv_sum_eq_of_coeff_lem) (artin_galois_prop_lem_1360 𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12)
    (by have := h𝒜.1; omega) hg1 (by omega) (fun l' => artin_galois_prop_lem_3028 hg1 (h𝒜.2 i l')) hbs ⟨i₀, polynomial_rings_eq_lem_496⟩
    (fun O h_eq_hyp_4800 h_step_hyp_50426 => hO l hjl O h_eq_hyp_4800 h_step_hyp_50426) F z w hz hb
  refine ⟨u, hu, matrix_eq_zero_lem_168, ?_⟩
  have abelianHeightsDef_168 : h i' ∈ z.A := h_mem_hyp_4080 _ (artin_galois_prop_lem_3028 h_le_hyp_13138 (h_step_hyp_12132 i').1)
  have h_step_hyp_9888 : b i' = (κ * φ⁻¹ * (j l)⁻¹) ^ c.den * h i' ^ c.num := by
    rw [h_step_hyp_54758, div_eq_mul_inv, mul_inv, ← mul_assoc]
  have h_mem_hyp_18 : κ * φ⁻¹ * (j l)⁻¹ ∈ z.A := mul_mem (mul_mem h_step_hyp_21106 h_step_hyp_16314) h_step_hyp_8840
  have hbv : z.val (b i') = (z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den * z.val (h i') ^ c.num := by
    rw [h_step_hyp_9888, artin_galois_mem_lem_24 z (pow_mem h_mem_hyp_18 _) (pow_mem abelianHeightsDef_168 _), mvpoly_poly_abs_mem_lem_14 z h_mem_hyp_18, mvpoly_poly_abs_mem_lem_14 z abelianHeightsDef_168,
      artin_galois_mem_lem_24 z (mul_mem h_step_hyp_21106 h_step_hyp_16314) h_step_hyp_8840, artin_galois_mem_lem_24 z h_step_hyp_21106 h_step_hyp_16314, h_step_hyp_51806, h_step_hyp_60952, div_eq_mul_inv]
  have core_arithmetic_prop_lem_3428 : w.norm (z.val (b i')) =
      (w.norm (z.val κ / z.val φ) * (w.norm (z.val (j l)))⁻¹) ^ c.den * w.norm (z.val (h i')) ^ c.num := by
    rw [hbv, (hm w ((z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den) (z.val (h i') ^ c.num)).1,
      polynomial_rings_eq_lem_5070 hPL, polynomial_rings_eq_lem_5070 hPL, (hm w (z.val κ / z.val φ) (z.val (j l))⁻¹).1,
      (hm w (z.val (j l)) (z.val (j l))).2.1]
  have hle' : 1 ≤ w.bound (factorial_2 (G (coreArithmeticDef_2906 G g))) *
      (w.norm (z.val (b i')) * w.norm (z.val ((artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).matrixDetDef_90 u)) ^ c.den) := hle
  rw [core_arithmetic_prop_lem_3428] at hle'
  have hH : w.norm (z.val (h i')) ≤ ⨆ l', w.norm (z.val (h l')) :=
    le_ciSup (f := fun l' => w.norm (z.val (h l'))) (Set.finite_range _).bddAbove i'
  have key := log_le_lem_840 (hpos _ (div_ne_zero h_step_hyp_39124 h_step_hyp_6570)) (hpos _ h_ne_hyp_74) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (supp_coeff_le_of_mvpoly_poly_lem_80 w _ 1).1 c.den_pos hle'
  rw [h_eq_hyp_3898, NNRat.cast_def]
  exact key

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.CoreArithmeticNs3132
