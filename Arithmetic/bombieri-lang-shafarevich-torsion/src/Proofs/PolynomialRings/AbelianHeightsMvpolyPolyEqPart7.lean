module
public import Proofs.MatrixLinear.AbelianHeightsSubmoduleAbsExists
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyCoeff
public import Proofs.CombinatoricsGraph.AbelianHeightsZmod376
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisMemPart2
import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEq
import Proofs.ComplexAnalytic.AbelianHeightsComplexAnalyticNe
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

open Filter Topology

private theorem mvpoly_poly_eq_lem_1842 {σ : Type} (v : σ → combinatoricsGraphDef_64 g) (P : MvPolynomial σ ℂ) (x : absDef_104 g) :
    (MvPolynomial.aeval v P).1 x = MvPolynomial.eval (fun i => (v i).1 x) P := by
  change MatrixLinearNs2920.value_2 x (MvPolynomial.aeval v P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem prod_mem_lem_58 {ι : Type} (s : Finset ι) (F : ι → combinatoricsGraphDef_64 g) (x : absDef_104 g) :
    (∏ i ∈ s, F i).1 x = ∏ i ∈ s, (F i).1 x :=
  map_prod (MatrixLinearNs2920.value_2 x) F s

private theorem polynomial_rings_prop_lem_1414 {M : ℕ} (hM : 0 < M) {F : combinatoricsGraphDef_64 g}
    (hF : F ∈ polynomialRingsDef_704 g M) : ConvexMeasureNs942 ⊤ M F := by
  unfold polynomialRingsDef_704 at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact (artin_galois_prop_lem_3078 hM (combinatorics_graph_le_lem_2118 g M hF)).mono le_top
  | algebraMap r => exact artin_galois_prop_lem_3114 M (Subfield.mem_top r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

private theorem ConvexMeasureNs942.polynomial_rings_eq_lem_1730 {L : Subfield ℂ} {M : ℕ} (hM : M ≠ 0) {F : combinatoricsGraphDef_64 g}
    (hF : ConvexMeasureNs942 L M F) {x y : absDef_104 g} (h0 : y.1 none = x.1 none)
    (hs : ∀ p, ∃ n : ℤ, y.1 (some p) = x.1 (some p) + n * (M : ℂ) ^ 2) : F.1 y = F.1 x := by
  obtain ⟨ι, d, m, a, -, -, -, hF⟩ := hF
  choose n hn using hs
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have ht : ∀ i, sumDef_284 M (d i) (m i) y.1 = sumDef_284 M (d i) (m i) x.1 := by
    intro i
    have hsum : ∑ p, (m i p : ℂ) * y.1 (some p) / (M : ℂ) ^ 2 =
        ∑ p, (m i p : ℂ) * x.1 (some p) / (M : ℂ) ^ 2 + ((∑ p, m i p * n p : ℤ) : ℂ) := by
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hn p]
      field_simp
    rw [sumDef_284, sumDef_284, h0, hsum, mul_add, exp_add,
      mul_comm (2 * (Real.pi : ℂ) * I) ((∑ p, m i p * n p : ℤ) : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  have h1 := (hF y).1
  simp only [ht] at h1
  exact h1.unique (hF x).1

private theorem MatrixLinearNs1210.polynomial_rings_exists_lem_434 {M : ℕ} (Γ : MatrixLinearNs1210 g M) {F : combinatoricsGraphDef_64 g}
    (hF : F ∈ polynomialRingsDef_704 g M) : ∃ G ∈ polynomialRingsDef_704 g M, Γ.matrixLinearDef_40 G = F := by
  unfold polynomialRingsDef_704 at hF ⊢
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨S, hS, h_mem_hyp_232⟩ := matrix_linear_exists_lem_1518 hF
    obtain ⟨G, hG, h_le_hyp_14450⟩ := h_mem_hyp_232 Γ
    exact ⟨G, Algebra.subset_adjoin (hS G hG), h_le_hyp_14450⟩
  | algebraMap r => exact ⟨algebraMap ℂ (combinatoricsGraphDef_64 g) r, Subalgebra.algebraMap_mem _ r, Γ.matrixLinearDef_40.commutes r⟩
  | add F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' + G', add_mem hF' hG', map_add _ _ _⟩
  | mul F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' * G', mul_mem hF' hG', map_mul _ _ _⟩

private theorem MatrixLinearNs1210.polynomial_rings_eq_lem_3278 {M : ℕ} (hM : 0 < M) {Γ Γ' : MatrixLinearNs1210 g M}
    (h : Γ.zmodDef_376 = Γ'.zmodDef_376) {F : combinatoricsGraphDef_64 g} (hF : F ∈ polynomialRingsDef_704 g M) :
    Γ.matrixLinearDef_40 F = Γ'.matrixLinearDef_40 F := by
  have hle : polynomialRingsDef_704 g M ≤ Γ.matrixLinearDef_40.equalizer Γ'.matrixLinearDef_40 :=
    Algebra.adjoin_le fun G hG => (AlgHom.mem_equalizer _ _ _).2 (Γ.combinatorics_graph_eq_lem_962 hM h hG)
  exact (AlgHom.mem_equalizer _ _ _).1 (hle hF)

private theorem norm_eq_lem_208 (M : ℕ) : ‖matrixLinearDef_1310 M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [matrixLinearDef_1310, h, norm_exp_ofReal_mul_I]

private theorem norm_eq_lem_176 {M : ℕ} (Γ : MatrixLinearNs1210 g M) (x : absDef_104 g) (a : CoreArithmeticNs3768 g M) :
    ‖(matrixSumMatrixDef_10 M a).1 x‖ = ‖Γ.map x.1 none‖ * ‖matrixDef_668 M (Γ.act (matrixDef_182 x.1)) (Γ.perm a)‖ := by
  have h := congrArg (fun H : combinatoricsGraphDef_64 g => H.1 x) (Γ.matrix_linear_eq_lem_4808 a)
  change (matrixSumMatrixDef_10 M a).1 x = matrixLinearDef_1310 M ^ Γ.exponent a * (matrixSumMatrixDef_10 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
    at h
  rw [h, combinatorics_graph_eq_lem_210, norm_mul, norm_mul, norm_pow, norm_eq_lem_208, one_pow, one_mul]
  change ‖Γ.map x.1 none‖ * ‖matrixDef_668 M (matrixDef_182 (Γ.map x.1)) (Γ.perm a)‖ = _
  rw [Γ.prop_fld_2376 x]

private theorem polynomial_rings_eq_lem_2350 {x y : matrixDef_596 g → ℂ} (h : ∀ p, (y (some p)).im = (x (some p)).im) :
    (matrixDef_182 y).map Complex.im = (matrixDef_182 x).map Complex.im := by
  ext i j
  simp only [Matrix.map_apply, matrixDef_182, matrix_linear_le_lem_1050]
  split_ifs <;> simp [h]

private theorem abs_le_lem_104 (v : matrixDef_596 g → ℂ) (p : matrixDef_580 g) :
    |(v (some p)).im| ≤ |(matrixDef_182 v p.1.1 p.1.2).im| := by
  rw [matrixDef_182, matrix_linear_le_lem_1050, dite_eq_left p.2]
  split_ifs with h
  · have hp : (⟨(p.1.2, p.1.1), h⟩ : matrixDef_580 g) = p :=
      Subtype.ext (Prod.ext (le_antisymm h p.2) (le_antisymm h p.2).symm)
    rw [hp, Complex.add_im, ← two_mul, abs_mul, abs_two]
    linarith [abs_nonneg (v (some p)).im]
  · simp

private theorem abs_le_lem_1966 {c : ℝ} (hc : 0 < c) {v : matrixDef_596 g → ℂ} (core_arithmetic_eq_lem_15176 : CombinatoricsGraphNs200 c (matrixDef_182 v))
    (p : matrixDef_580 g) : |(v (some p)).im| ≤ matrixSumMatrixDef_2 (matrixDef_182 v) / c := by
  rw [le_div_iff₀ hc]
  calc |(v (some p)).im| * c ≤ |(matrixDef_182 v p.1.1 p.1.2).im| * c :=
        mul_le_mul_of_nonneg_right (abs_le_lem_104 v p) hc.le
    _ = c * |(matrixDef_182 v p.1.1 p.1.2).im| := mul_comm _ _
    _ ≤ (matrixDef_182 v p.1.1 p.1.1).im := core_arithmetic_eq_lem_15176.2.2.2 _ _
    _ ≤ matrixSumMatrixDef_2 (matrixDef_182 v) := Finset.single_le_sum (f := fun j => (matrixDef_182 v j j).im)
        (fun j _ => hc.le.trans (core_arithmetic_eq_lem_15176.2.2.1 j)) (Finset.mem_univ _)

private def IsContAbsSumLePred (c : ℝ) : Set (matrixDef_596 g → ℂ) :=
  {y | (∀ v : Fin g → ℝ, c * ∑ j, (matrixDef_182 y).map Complex.im j j * v j ^ 2 ≤
      v ⬝ᵥ (matrixDef_182 y).map Complex.im *ᵥ v) ∧ ∀ j, c ≤ (matrixDef_182 y).map Complex.im j j}

private theorem polynomial_rings_eq_of_cont_lem (i j : Fin g) :
    Continuous fun y : matrixDef_596 g → ℂ => matrixDef_182 y i j := by
  simp only [matrixDef_182, IsMatrixSumLePred2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private theorem closed_matrix_eq_lem (c : ℝ) : IsClosed (IsContAbsSumLePred (g := g) c) := by
  simp only [IsContAbsSumLePred, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun v => isClosed_le ?_ ?_).inter
    (isClosed_iInter fun j => isClosed_le continuous_const ?_)
  · simp only [Matrix.map_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_im.comp (polynomial_rings_eq_of_cont_lem j j)).mul continuous_const)
  · have he : (fun y : matrixDef_596 g → ℂ => v ⬝ᵥ (matrixDef_182 y).map Complex.im *ᵥ v) =
        fun y => ∑ p, (y (some p)).im * (2 * (v p.1.1 * v p.1.2)) :=
      funext fun y => sum_eq_lem_2114 _ v
    rw [he]
    fun_prop
  · exact Complex.continuous_im.comp (polynomial_rings_eq_of_cont_lem j j)

private theorem polynomial_rings_prop_lem_614 {c : ℝ} (hc : 0 < c) {y : matrixDef_596 g → ℂ} (hy : y ∈ IsContAbsSumLePred c) :
    Siegel (matrixDef_182 y) := by
  refine (sum_ne_zero_lem_38 _).2 fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.1 core_arithmetic_eq_lem_15176
  have hpos : 0 < ∑ i, v i ^ 2 := lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))) (Finset.single_le_sum
    (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have h1 : c * ∑ i, v i ^ 2 ≤ ∑ i, (matrixDef_182 y).map Complex.im i i * v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy.2 i) (sq_nonneg _)
  have h2 : 0 < v ⬝ᵥ (matrixDef_182 y).map Complex.im *ᵥ v :=
    (mul_pos hc (mul_pos hc hpos)).trans_le ((mul_le_mul_of_nonneg_left h1 hc.le).trans (hy.1 v))
  exact h2.trans_eq (sum_eq_lem_2114 _ v)

private def polynomialRingsDef_1186 (M : ℕ) (v : matrixDef_596 g → ℂ) : matrixDef_596 g → ℂ :=
  fun o => o.elim (v none) fun p => v (some p) - ((⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 : ℝ) : ℂ)

private theorem polynomial_rings_eq_lem_4086 (M : ℕ) (v : matrixDef_596 g → ℂ) (p : matrixDef_580 g) :
    (polynomialRingsDef_1186 M v (some p)).im = (v (some p)).im := by
  simp only [polynomialRingsDef_1186, Option.elim_some, Complex.sub_im, Complex.ofReal_im, sub_zero]

private theorem polynomial_rings_eq_lem_4268 (M : ℕ) (v : matrixDef_596 g → ℂ) (p : matrixDef_580 g) :
    ∃ n : ℤ, polynomialRingsDef_1186 M v (some p) = v (some p) + n * (M : ℂ) ^ 2 :=
  ⟨-⌊(v (some p)).re / (M : ℝ) ^ 2⌋, by simp only [polynomialRingsDef_1186, Option.elim_some]; push_cast; ring⟩

private theorem abs_le_lem_1804 {M : ℕ} (hM : 0 < M) (v : matrixDef_596 g → ℂ) (p : matrixDef_580 g) :
    |(polynomialRingsDef_1186 M v (some p)).re| ≤ (M : ℝ) ^ 2 := by
  have hP : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((v (some p)).re / (M : ℝ) ^ 2)) hP.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((v (some p)).re / (M : ℝ) ^ 2)) hP
  have e : (v (some p)).re / (M : ℝ) ^ 2 * (M : ℝ) ^ 2 = (v (some p)).re := div_mul_cancel₀ _ hP.ne'
  have core_arithmetic_eq_of_has_deriv_lem_2 : (polynomialRingsDef_1186 M v (some p)).re =
      (v (some p)).re - ⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 := by
    simp only [polynomialRingsDef_1186, Option.elim_some, Complex.sub_re, Complex.ofReal_re]
  rw [core_arithmetic_eq_of_has_deriv_lem_2, abs_le]
  constructor <;> nlinarith

private theorem polynomial_rings_mem_lem_190 (M : ℕ) {v : matrixDef_596 g → ℂ} (core_arithmetic_eq_lem_15176 : v ∈ absDef_104 g) :
    polynomialRingsDef_1186 M v ∈ absDef_104 g := by
  have hv' : Siegel (matrixDef_182 v) := core_arithmetic_eq_lem_15176
  change Siegel (matrixDef_182 (polynomialRingsDef_1186 M v))
  exact ⟨matrix_exists_lem_10 _, by rw [polynomial_rings_eq_lem_2350 (polynomial_rings_eq_lem_4086 M v)]; exact hv'.2⟩

private theorem norm_eventually_of_tendsto_lem_2 {e : ℕ → ℕ → ℂ} {u : ℕ → ℂ} {E : ℕ → ℂ} {d : ℕ}
    (hrel : ∀ n, ∑ j ∈ Finset.range (d + 1), e n j * u n ^ j = 0)
    (he : ∀ j, Tendsto (fun n => e n j) atTop (𝓝 (E j))) (hE : E 0 ≠ 0) {R : ℝ}
    (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ R) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L ≤ ‖u n‖ := by
  set R' := max R 0
  set K := ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j + 1
  have hR' : 0 ≤ R' := le_max_right _ _
  have hK0 : 0 < K := by positivity
  have h_step_hyp_4904 : 0 < ‖E 0‖ := norm_pos_iff.2 hE
  refine ⟨‖E 0‖ / 2 / K, by positivity, ?_⟩
  have hb : ∀ᶠ n in atTop, ∀ j ∈ Finset.range d, ‖e n (j + 1)‖ ≤ ‖E (j + 1)‖ + 1 :=
    (eventually_all_finset _).2 fun j _ =>
      ((he (j + 1)).norm.eventually_lt_const (lt_add_one _)).mono fun n h => h.le
  have h0 : ∀ᶠ n in atTop, ‖E 0‖ / 2 < ‖e n 0‖ := (he 0).norm.eventually_const_lt (by linarith)
  filter_upwards [hu, hb, h0] with n h_nat_deg_hyp_74 core_arithmetic_prop_lem_3428 h_eq_zero_hyp_120
  have hsplit := hrel n
  rw [Finset.sum_range_succ', pow_zero, mul_one] at hsplit
  have heq : e n 0 = -(u n * ∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j) := by
    rw [Finset.mul_sum, eq_neg_iff_add_eq_zero, add_comm, ← hsplit]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ ≤ K := by
    calc _ ≤ ∑ j ∈ Finset.range d, ‖e n (j + 1)‖ * ‖u n‖ ^ j :=
          (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul, norm_pow]))
      _ ≤ ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j :=
          Finset.sum_le_sum fun j hj => mul_le_mul (core_arithmetic_prop_lem_3428 j hj)
            (pow_le_pow_left₀ (norm_nonneg _) (h_nat_deg_hyp_74.trans (le_max_left _ _)) j) (by positivity) (by positivity)
      _ ≤ K := le_add_of_nonneg_right zero_le_one
  rw [div_le_iff₀ hK0]
  calc ‖E 0‖ / 2 ≤ ‖e n 0‖ := h_eq_zero_hyp_120.le
    _ = ‖u n‖ * ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ := by rw [heq, norm_neg, norm_mul]
    _ ≤ ‖u n‖ * K := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)


theorem PolynomialRingsNs1976.tendsto_exists_of_mvpoly_poly_lem {M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) :
    ∀ N : PolynomialRingsNs1976 g M, ∃ δ₀ : MvPolynomial (matrixDef_596 g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : matrixDef_596 g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → absDef_104 g,
        Filter.Tendsto (fun k i => (N.sum_eq_lem_32 i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : absDef_104 g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ polynomialRingsDef_704 g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  have hc := hL.core_arithmetic_lt_lem_192
  have prop_fld_1538 := hL.nat_deg_exists_lem_2
  have h4 := hL.core_arithmetic_le_lem_490
  have h_step_hyp_26672 : CoreArithmeticNs2814 g M c := hL.core_arithmetic_prop_lem_2412 le_rfl
  have hdom := norm_le_of_matrix_lem_36 prop_fld_1538 hL.core_arithmetic_eq_lem_1726
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 / 2 := ⟨_, rfl⟩
  have h_le_hyp_10350 : 0 < c₀ := by rw [hc₀]; norm_num
  have halg := PolynomialRingsNs1976.matrix_linear_mem_lem_1660 hL
  obtain ⟨CoreArithmeticNs3552, c', hc', matrix_linear_mem_lem_1702⟩ := exp_norm_le_of_matrix_lem_16 g hc
  intro N
  obtain ⟨t₀, ht₀⟩ := abs_eq_lem_376 (g := g)
  obtain ⟨σ₀, h_step_hyp_41162, h_step_hyp_45858⟩ := complex_analytic_ne_zero_of_matrix_lem prop_fld_1538 h4 ht₀
  obtain ⟨χ, hχ⟩ : ∃ χ : combinatoricsGraphDef_64 g, χ = ∏ s, matrixSumMatrixDef_10 M (σ₀ s) := ⟨_, rfl⟩
  have h_le_hyp_8654 : χ ≠ 0 := by
    obtain ⟨x₁, hx₁, hκ⟩ := combinatorics_graph_eq_of_matrix_lem_146 ht₀ 1
    intro h0
    have h1 : χ.1 x₁ = prodMatrixDef_2 M (IsMatrixSumLePred2 t₀) σ₀ := by
      rw [hχ, prod_mem_lem_58, prodMatrixDef_2]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [combinatorics_graph_eq_lem_210, hκ, hx₁, one_mul]
    rw [h0] at h1
    exact h_step_hyp_45858 h1.symm
  have h_step_hyp_27480 : χ ∈ polynomialRingsDef_704 g M :=
    hχ ▸ prod_mem fun s _ => Algebra.subset_adjoin (matrix_linear_mem_lem_1004 M (σ₀ s))
  obtain ⟨q, polynomial_rings_eq_lem_1442, hq⟩ := (halg N χ h_step_hyp_27480).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero h_le_hyp_8654)
  have hP : ∀ j, ∃ P : MvPolynomial (matrixDef_596 g) ℂ, MvPolynomial.aeval N.sum_eq_lem_32 P = (q.coeff j : combinatoricsGraphDef_64 g) := by
    intro j
    exact (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval ℂ N.sum_eq_lem_32).le (q.coeff j).2)
  choose P hP using hP
  refine ⟨P 0, fun h0 => polynomial_rings_eq_lem_1442 (Subtype.ext ?_), fun w₀ hw₀ x hx => ?_⟩
  · rw [← hP 0, h0, map_zero]
    rfl
  have hrel : ∀ n, ∑ j ∈ Finset.range (q.natDegree + 1),
      MvPolynomial.eval (fun i => (N.sum_eq_lem_32 i).1 (x n)) (P j) * χ.1 (x n) ^ j = 0 := by
    intro n
    have h1 : MatrixLinearNs2920.value_2 (x n) (Polynomial.aeval χ q) = 0 := by rw [hq, map_zero]
    rw [Polynomial.aeval_eq_sum_range, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow, ← hP j]
    change _ = (MvPolynomial.aeval N.sum_eq_lem_32 (P j)).1 (x n) * χ.1 (x n) ^ j
    rw [mvpoly_poly_eq_lem_1842]
  have he : ∀ j, Tendsto (fun n => MvPolynomial.eval (fun i => (N.sum_eq_lem_32 i).1 (x n)) (P j)) atTop
      (𝓝 (MvPolynomial.eval w₀ (P j))) := fun j => ((MvPolynomial.continuous_eval (P j)).tendsto w₀).comp hx
  obtain ⟨h_step_hyp_5712, h_step_hyp_26616⟩ := N.norm_le_lem_724
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max h_step_hyp_5712 0 * (‖w₀‖ + 1) := ⟨_, rfl⟩
  have h_ne_zero_hyp_1368 : 0 ≤ A := hA ▸ mul_nonneg (le_max_right _ _) (by positivity)
  have hθ : ∀ᶠ n in atTop, ‖fun a => (matrixSumMatrixDef_10 M a).1 (x n)‖ ≤ A :=
    (hx.norm.eventually_lt_const (lt_add_one _)).mono fun n hn => hA ▸
      (h_step_hyp_26616 (x n)).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hn.le (le_max_right _ _)))
  have h_step_hyp_4086 : ∀ y : absDef_104 g,
      ‖χ.1 y‖ ≤ ‖fun a => (matrixSumMatrixDef_10 M a).1 y‖ ^ Fintype.card (CoreArithmeticNs3768 g 2) := by
    intro y
    rw [hχ, prod_mem_lem_58, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ =>
      norm_le_pi_norm (fun a => (matrixSumMatrixDef_10 M a).1 y) (σ₀ s)
  obtain ⟨L, hL, h_le_hyp_7124⟩ := norm_eventually_of_tendsto_lem_2 (e := fun n j => MvPolynomial.eval (fun i => (N.sum_eq_lem_32 i).1 (x n)) (P j))
    (u := fun n => χ.1 (x n)) (E := fun j => MvPolynomial.eval w₀ (P j)) hrel he hw₀
    (hθ.mono fun n hn => (h_step_hyp_4086 (x n)).trans (pow_le_pow_left₀ (norm_nonneg _) hn _))
  choose h_step_hyp_21710 h_log_eq_hyp_44 using fun n => h_step_hyp_26672 _ (x n).2
  have hSn : ∀ n, CombinatoricsGraphNs200 c (matrixDef_182 ((h_step_hyp_21710 n).map (x n).1)) := fun n => by
    rw [(h_step_hyp_21710 n).prop_fld_2376 (x n)]
    exact h_log_eq_hyp_44 n
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (A / c₀) ^ Fintype.card (CoreArithmeticNs3768 g 2) * CoreArithmeticNs3552 := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = -Real.log (L / K) / c' := ⟨_, rfl⟩
  have h_step_hyp_58940 : ∀ n, ‖fun a => (matrixSumMatrixDef_10 M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      ‖(h_step_hyp_21710 n).map (x n).1 none‖ ≤ A / c₀ ∧ matrixSumMatrixDef_2 (matrixDef_182 ((h_step_hyp_21710 n).map (x n).1)) ≤ T₀ := by
    intro n hAn h_le_hyp_7124
    obtain ⟨a, ha⟩ := hdom _ (hSn n)
    rw [← hc₀] at ha
    have hκ : ‖(h_step_hyp_21710 n).map (x n).1 none‖ ≤ A / c₀ := by
      rw [le_div_iff₀ h_le_hyp_10350]
      have h1 := norm_eq_lem_176 (h_step_hyp_21710 n) (x n) ((h_step_hyp_21710 n).perm.symm a)
      rw [Equiv.apply_symm_apply, ← (h_step_hyp_21710 n).prop_fld_2376 (x n)] at h1
      calc ‖(h_step_hyp_21710 n).map (x n).1 none‖ * c₀ ≤
            ‖(h_step_hyp_21710 n).map (x n).1 none‖ * ‖matrixDef_668 M (matrixDef_182 ((h_step_hyp_21710 n).map (x n).1)) a‖ :=
            mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ = ‖(matrixSumMatrixDef_10 M ((h_step_hyp_21710 n).perm.symm a)).1 (x n)‖ := h1.symm
        _ ≤ ‖fun a => (matrixSumMatrixDef_10 M a).1 (x n)‖ := norm_le_pi_norm (fun a => (matrixSumMatrixDef_10 M a).1 (x n)) _
        _ ≤ A := hAn
    refine ⟨hκ, ?_⟩
    obtain ⟨σ', hσ'⟩ : ∃ σ' : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M,
        σ' = fun s => (h_step_hyp_21710 n).perm (σ₀ ((h_step_hyp_21710 n).val_fld_912.symm s)) := ⟨_, rfl⟩
    have h_step_hyp_53496 : CombinatoricsGraphNs862 σ' := fun s => by
      have h1 := (h_step_hyp_21710 n).prop_fld_594 _ _ (h_step_hyp_41162 ((h_step_hyp_21710 n).val_fld_912.symm s))
      rw [Equiv.apply_symm_apply] at h1
      rw [hσ']
      exact h1
    have h_eq_hyp_7608 : ‖χ.1 (x n)‖ = ‖(h_step_hyp_21710 n).map (x n).1 none‖ ^ Fintype.card (CoreArithmeticNs3768 g 2) *
        ‖prodMatrixDef_2 M (matrixDef_182 ((h_step_hyp_21710 n).map (x n).1)) σ'‖ := by
      rw [hχ, prod_mem_lem_58, norm_prod, prodMatrixDef_2, norm_prod, (h_step_hyp_21710 n).prop_fld_2376 (x n), hσ']
      simp only [norm_eq_lem_176 (h_step_hyp_21710 n) (x n)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      congr 1
      exact (Equiv.prod_comp (h_step_hyp_21710 n).val_fld_912.symm fun s =>
        ‖matrixDef_668 M ((h_step_hyp_21710 n).act (matrixDef_182 (x n).1)) ((h_step_hyp_21710 n).perm (σ₀ s))‖).symm
    have hLK : L ≤ K * Real.exp (-c' * matrixSumMatrixDef_2 (matrixDef_182 ((h_step_hyp_21710 n).map (x n).1))) := by
      calc L ≤ ‖χ.1 (x n)‖ := h_le_hyp_7124
        _ = _ := h_eq_hyp_7608
        _ ≤ (A / c₀) ^ Fintype.card (CoreArithmeticNs3768 g 2) *
              (CoreArithmeticNs3552 * Real.exp (-c' * matrixSumMatrixDef_2 (matrixDef_182 ((h_step_hyp_21710 n).map (x n).1)))) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hκ _) (matrix_linear_mem_lem_1702 M prop_fld_1538 h4 _ (hSn n) σ' h_step_hyp_53496) (norm_nonneg _)
              (pow_nonneg (div_nonneg h_ne_zero_hyp_1368 h_le_hyp_10350.le) _)
        _ = _ := by rw [hK, mul_assoc]
    have hK0 : 0 < K := by
      by_contra hK0
      replace hK0 := not_lt.1 hK0
      nlinarith [Real.exp_pos (-c' * matrixSumMatrixDef_2 (matrixDef_182 ((h_step_hyp_21710 n).map (x n).1)))]
    have diff_on_diff_exists_lem_8 : Real.log (L / K) ≤ -c' * matrixSumMatrixDef_2 (matrixDef_182 ((h_step_hyp_21710 n).map (x n).1)) := by
      rw [Real.log_le_iff_le_exp (div_pos hL hK0), div_le_iff₀ hK0, mul_comm]
      exact hLK
    rw [hT₀, le_div_iff₀ hc']
    calc matrixSumMatrixDef_2 (matrixDef_182 ((h_step_hyp_21710 n).map (x n).1)) * c' =
          -(-c' * matrixSumMatrixDef_2 (matrixDef_182 ((h_step_hyp_21710 n).map (x n).1))) := by ring
      _ ≤ -Real.log (L / K) := neg_le_neg diff_on_diff_exists_lem_8
  obtain ⟨y, hy⟩ : ∃ y : ℕ → matrixDef_596 g → ℂ, ∀ n, y n = polynomialRingsDef_1186 M ((h_step_hyp_21710 n).map (x n).1) :=
    ⟨_, fun _ => rfl⟩
  have h_mem_hyp_1954 : ∀ n, y n ∈ absDef_104 g := fun n => by
    rw [hy n]
    exact polynomial_rings_mem_lem_190 M ((h_step_hyp_21710 n).mapsTo (x n).2)
  obtain ⟨CombinatoricsGraphNs72, h_step_hyp_31214⟩ : ∃ CombinatoricsGraphNs72 : ℝ, CombinatoricsGraphNs72 = A / c₀ + (M : ℝ) ^ 2 + |T₀| / c := ⟨_, rfl⟩
  have h_step_hyp_34548 : 0 ≤ A / c₀ := div_nonneg h_ne_zero_hyp_1368 h_le_hyp_10350.le
  have h_mem_hyp_1064 : 0 ≤ |T₀| / c := div_nonneg (abs_nonneg _) hc.le
  have hyb : ∀ n, ‖fun a => (matrixSumMatrixDef_10 M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      y n ∈ Metric.closedBall 0 CombinatoricsGraphNs72 := by
    intro n hAn h_le_hyp_7124
    obtain ⟨hκ, hT⟩ := h_step_hyp_58940 n hAn h_le_hyp_7124
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by rw [h_step_hyp_31214]; positivity)]
    intro o
    cases o with
    | none =>
      rw [hy n]
      calc ‖polynomialRingsDef_1186 M ((h_step_hyp_21710 n).map (x n).1) none‖ = ‖(h_step_hyp_21710 n).map (x n).1 none‖ := rfl
        _ ≤ A / c₀ := hκ
        _ ≤ CombinatoricsGraphNs72 := by
          rw [h_step_hyp_31214, add_assoc]
          exact le_add_of_nonneg_right (by positivity)
    | some p =>
      rw [hy n]
      calc ‖polynomialRingsDef_1186 M ((h_step_hyp_21710 n).map (x n).1) (some p)‖ ≤
            |(polynomialRingsDef_1186 M ((h_step_hyp_21710 n).map (x n).1) (some p)).re| +
              |(polynomialRingsDef_1186 M ((h_step_hyp_21710 n).map (x n).1) (some p)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (M : ℝ) ^ 2 + |T₀| / c := by
          refine add_le_add (abs_le_lem_1804 prop_fld_1538 _ p) ?_
          rw [polynomial_rings_eq_lem_4086]
          exact (abs_le_lem_1966 hc (hSn n) p).trans
            (div_le_div_of_nonneg_right (hT.trans (le_abs_self _)) hc.le)
        _ ≤ CombinatoricsGraphNs72 := by
          rw [h_step_hyp_31214, add_assoc]
          exact le_add_of_nonneg_left h_step_hyp_34548
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨key, h_eq_hyp_322⟩ := Finite.exists_infinite_fiber fun n => (h_step_hyp_21710 n).zmodDef_376
  have hinf : {n | (h_step_hyp_21710 n).zmodDef_376 = key}.Infinite := Set.infinite_coe_iff.1 h_eq_hyp_322
  obtain ⟨φ₁, hφ₁, h_step_hyp_39498⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 hinf)
  have h_step_hyp_50286 : ∀ k, (h_step_hyp_21710 (φ₁ k)).zmodDef_376 = (h_step_hyp_21710 (φ₁ 0)).zmodDef_376 := fun k => (h_step_hyp_39498 k).trans (h_step_hyp_39498 0).symm
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ n in atTop, y n ∈ Metric.closedBall 0 CombinatoricsGraphNs72 := (hθ.and h_le_hyp_7124).mono fun n hn => hyb n hn.1 hn.2
  obtain ⟨y₀, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_frequently_bounded (x := fun k => y (φ₁ k))
    Metric.isBounded_closedBall (hφ₁.tendsto_atTop.eventually matrix_linear_eq_of_mvpoly_poly_lem_12).frequently
  have hyS : ∀ n, y n ∈ IsContAbsSumLePred c := by
    intro n
    have hS := hSn n
    have core_arithmetic_eq_of_has_deriv_lem : (matrixDef_182 (y n)).map Complex.im = (matrixDef_182 ((h_step_hyp_21710 n).map (x n).1)).map Complex.im :=
      polynomial_rings_eq_lem_2350 fun p => by rw [hy n, polynomial_rings_eq_lem_4086]
    refine ⟨fun v => ?_, fun j => ?_⟩ <;> rw [core_arithmetic_eq_of_has_deriv_lem]
    · exact hS.2.1 v
    · exact hS.2.2.1 j
  have hy₀ : y₀ ∈ absDef_104 g := polynomial_rings_prop_lem_614 hc
    ((closed_matrix_eq_lem c).mem_of_tendsto hlim (Eventually.of_forall fun k => hyS _))
  obtain ⟨x₀, hx₀, mvpoly_poly_coeff_eq_lem_106⟩ := (h_step_hyp_21710 (φ₁ 0)).surjOn hy₀
  refine ⟨⟨x₀, hx₀⟩, φ₁ ∘ ψ, hφ₁.comp hψ, fun F hF => ?_⟩
  obtain ⟨F', h_step_hyp_21844, hF'⟩ := (h_step_hyp_21710 (φ₁ 0)).polynomial_rings_exists_lem_434 hF
  have h_eq_hyp_978 := polynomial_rings_prop_lem_1414 prop_fld_1538 h_step_hyp_21844
  have zmodDef_48 : ∀ k, F.1 (x ((φ₁ ∘ ψ) k)) = F'.1 ⟨y (φ₁ (ψ k)), h_mem_hyp_1954 _⟩ := by
    intro k
    rw [← hF', MatrixLinearNs1210.polynomial_rings_eq_lem_3278 prop_fld_1538 (h_step_hyp_50286 (ψ k)).symm h_step_hyp_21844]
    change F'.1 ⟨(h_step_hyp_21710 (φ₁ (ψ k))).map (x (φ₁ (ψ k))).1, (h_step_hyp_21710 (φ₁ (ψ k))).mapsTo (x (φ₁ (ψ k))).2⟩ = _
    refine (h_eq_hyp_978.polynomial_rings_eq_lem_1730 prop_fld_1538.ne' ?_ fun p => ?_).symm
    · change y (φ₁ (ψ k)) none = _
      rw [hy]
      rfl
    · change ∃ n : ℤ, y (φ₁ (ψ k)) (some p) = _
      rw [hy]
      exact polynomial_rings_eq_lem_4268 M _ p
  have h_step_hyp_7670 : F.1 ⟨x₀, hx₀⟩ = F'.1 ⟨y₀, hy₀⟩ := by
    rw [← hF']
    change F'.1 ⟨(h_step_hyp_21710 (φ₁ 0)).map x₀, (h_step_hyp_21710 (φ₁ 0)).mapsTo hx₀⟩ = _
    exact congrArg F'.1 (Subtype.ext mvpoly_poly_coeff_eq_lem_106)
  rw [h_step_hyp_7670]
  refine (tendsto_congr zmodDef_48).2 ?_
  exact ((MatrixLinearNs2920.cont_eq_lem_16 F').tendsto _).comp
    ((tendsto_subtype_rng (f := fun k => (⟨y (φ₁ (ψ k)), h_mem_hyp_1954 _⟩ : absDef_104 g)) (x := ⟨y₀, hy₀⟩)).2 hlim)


theorem PolynomialRingsNs1976.tendsto_exists_of_mvpoly_poly_lem_2 (h : IsMatrixLinearExistsPred10) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ N : PolynomialRingsNs1976 g M, ∃ δ₀ : MvPolynomial (matrixDef_596 g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : matrixDef_596 g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → absDef_104 g,
        Filter.Tendsto (fun k i => (N.sum_eq_lem_32 i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : absDef_104 g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ polynomialRingsDef_704 g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  obtain ⟨c, M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_1884 h g
  exact ⟨M₀, fun M hM prop_fld_1538 h4 =>
    PolynomialRingsNs1976.tendsto_exists_of_mvpoly_poly_lem (h_step_hyp_8892 M hM prop_fld_1538 h4)⟩

end Arithmetic2.AbelianHeights
