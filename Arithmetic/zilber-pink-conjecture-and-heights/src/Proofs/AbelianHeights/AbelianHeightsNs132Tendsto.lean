import Proofs.AbelianHeights.OneSystemPolynomialRingsNs308
import Proofs.MatrixLinear.MatrixLinearNs1842WittSubspaceNs680
import Proofs.CombinatoricsGraph.GCombinatoricsGraphEq

set_option autoImplicit false

noncomputable section
namespace AbelianHeightsNs132
open NumberField Module

def tendstoDef (G : ℕ → ℕ) : WittSubspaceNs1178.One.PolynomialRingsNs308 := fun n F _ _ =>
  ((G n * (3 * (G n).factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F)

theorem discr_finrank_log_le_lem (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

section
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612

theorem abs_le_lem_1788 (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * artinGaloisDef_10 B F ≤
    ((B * (3 * B.factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have h0 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [div_le_iff₀ (by linarith), Real.exp_add, Real.exp_log d0] at h0
  have h1 := mul_le_mul_of_nonneg_right (h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) d0.le) (by linarith))) d0.le
  have h2 := mul_le_mul_of_nonneg_right f1 (discr_finrank_log_le_lem F)
  have h3 : finrank ℚ F * discrFinrankLogDef_4 F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [artinGaloisDef_10, mul_left_comm, Nat.cast_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast
  linarith [discr_finrank_log_le_lem F]

theorem abelian_heights_eq_lem_2694 {G : ℕ → ℕ} (h : ExplicitInequalities.PolynomialRingsNs780 G) : WittSubspaceNs1178.One.IsMvpolyPolyMatrixNeZeroPred14 G (tendstoDef G) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 => (h n σ ν B β ρ h1 h2 F x v ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (abs_le_lem_1788 _ F))

end

open MatrixLinearNs2372 MatrixLinearNs2372.N OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs1842

def constantSizeC (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  IsAbsExistsPred4 G g * (CombinatoricsGraphNs334.abelianHeightsDef_44 (CoreArithmeticNs2522.coreArithmeticDef_714 g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (IsAbsExistsPred4 G g), G n * (3 * (G n).factorial)

open CoreArithmeticNs2522 in
theorem matrix_linear_eq_lem_3306 {G : ℕ → ℕ} (h : WittSubspaceNs1178.One.IsMvpolyPolyMatrixNeZeroPred14 G (tendstoDef G)) {g M : ℕ} (M0 : M ≠ 0) (hM : abelianHeightsDef_408 G g ∣ M)
    (k : AlgClosureLoc10) [NumberField k] (z : WittSubspaceNs800 g M k) :
    Height.logHeight z.y / finrank ℚ k ≤ constantSizeC G g M * (discrFinrankLogDef_6 k + finrank ℚ k) := by
  have MatrixLinearNs996 : coreArithmeticDef_1530 g ≠ 0 := by unfold coreArithmeticDef_1530; positivity
  have ArtinGaloisNs2224 : 4 ∣ coreArithmeticDef_1530 g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have convexMeasureDef_642 := discr_finrank_log_le_lem k
  have d1 : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 finrank_pos
  have := combinatorics_graph_le_lem_242 h witt_subspace_ne_zero_lem_184 abelian_heights_eq_lem_2260 witt_subspace_exists_lem_28
    (witt_subspace_prop_lem_376 witt_subspace_ne_zero_lem_184 abelian_heights_eq_lem_2260 witt_subspace_exists_lem_28) (even_iff_two_dvd.2 (dvd_trans (by norm_num) ArtinGaloisNs2224))
    ((matrix_abs_prop_lem g).core_arithmetic_prop_lem_2978 core_arithmetic_eq_lem_21238 abs_eq_lem_796 MatrixLinearNs996) M0 hM
    ((matrix_abs_prop_lem g).combinatorics_graph_prop_lem_1610 core_arithmetic_eq_lem_21238 abs_eq_lem_796 core_arithmetic_eq_lem_9618 core_arithmetic_le_lem_2936 combinatorics_graph_eq_lem_328 (by positivity) M0 ArtinGaloisNs2224
      ((dvd_mul_right _ _).trans hM)) k (fun m => by unfold tendstoDef; positivity) z
  rw [div_le_iff₀ (by linarith), mul_assoc, add_mul, discrFinrankLogDef_6, div_mul_cancel₀ _ (by linarith), constantSizeC, Nat.cast_add, add_mul,
    Nat.cast_sum, Finset.sum_mul]
  refine this.trans (add_le_add ?_ le_rfl)
  rw [← IsAbsExistsPred4]
  push_cast
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

def AbelianHeightsNs470 (g M C : ℕ) : Prop := ∀ τ ∈ absDef_314 g, ∀ (k : AlgClosureLoc10) [NumberField k] (y : MatrixLinearNs1568 g M × MatrixLinearNs1568 g M → k),
  MatrixLinearNs1842.hasDerivDef_8 M ∈ k → (∀ c, (y c : ℂ) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c.1 / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c.2) → ht y ≤ C * (discrFinrankLogDef_6 k + finrank ℚ k)

open MatrixLinearNs2372.SchemeSetting Arithmetic2.AbelianHeights Complex in
theorem card_prop_of_log_height_finrank_lem (h0 : CardStruct) {g M C : ℕ} (hM : 0 < M) (h : ∀ (k : AlgClosureLoc10) [NumberField k] (z : CoreArithmeticNs2522.WittSubspaceNs800 g M k),
    Height.logHeight z.y / finrank ℚ k ≤ C * (discrFinrankLogDef_6 k + finrank ℚ k)) : AbelianHeightsNs470 g M (Fintype.card (MatrixLinearNs1568 g M) ^ 2 * C) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  intro τ hτ k _ Y hζ hY
  have convexMeasureDef_642 : 0 ≤ discrFinrankLogDef_6 k := div_nonneg (discr_finrank_log_le_lem k) (Nat.cast_nonneg _)
  rw [Nat.cast_mul, Nat.cast_pow]
  by_cases n0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ = 0
  · have : Y = 0 := _root_.funext fun c => Subtype.ext (by simp [hY, n0])
    rw [this, ht]
    simp only [Pi.zero_apply, Height.logHeight₁_zero, Finset.sum_const_zero, zero_div]
    positivity
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 n0
  have hc₀ : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 := hc₀
  let y : MatrixLinearNs1568 g M → k := fun c => Y (c, c₀)
  choose n hn using fun i => abelian_heights_eq_lem_888 (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← polynomial_rings_eq_lem_1718]
    refine Eq.trans ?_ (artin_galois_ne_zero_lem_124 1)
    congr 1
    push_cast; field_simp
  have hb := h k ⟨τ, algebraMap k ℂ, fun c => y (complex_analytic_eq_lem_4.symm c) / ζ ^ n (complex_analytic_eq_lem_4.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, CoreArithmeticNs1168.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀, hc₀, _root_.funext fun c => by
      obtain ⟨i, rfl⟩ := complex_analytic_eq_lem_4.surjective c
      have h1 : algebraMap k ℂ (y i) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ := hY (i, c₀)
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := torus_fourier_ne_zero_lem_4 (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : CoreArithmeticNs3768 g M => y (complex_analytic_eq_lem_4.symm c) / ζ ^ n (complex_analytic_eq_lem_4.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (complex_analytic_eq_lem_4 (g := g) (M := M)).symm y]
    refine CoreArithmeticNs2522.log_height_eq_lem_36 fun v c => ?_
    have core_arithmetic_eq_lem_15176 : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, core_arithmetic_eq_lem_15176, one_pow, div_one]
    rfl
  have e : absDef_560 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) = Height.logHeight y / Module.finrank ℚ k := ((h0.1 _ _).1 _ ⟨k, inferInstance, y, _, hc₀,
    fun c => by simpa [hc₀] using (hY (c₀, c₀)).symm.trans (congrArg Subtype.val (congrFun c c₀)),
    fun i => by rw [show (y i : ℂ) = _ from hY (i, c₀), mul_div_cancel₀ _ hc₀],
    (div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne').symm⟩).1
  rw [mul_assoc]
  refine ((h0.1 _ _).2.2.2 k Y n0 hY).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [e, ← he]
  exact hb

theorem AbelianHeightsNs470.mono {g M C C' : ℕ} (h : AbelianHeightsNs470 g M C) (l : C ≤ C') : AbelianHeightsNs470 g M C' := fun τ hτ k _ y h1 h2 =>
  (h τ hτ k y h1 h2).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l)
    (add_nonneg (div_nonneg (discr_finrank_log_le_lem k) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))

open CoreArithmeticNs1418 CoreArithmeticNs1418.G in
theorem card_le_lem_566 {c R g M : ℕ} {G : ℕ → ℕ} (h : CombinatoricsGraphNs618 c G) (hR : ContainsSpecialLinear R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    Fintype.card (MatrixLinearNs1568 g M) ^ 2 * constantSizeC G g M ≤ E 7 R := by
  have h0 := combinatorics_graph_le_lem_1892 h hR hg hc
  have h1 : ∑ n ∈ Finset.range (IsAbsExistsPred4 G g), G n * (3 * (G n).factorial) ≤ E 6 R := up (matrix_linear_eq_lem_192 (k := 4) hR (Le.core_arithmetic_prop_lem_8
    (Le.coreArithmeticDef_56 (by rw [Finset.card_range]; exact up h0)) fun n hn => by
      have := h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)
      repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14))
  have h2 : IsAbsExistsPred4 G g * (CombinatoricsGraphNs334.abelianHeightsDef_44 (CoreArithmeticNs2522.coreArithmeticDef_714 g M (4 * (g + 1).factorial)) + 1) ≤ E 6 R :=
    (Nat.le_add_right _ _).trans (combinatorics_graph_le_lem_2542 h hR hg hM hc).1
  have h3 := core_arithmetic_le_lem_5026 6 hg
  have h4 := core_arithmetic_le_lem_5026 6 hM
  refine matrix_linear_eq_lem_192 (k := 6) hR ?_
  rw [constantSizeC, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14

open CoreArithmeticNs1418 CoreArithmeticNs1418.G in
theorem abelian_heights_prop_lem_188 (h0 : CardStruct) {R g M : ℕ} (hR : ContainsSpecialLinear R) (hg : g ≤ R) (hM : 0 < M) (hR' : M ≤ R) (hd : abelianHeightsDef_408 MatrixLinearNs1754.size g ∣ M) :
    AbelianHeightsNs470 g M (E 7 R) :=
  (card_prop_of_log_height_finrank_lem h0 hM (matrix_linear_eq_lem_3306 (abelian_heights_eq_lem_2694 MatrixLinearNs1754.discr_finrank_log_le_lem_14) hM.ne' hd)).mono (card_le_lem_566 combinatorics_graph_eq_lem_3160 hR hg hR' (combinatorics_graph_le_lem_30 hR))

end AbelianHeightsNs132
