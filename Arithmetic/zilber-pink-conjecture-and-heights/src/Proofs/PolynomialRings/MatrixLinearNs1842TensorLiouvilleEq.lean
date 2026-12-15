import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalyticLePart2
import Proofs.MatrixLinear.MatrixLinearNs1842IdealAbsExists
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)
open MatrixLinearNs2372.CoreArithmeticNs3844
open MatrixLinearNs2372.MatrixLinearNs1428 (ConvexMeasureNs2114)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840 (sum_mem_lem_1990 MatrixLinearStruct178 ZmodStruct6)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {κ κ' : ℝ} {a b c : ArtinGaloisNs1088 g}
theorem tensor_liouville_eq_lem_148 (h : Eqv κ a b) : Eqv κ b a := fun x => (h x).symm
theorem tensor_liouville_eq_lem_122 (h : Eqv κ a b) (h' : Eqv κ' b c) (h0 : 0 ≤ κ) (h1 : 0 ≤ κ') : Eqv (κ * κ') a c := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 h1).trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 h0).trans_eq (by ring))⟩
theorem abs_le_lem_1372 (h : Eqv κ a b) (ha : a ∈ absDef_314 g) (hb : b ∈ absDef_314 g) (e : κ ≤ κ') : Eqv κ' a b := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right e (polynomial_rings_le_lem_764 a ha x)),
    (h x).2.trans (mul_le_mul_of_nonneg_right e (polynomial_rings_le_lem_764 b hb x))⟩
theorem polynomial_rings_prop_lem_428 (matrix_linear_le_lem_506 : IsComplexAnalyticExistsPred14) (h : Eqv κ a b) (ha : a ∈ absDef_314 g) (hb : b ∈ absDef_314 g) (h1 : 1 ≤ κ) (γ : IsMultiplicativeSpectrumPoint g) :
    Eqv κ (arithmeticAction γ.1 a) (arithmeticAction γ.1 b) :=
  let ⟨_, _, E⟩ := matrix_linear_le_lem_506 g; (((E a ha).2.2.2 b hb).2 κ h1 h).2.2.2.1 γ
theorem polynomial_rings_mem_lem_572 (sqrtNormIntegralDef : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) (h : a ∈ absDef_314 g) : arithmeticAction γ.1 a ∈ absDef_314 g ∧ arithmeticAction γ⁻¹.1 (arithmeticAction γ.1 a) = a := by
  have h1 := ((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 γ).1).2 a h
  have e : combinatoricsGraphDef_32 γ⁻¹.1 * combinatoricsGraphDef_32 γ.1 = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    ((congrArg (fun x : IsMultiplicativeSpectrumPoint g => combinatoricsGraphDef_32 x.1) (inv_mul_cancel γ)).trans (Matrix.map_one _ Int.cast_zero Int.cast_one))
  rw [(sqrtNormIntegralDef g).1, (sqrtNormIntegralDef g).1, ← h1.2.2 _ ((sqrtNormIntegralDef g).2.1 γ⁻¹).1, e]
  exact ⟨h1.1, ((sqrtNormIntegralDef g).2.2.1 a).1⟩
end
theorem artin_galois_le_lem_50 {m n E : Type} [Norm E] {A : Matrix m n E} {B B' : ℝ} (h : AbelianHeightsNs314 B A) (e : B ≤ B') : AbelianHeightsNs314 B' A :=
  fun p q => (h p q).trans e
theorem polynomial_rings_prop_of_matrix_lem_28 {R : Type} [Zero R] {m n : ℕ} {P : R → Prop} {A B : Matrix (Fin m) (Fin n) R} (h0 : P 0)
    (hA : ∀ a b, P (A a b)) (hB : ∀ a b, P (B a b)) (a b) : P (IsIdealAbsExistsPred A B a b) := by
  simp only [IsIdealAbsExistsPred, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b
  exacts [hA a b, h0, h0, hB a b]
theorem abs_le_lem_456 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ absDef_574 g r, ∀ (lam B : ℝ)
    (γ : IsMultiplicativeSpectrumPoint (g + r)), MatrixLinearNs1276 γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ absDef_314 (g + r) → AbelianHeightsNs314 B (matrixLinearDef_1292 (arithmeticAction γ.1 T)) →
    AbelianHeightsNs314 (B ^ c) (artinGaloisDef_132 (arithmeticAction γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, H⟩ := abs_le_lem_1738 l1 abelian_heights_eq_lem_2914 val_fld_1812 g r
  refine ⟨c, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 hγ hT
  have := (polynomial_rings_mem_lem_572 sqrtNormIntegralDef γ h3).1
  rw [up, a3 _ (matrix_linear_eq_lem_5962 _)] at this ⊢
  exact H _ a1 lam B h1 h2 (matrix_linear_eq_lem_3258 this) h4
theorem polynomial_rings_le_lem_958 (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) : ∃ c : ℕ, ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : ∀ i : {X : ℝ // 2 ≤ X}, 2 ≤ i.1 := fun i => i.2
  have x := ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB
  have w := x.pow hB c₁
  have y := (((ArtinGaloisNs42.const hB (c₂ : ℝ)).mul (((((x.add hB w).pow hB c₀).add hB (x.mul w))).add hB (ArtinGaloisNs42.const hB 1))).add hB
    ((ArtinGaloisNs42.const hB 4).mul ((w.add hB ((ArtinGaloisNs42.const hB 2).mul x)).add hB (ArtinGaloisNs42.const hB 2)))).add hB (ArtinGaloisNs42.const hB C)
  obtain ⟨c, hc⟩ := (ArtinGaloisNs42.const hB 2).mul (y.add hB (y.pow hB c₄))
  exact ⟨c, fun X Y hX e => e ▸ (le_abs_self _).trans (hc ⟨X, hX⟩)⟩
theorem sum_eq_lem_1124 {t : ℝ} {n : ℕ} (h : 2 * t ≤ n) : Real.exp t ≤ 2 ^ n := by
  have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
  calc Real.exp t ≤ Real.exp (n * (1 / 2)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 2 ^ n := by rw [Real.exp_nat_mul]; gcongr; linarith
theorem tendsto_mem_lem {β : ℂ → ArtinGaloisNs1088 (g + r)} {b : ArtinGaloisNs1088 (g + r)} (lam : ℝ) (h : IsTendstoMemPred β b)
    (hβ : ∀ u ∈ MatrixLinearNs4, up lam (β u) ∈ absDef_314 (g + r)) : up (lam + 1) b ∈ absDef_314 (g + r) ∧
      Tendsto (fun y : ℝ => mvpolyPolySuppDef_10 (up (lam + 1) (β (y * I)))) atTop (𝓝 (mvpolyPolySuppDef_10 (up (lam + 1) b))) := by
  refine ⟨convex_measure_lt_lem_304 h.1 fun x => ?_, ?_⟩
  · have c1 : Continuous fun T : ArtinGaloisNs1088 (g + r) => x ⬝ᵥ (up lam T).map im *ᵥ x :=
      continuous_const.dotProduct (((continuous_id.add continuous_const).matrix_map continuous_im).matrix_mulVec
        continuous_const)
    refine ge_of_tendsto ((c1.tendsto b).comp h.2) ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact matrix_linear_eq_lem_3258 (hβ _ (by simpa [MatrixLinearNs4] using hy)) x
  · have c1 : Continuous fun T : ArtinGaloisNs1088 (g + r) => mvpolyPolySuppDef_10 (up (lam + 1) T) :=
      continuous_pi fun p => (continuous_id.add continuous_const).matrix_elem p.1.1 p.1.2
    exact (c1.tendsto b).comp h.2

section
variable {d e : Type} [Fintype d] [Fintype e] {c₀ : ℕ} {X : ℝ} {h : MvPolynomial d ℤ} {S : Set (WittSubspaceNs134 (SchemesCurvesNs400 g r) d e)}
  {Γ : Subgroup (IsMultiplicativeSpectrumPoint (SchemesCurvesNs400 g r))} {ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint (g + r)} (IsNormLePred22 : ConvexMeasureNs1758 c₀ X h S Γ ρ)
include IsNormLePred22
theorem polynomial_rings_mem_lem_562 (val_fld_146 : IsMatrixLinearIffPred48) {p} (hp : p ∈ S) (j : Bool) : norm_abs_exists_lem_4 j p.2.1 ∈ absDef_574 g r := by
  have := ((val_fld_146 g r g r).1 _ _).1.1 ((IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).2 ▸ (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).1)
  cases j
  exacts [this.1, this.2]
theorem polynomial_rings_eq_lem_5176 (val_fld_146 : IsMatrixLinearIffPred48) (γ : Γ) : MatrixLinearNs1276 (g := g + g) (r := r + r) γ.1 := by
  obtain ⟨δ, h1, h2, -⟩ := (val_fld_146 g r g r).2.1 _ _ ((IsNormLePred22.grp γ).2.2 false) ((IsNormLePred22.grp γ).2.2 true)
  rwa [show γ.1 = δ from Subtype.ext ((IsNormLePred22.grp γ).1.trans h2.symm)]
theorem polynomial_rings_mem_lem_406 (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (γ : Γ) {p} (hp : p ∈ S) : sym (complexAnalyticDef_36 γ.1 p.2.1) = arithmeticAction γ.1.1 (sym p.2.1) :=
  ((h_step_hyp_16924 _ p.2.1).2 γ.1 ((IsNormLePred22.polynomial_rings_iff_lem_290.mem p hp).2 _ γ.2)).2.1
theorem polynomial_rings_eq_lem_2846 (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (val_fld_146 : IsMatrixLinearIffPred48) (γ : Γ) {p} (hp : p ∈ S) (j : Bool) :
    norm_abs_exists_lem_4 j (complexAnalyticDef_36 γ.1 p.2.1) = arithmeticAction (ρ j γ).1 (norm_abs_exists_lem_4 j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (val_fld_146 g r g r).2.1 _ _ ((IsNormLePred22.grp γ).2.2 false) ((IsNormLePred22.grp γ).2.2 true)
  have h2 := h _ (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp false) _ (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp true)
  rw [← (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).2, e, ← (IsNormLePred22.grp γ).1, ← polynomial_rings_mem_lem_406 IsNormLePred22 h_step_hyp_16924 γ hp] at h2
  ext a b
  rw [norm_abs_exists_lem_4, h2, submatrix_apply, matrix_linear_eq_lem_4458]; cases j <;> rfl
theorem polynomial_rings_eq_lem_3568 (j : Bool) (γ : Γ) : TensorLiouvilleNs68 4 (ρ j γ).1 1 := by
  have := matrix_linear_prop_of_inj_lem_24 (inj_lt_lem_36 j) (IsNormLePred22.grp γ).2.1
  rwa [(IsNormLePred22.grp γ).1, show (matrixLinearDef_806 (ρ false γ).1 (ρ true γ).1).submatrix (Sum.map (primeDef_258 j) (primeDef_258 j)) (Sum.map (primeDef_258 j) (primeDef_258 j)) =
    (ρ j γ).1 by ext p q; rw [submatrix_apply, matrix_linear_eq_lem_9808]; cases j <;> rfl] at this
theorem polynomial_rings_prop_of_exp_norm_lem (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_146 : IsMatrixLinearIffPred48) {p} (hp : p ∈ S) {R : ℝ} (h1 : 1 ≤ R) (h2 : ‖p.1‖ ≤ Real.exp R) :
    up (g := g + g) (r := r + r) (X * R) (sym p.2.1) ∈ absDef_314 (SchemesCurvesNs400 g r) ∧ ∀ j, up (X * R) (norm_abs_exists_lem_4 j p.2.1) ∈ absDef_314 (g + r) := by
  refine ⟨(matrix_linear_iff_lem_258 abelian_heights_eq_lem_2914 (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).1 _).2 ?_, fun j => (matrix_linear_iff_lem_258 abelian_heights_eq_lem_2914 (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp j) _).2 (IsNormLePred22.low p hp R h1 h2 j)⟩
  rw [(IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).2, matrix_linear_eq_lem_11180 (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp false) (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp true), matrix_linear_prop_lem_1958 _ _ im rfl, ← matrix_eq_zero_lem_276 (m := r),
    matrix_abs_lt_lem_8, matrix_abs_lt_lem_70]
  exact (matrix_linear_eq_of_matrix_lem_876 (IsNormLePred22.low p hp R h1 h2 false) (IsNormLePred22.low p hp R h1 h2 true)).submatrix finSumFinEquiv.symm.injective

theorem polynomial_rings_exists_lem_196 (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (cont_sum_eq_lem_2 : IsComplexAnalyticExistsPred12) (matrix_det_le_of_cont_lem : MatrixLinearNs1428.IsComplexAnalyticExistsPred48) (ht : IsComplexAnalyticExistsPred28)
    (linear_recurrence_eq_lem_844 : MatrixLinearNs1428.MatrixLinearNs2844) (mon : MatrixLinearNs1428.IsMatrixLinearNeZeroPred52) (val_fld_2452 : MatrixLinearNs1428.IsComplexAnalyticIffPred10) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_146 : IsMatrixLinearIffPred48) (h_step_hyp_55196 : IsMvpolyPolyExpExistsPred) :
    (∃ π, AbelianHeightsStruct12 ρ π (mvpoly_poly_ideal_eq_zero_lem_18 S)) ∧ (∃ π : Γ →* IsMultiplicativeSpectrumPoint (g + g), (∀ γ, (π γ).1 = artin_galois_mem_lem_1100 (g := g + g) (r := r + r) γ.1.1) ∧
      ConvexMeasureNs1988 (fun _ => π) ((fun (T : ArtinGaloisNs1088 ((g + g) + (r + r))) _ => tau_2 T) '' ((fun p => sym p.2.1) '' S))) ∧
    ∀ p ∈ S, ∀ q ∈ S, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y : AbelianHeightsNs14 ((g + g) + (r + r)) ℚ, IsTensorLiouvilleExistsPred10 Y →
      (matrixLinearDef_1292 (sym p.2.1) - matrixLinearDef_1292 (sym q.2.1)) * OptimalSubvarieties.toC Y - OptimalSubvarieties.toC Y * (matrixLinearDef_1292 (sym p.2.1) - matrixLinearDef_1292 (sym q.2.1)) =
        ∑ i, c i • OptimalSubvarieties.toC (combinatoricsGraphDef_32 (γ i).1.1 * Y * combinatoricsGraphDef_32 (γ i)⁻¹.1.1 - Y) := by
  choose π hπ using fun j => matrix_linear_eq_lem_12046 log_sum_prod_exists_lem (ρ j) fun γ => (IsNormLePred22.grp γ).2.2 j
  obtain ⟨π₂, hπ₂⟩ := matrix_linear_eq_lem_12046 (g := g + g) (r := r + r) log_sum_prod_exists_lem Γ.subtype (polynomial_rings_eq_lem_5176 IsNormLePred22 val_fld_146)
  let Z : ConvexMeasureNs2114 S Γ (g + g) := ⟨core_arithmetic_eq_lem_2602 (Fin.castAdd (r + r)), π₂,
    fun p hp => ⟨cont_eq_lem_360 _ _, show sym _ ∈ absDef_314 _ by rw [matrix_linear_eq_lem_1142]; exact (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).1.2⟩, fun γ p hp => by
      show mvpolyPolySuppDef_10 (tau_2 (g := g + g) (r := r + r) (sym (complexAnalyticDef_36 γ.1 p.2.1))) = mvpolyPolySuppDef_10 (arithmeticAction (π₂ γ).1 (sym (core_arithmetic_eq_lem_2602 _ p.2.1)))
      rw [polynomial_rings_mem_lem_406 IsNormLePred22 h_step_hyp_16924 γ hp, (matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 (polynomial_rings_eq_lem_5176 IsNormLePred22 val_fld_146 γ) (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).1).2.1, hπ₂, matrix_linear_eq_lem_1142]
      rfl⟩
  have linear_recurrence_eq_lem_836 : ∀ γ : Γ, TensorLiouvilleNs68 4 (Z.π γ).1 1 := fun γ => by
    show TensorLiouvilleNs68 4 (π₂ γ).1 1
    rw [hπ₂]; exact matrix_linear_prop_of_inj_lem_24 (Fin.castAdd_injective _ _) (IsNormLePred22.grp γ).2.1
  obtain ⟨C, hC⟩ := IsNormLePred22.two
  obtain ⟨𝔩, d1, d2⟩ := h_step_hyp_55196 (g + g) (r + r) d e _ S Γ |C| IsNormLePred22.polynomial_rings_iff_lem_290 IsNormLePred22.conn (fun p hp => (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).1)
    (fun γ hγ => polynomial_rings_eq_lem_5176 IsNormLePred22 val_fld_146 ⟨γ, hγ⟩) fun p hp R h1 h2 h3 => by
      have := fun j a b => (hC p hp R h1 h2 h3 j a b).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
      rw [(IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).2, matrix_linear_eq_lem_11180 (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp false) (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp true)]
      exact polynomial_rings_prop_of_matrix_lem_28 (P := fun z : ℂ => |z.im| ≤ |C| * R) (by rw [zero_im, abs_zero]; positivity) (this false) (this true)
  have hm := fun p hp q hq => sum_exists_lem_148 d2 (d1 p hp q hq)
  refine ⟨⟨π, ?_, fun j γ => ⟨(IsNormLePred22.grp γ).2.2 j, hπ j γ⟩, ?_, ?_, ?_⟩, ⟨π₂, hπ₂, ?_⟩, hm⟩
  · rintro _ ⟨p, hp, rfl⟩ j; exact polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp j
  · rintro γ _ ⟨p, hp, rfl⟩
    exact ⟨_, IsNormLePred22.polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 γ.1 γ.2 p hp, funext fun j => polynomial_rings_eq_lem_2846 IsNormLePred22 h_step_hyp_16924 val_fld_146 γ hp j⟩
  · have := matrix_linear_eq_lem_1300 core_arithmetic_eq_lem_9840 prop_fld_68 cont_sum_eq_lem_2 matrix_det_le_of_cont_lem ht linear_recurrence_eq_lem_844 mon val_fld_2452 core_arithmetic_le_lem_6338 IsNormLePred22.polynomial_rings_iff_lem_290 IsNormLePred22.conn Z π ⟨fun p hp => ⟨fun j => mvpolyPolySuppDef_10 (tau_2 (norm_abs_exists_lem_4 j p.2.1)), ?_⟩,
      fun γ => ?_⟩ linear_recurrence_eq_lem_836
    · rw [mvpoly_poly_ideal_eq_zero_lem_18, Set.image_image]
      convert this using 4 with p _ j
      show _ = sym (core_arithmetic_eq_lem_2602 (IsCoreArithmeticEqPred10 j) (core_arithmetic_eq_lem_2602 (Fin.castAdd (r + r)) p.2.1))
      rw [matrix_linear_eq_lem_1142, matrix_linear_eq_lem_1142]
      ext a b
      simp only [tau_2, norm_abs_exists_lem_4, submatrix_apply, matrix_linear_lt_lem_38]
    · show mvpolyPolySuppDef_10 (tau_2 (g := g + g) (r := r + r) (sym p.2.1)) =
        mvpolyPolySuppDef_10 (IsIdealAbsExistsPred (sym (mvpolyPolySuppDef_10 (tau_2 (norm_abs_exists_lem_4 false p.2.1)))) (sym (mvpolyPolySuppDef_10 (tau_2 (norm_abs_exists_lem_4 true p.2.1)))))
      rw [matrix_eq_lem_2478 (τ := tau_2 _) (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp false).2.1, matrix_eq_lem_2478 (τ := tau_2 _) (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp true).2.1,
        ← matrix_linear_lt_lem_80, ← (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).2]
    · simp only [hπ]
      exact (hπ₂ γ).trans ((congrArg artin_galois_mem_lem_1100 (IsNormLePred22.grp γ).1).trans (matrix_linear_eq_zero_lem_456 fun j => (ρ j γ).1))
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨n, c, γ, H⟩ := hm p hp q hq
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := H Y hY
    simp only [fun γ => (IsNormLePred22.grp γ).1, map_inv] at this
    simp only [← (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).2, ← (IsNormLePred22.core_arithmetic_eq_lem_17920 q hq).2]
    exact this
  · have := matrix_linear_eq_lem_11308 core_arithmetic_eq_lem_9840 prop_fld_68 matrix_det_le_of_cont_lem ht linear_recurrence_eq_lem_844 mon val_fld_2452 core_arithmetic_le_lem_6338 IsNormLePred22.polynomial_rings_iff_lem_290 IsNormLePred22.conn Z linear_recurrence_eq_lem_836
    rw [Set.image_image]
    convert this using 4 with p j
    exact (matrix_linear_eq_lem_1142 _ _).symm
end
end OptimalSubvarieties.MatrixLinearNs1842
