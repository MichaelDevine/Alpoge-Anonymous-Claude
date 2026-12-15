import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]

private theorem core_arithmetic_le_of_zmod_lem_10 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : CoreArithmeticNs2644 p n l θ R t J) (hj : j ≤ n)
    {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E) ≤ t := by
  refine (log_card_le_lem_262 convex_measure_eq_lem_1964 convex_measure_eq_lem_2336 hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.artinGaloisDef_934.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.artinGaloisDef_934.1)

private theorem core_arithmetic_le_of_log_zmod_lem {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : CoreArithmeticNs2644 p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : towerBound → ZMod (p ^ j) × ZMod Q} (hU : MatrixLinearNs1134 U) (hU' : MatrixLinearNs1134 U')
    (hpr : card_abs_prod_le_lem (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (IsMvpolyPolyIdealEqZeroPred12 W U) (IsMvpolyPolyIdealEqZeroPred12 W U') ≤ 1 := by
  obtain ⟨h_step_hyp_1538, h4, htJ⟩ := hN.artinGaloisDef_934
  have matrix_eq_zero_lem_168 : 16 ≤ J := by nlinarith
  have h_lt_hyp_1466 : 0 < J := by linarith
  have h_le_hyp_8702 : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) matrix_eq_zero_lem_168
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have sum_ne_zero_of_abs_lem := log_card_le_lem_302 (x := IsMvpolyPolyIdealEqZeroPred12 W) convex_measure_eq_zero_lem_496 (ConvexMeasureNs506.convex_measure_eq_lem_6786 convex_measure_eq_lem_2336) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have artinGaloisDef_934 : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_le_hyp_8702, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card h_le_hyp_8702])
  have coreArithmeticDef_620 := hN.coreArithmeticDef_620
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (IsMvpolyPolyIdealEqZeroPred12 W U) (IsMvpolyPolyIdealEqZeroPred12 W U') ≤ l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (sum_ne_zero_of_abs_lem.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem IsMvpolyPolyEqPred34 {j : ℕ} {Δ Γ : Type} {q : ConvexMeasureNs1340 W j} (hq : ConvexMeasureStruct116 q) (l : ℝ≥0) {A B : towerBound → ZMod (p ^ j)}
    {K : towerBound → Δ} {V : towerBound → Γ} (hAB : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) (hK : Indep (mvpoly_poly_eq_lem_28 A B) K) (hV : IsConvexMeasureEqPred184 V K) {a : W.M.F}
    (ha : ConvexMeasureConeNs2 K a) : (q B ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) =
      (q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) V) := by
  obtain ⟨core_arithmetic_mem_lem_1174, h_eq_hyp_9048, h_eq_hyp_7604⟩ := convex_measure_iff_lem_102.1 hAB
  obtain ⟨uS, matrixLinearDef_988⟩ := ConvexMeasureNs506.shift core_arithmetic_mem_lem_1174 h_eq_hyp_7604 (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 B)
  have hK' : Indep (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) B) K := hK.mono (by tac_step_22) (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 K)
  have h_step_hyp_14250 : Loc V := hK.2.1.convex_measure_eq_lem_7476 hV
  rw [convex_measure_eq_lem_5090 (q B) (l • IsMvpolyPolyIdealEqZeroPred12 W _), convex_measure_eq_lem_5090 a (l • IsMvpolyPolyIdealEqZeroPred12 W V),
    convex_measure_eq_lem_6716 matrixLinearDef_988 hK' ((convex_measure_eq_lem_3042 uS.1).smul l) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 uS.1) l) (hq.coreArithmeticDef_824 B h_eq_hyp_9048) (hq.eqv.polynomial_rings_exists_lem h_eq_hyp_9048)
      (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 h_step_hyp_14250).mono hV) l) ha, ← convex_measure_eq_lem_5054, ← (convex_measure_eq_zero_lem_1022 (hK'.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _) hV)).1]

theorem core_arithmetic_eq_lem_9106 : IsPrimeZmodLePred14 := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ matrix_linear_lt_lem_254 hm hH hν
  have IsConvexMeasureExistsPred82 : Loc Z := hS.loc
  obtain ⟨E, submoduleDef_44, h_step_hyp_43428⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j)) IsConvexMeasureExistsPred82
  obtain ⟨U, artinGaloisDef_738, iU⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j) × ZMod (p ^ j)) (submoduleDef_44.1.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82)
  obtain ⟨A, B, rfl⟩ : ∃ A B : towerBound → ZMod (p ^ j), U = mvpoly_poly_eq_lem_28 A B := ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨core_arithmetic_mem_lem_1174, h_eq_hyp_9048, h_eq_hyp_7604⟩ := convex_measure_iff_lem_102.1 artinGaloisDef_738
  obtain ⟨coreArithmeticDef_854, h_step_hyp_3230⟩ := ConvexMeasureNs506.shift core_arithmetic_mem_lem_1174 h_eq_hyp_7604 (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 B)
  obtain ⟨h_step_hyp_23576, h_step_hyp_53114⟩ := iU.convex_measure_eq_lem_18 h_step_hyp_43428
  have h_step_hyp_56196 : Indep (mvpoly_poly_eq_lem_28 A B) Z := iU.mono (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _) (ConvexMeasureNs506.inj_eq_lem_156 E Z)
  obtain ⟨IsMvpolyPolyMatrixExistsPred80, h_step_hyp_48996⟩ := ConvexMeasureNs506.shift (f := A) submoduleDef_44 h_step_hyp_53114 (by tac_step_22)
  have h_step_hyp_61802 : Indep (mvpoly_poly_eq_lem_28 A B) (mvpoly_poly_eq_lem_28 Z fun ω => E ω + A ω) :=
    (h_step_hyp_48996.convex_measure_eq_lem_18 h_step_hyp_56196).2.mono (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _) (by tac_step_22)
  have h_step_hyp_14100 : Indep (mvpoly_poly_eq_lem_28 A B) (mvpoly_poly_eq_lem_28 Z E) := iU.mono (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _) (by tac_step_22)
  have h_step_hyp_43450 : Indep (fun ω => E ω + A ω) Z := h_step_hyp_48996.mono (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _) (ConvexMeasureNs506.inj_eq_lem_156 _ _)
  have h_step_hyp_15132 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E A) :=
    convex_measure_iff_lem_102.2 ⟨submoduleDef_44, core_arithmetic_mem_lem_1174, (iU.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 A B) (ConvexMeasureNs506.convex_measure_eq_lem_7102 E Z)).symm⟩
  have h_le_hyp_10960 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.artinGaloisDef_934.2.1]
  set matrixDef_400 := q B ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => A ω + B ω)
  have fx : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A B) matrixDef_400 :=
    convex_measure_eq_lem_178 ((hq.eqv.polynomial_rings_exists_lem h_eq_hyp_9048).mono (ConvexMeasureNs506.inj_eq_lem_156 _ _)) (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 coreArithmeticDef_854.1).mono (by tac_step_22)) l)
  have IsCombinatoricsGraphLePred60 : ConvexMeasureConeNs14 matrixDef_400 :=
    (convex_measure_eq_lem_350 h_step_hyp_3230.symm (hq.coreArithmeticDef_824 B h_eq_hyp_9048) (hq.eqv.polynomial_rings_exists_lem h_eq_hyp_9048) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 coreArithmeticDef_854.1) l)).2 ((convex_measure_eq_lem_3042 coreArithmeticDef_854.1).smul l)
  have hD : norm_integral_eq_of_measurable_lem matrixDef_400 ≤ 3 * ρ * l * t := by
    have h₁ := matrix_linear_lt_lem_254 B h_eq_hyp_9048
    have h₂ := core_arithmetic_le_of_zmod_lem_10 (W := W) hN hj coreArithmeticDef_854
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (convex_measure_le_lem_1508 _ _).trans ?_
    rw [convex_measure_eq_lem_6884]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right h_le_hyp_10960 (mul_nonneg hl ht)]
  have polynomial_rings_mem_lem_312 : exp_le_of_measurable_lem W l q A = absDef_484 A matrixDef_400 := convex_measure_eq_lem_2370 hq.eqv l artinGaloisDef_738
  have key : ∀ {E' : towerBound → ZMod (p ^ j)}, MatrixLinearNs1134 E' → Indep E' Z → Indep (mvpoly_poly_eq_lem_28 A B) (mvpoly_poly_eq_lem_28 Z E') →
      dist (absDef_484 (mvpoly_poly_eq_lem_28 A E') (matrixDef_400 ⊞₂ (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E'))))) (exp_le_of_measurable_lem W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have polynomial_rings_eq_lem_1896 : IsConvexMeasureEqPred184 (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E')) (mvpoly_poly_eq_lem_28 Z E') := by tac_step_22
    have hy : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z E') (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E'))) :=
      convex_measure_eq_lem_178 (hS.fix.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _)) (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 ((IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 u'.1).convex_measure_eq_lem_7476 polynomial_rings_eq_lem_1896)).mono polynomial_rings_eq_lem_1896) l)
    have ye : Y E' = absDef_484 E' (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E'))) := by
      rw [hY.2 E' u' i', coreArithmeticDef_2774, convex_measure_eq_lem_4194 (fun ω ω' e => by simp [core_arithmetic_iff_lem_206, e]) (ConvexMeasureNs506.zmod_eq_lem_1072 E')]
    have := ConvexMeasureNs506.convex_measure_le_lem_3888 h' (ConvexMeasureNs506.convex_measure_eq_lem_7102 A B) (ConvexMeasureNs506.inj_eq_lem_156 Z E') fx hy IsCombinatoricsGraphLePred60 (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← polynomial_rings_mem_lem_312]; exact hm.coreArithmeticDef_824 A core_arithmetic_mem_lem_1174) hD (by rw [← ye]; exact hν E' u')
    rwa [← polynomial_rings_mem_lem_312, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have h_step_hyp_57186 : ∀ ω, |(S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := ConvexMeasureNs506.abs_zmod_le_lem_10 (fun ω => A ω + B ω) ω
    have h₂ := ConvexMeasureNs506.abs_zmod_le_lem_10 E ω
    have h₃ := ConvexMeasureNs506.abs_zmod_le_lem_10 (fun ω => E ω + A ω) ω
    have h₄ := ConvexMeasureNs506.zmod_le_lem_82 (fun ω => A ω + B ω) ω
    have h₅ := ConvexMeasureNs506.zmod_le_lem_82 E ω
    have h₆ := ConvexMeasureNs506.zmod_le_lem_82 (fun ω => E ω + A ω) ω
    have e : (S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) : ℝ) = core_arithmetic_iff_lem_206 (fun ω => A ω + B ω) ω + core_arithmetic_iff_lem_206 E ω - core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω := by
      simp [S, mvpoly_poly_eq_lem_28, core_arithmetic_iff_lem_206]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : matrixLinearDef_666 (p ^ j) (S ∘ (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E)) = B := funext fun ω => by
    simp only [matrixLinearDef_666, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨artinGaloisDef_1138, mvpolyPolyDef_502⟩, tac_step_4⟩ := hH (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) S h_step_hyp_23576 h_step_hyp_57186 (by rw [hrs]; exact h_eq_hyp_9048)
  rw [hrs] at tac_step_4
  have h_step_hyp_54316 : ∀ {Γ' : Type} {V : towerBound → Γ'}, IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) → convex_measure_eq_lem_1760 g V = V := fun hV => convex_measure_eq_lem_7710 artinGaloisDef_1138 hV
  have cont_mem_lem_4 : convex_measure_eq_lem_1760 g A = A := h_step_hyp_54316 (by tac_step_22)
  have matrix_linear_eq_of_cont_lem_18 : convex_measure_eq_lem_1760 g B = B := h_step_hyp_54316 (by tac_step_22)
  have mvpolyPolyDef_420 : convex_measure_eq_lem_1760 g E = E := h_step_hyp_54316 (by tac_step_22)
  have h_step_hyp_62556 : Indep (x ∘ Z) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) := h_step_hyp_23576.symm.mono (fun ω ω' e => by simp [e]) (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _)
  obtain ⟨u₁, i₁⟩ := ConvexMeasureNs506.convex_measure_prop_of_zmod_lem_138 (V := core_arithmetic_iff_lem_206 fun ω => E ω + A ω) hS.deriv_norm_eventually_lem h_step_hyp_62556 (by tac_step_22)
  obtain ⟨u₃, i₃⟩ :=
    ConvexMeasureNs506.convex_measure_prop_of_zmod_lem_138 (V := fun ω => S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω) hS.deriv_norm_eventually_lem h_step_hyp_62556 (by tac_step_22)
  have hC : IsConvexMeasureEqPred184 (fun ω => A ω + B ω) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) := by tac_step_22
  have h_step_hyp_32224 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω))) :=
    convex_measure_iff_lem_102.2 ⟨coreArithmeticDef_854, u₁, (i₁.mono (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _) hC).symm⟩
  have h_step_hyp_17316 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) fun ω => S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω)) :=
    convex_measure_iff_lem_102.2 ⟨coreArithmeticDef_854, u₃, (i₃.mono (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 _) hC).symm⟩
  have hg₁ : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω))) =
      mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 g (x ∘ Z)) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)) := by
    show mvpoly_poly_eq_lem_28 (fun ω => convex_measure_eq_lem_1760 g A ω + convex_measure_eq_lem_1760 g B ω) (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 g (x ∘ Z)) (core_arithmetic_iff_lem_206 fun ω => convex_measure_eq_lem_1760 g E ω + convex_measure_eq_lem_1760 g A ω)) = _
    rw [cont_mem_lem_4, matrix_linear_eq_of_cont_lem_18, mvpolyPolyDef_420]
  have log_eventually_lem_8 : (l : ℝ) * dist (IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)))))
      (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) fun ω => S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine core_arithmetic_le_of_log_zmod_lem hN hj hS.size.2.2 (h_step_hyp_32224.convex_measure_eq_lem_1760 g) h_step_hyp_17316 ?_
    rw [hg₁]
    refine (ConvexMeasureNs506.convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem e => coeff_ne_zero_of_val_lem (Prod.ext rfl ?_)).trans mvpolyPolyDef_502
    show convex_measure_eq_lem_1760 g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [mvpolyPolyDef_12, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, mvpolyPolyDef_12 (x ∘ Z) (fun ω => S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω) ω =
      mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [mvpolyPolyDef_12, S, mvpoly_poly_eq_lem_28, core_arithmetic_iff_lem_206]
    push_cast
    ring
  have IsArtinGaloisLtPred82 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) fun ω => S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω)) =
      IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E))) := by
    refine convex_measure_eq_lem_5488 (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E) ω = mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show mvpolyPolyDef_12 (x ∘ Z) (fun ω => S (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω) ω =
          mvpolyPolyDef_12 (x ∘ Z) (fun ω => S (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : mvpolyPolyDef_12 (x ∘ Z) (fun ω => S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω) ω =
          mvpolyPolyDef_12 (x ∘ Z) (fun ω => S ((mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) E) ω) + core_arithmetic_iff_lem_206 (fun ω => E ω + A ω) ω) ω' := congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have convexMeasureDef_860 : g • ((q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)))) := by
    rw [convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, (hq.eqv.polynomial_rings_exists_lem h_eq_hyp_9048) g matrix_linear_eq_of_cont_lem_18, smul_comm, convex_measure_eq_lem_5350 g h_step_hyp_32224.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E)))) ≤ d + 1 := by
    rw [convexMeasureDef_860, ← IsArtinGaloisLtPred82]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [convex_measure_eq_lem_5090 (q B), convex_measure_eq_lem_5090 (q B)]
      exact tac_step_4
    · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      exact log_eventually_lem_8
  have k₁ := key IsMvpolyPolyMatrixExistsPred80 h_step_hyp_43450 h_step_hyp_61802
  have k₂ := key submoduleDef_44 h_step_hyp_43428 h_step_hyp_14100
  rw [IsMvpolyPolyEqPred34 hq l artinGaloisDef_738 h_step_hyp_61802 (by tac_step_22) (hS.fix.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _)),
    convex_measure_eq_lem_4194 (Z' := mvpoly_poly_eq_lem_28 A E) (fun ω ω' e => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [IsMvpolyPolyEqPred34 hq l artinGaloisDef_738 h_step_hyp_14100 (by tac_step_22) (hS.fix.mono (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _))] at k₂
  have polynomial_rings_mem_lem_416 := convex_measure_le_lem_1530 (mvpoly_poly_eq_lem_28 A E)
    ((q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)))) g (h_step_hyp_54316 (by tac_step_22))
  rw [convex_measure_eq_lem_4778, h_step_hyp_54316 (by tac_step_22)] at polynomial_rings_mem_lem_416
  have mid := (convex_measure_le_lem_992 (mvpoly_poly_eq_lem_28 A E) _ _).trans move
  rw [polynomial_rings_mem_lem_416] at mid
  refine convex_measure_prop_lem_398 hY.1 (convex_measure_eq_lem_2622 hq.eqv l) h_step_hyp_15132 ?_
  rw [convex_measure_eq_lem_5090 (Y _), convex_measure_eq_lem_5090 (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (exp_le_of_measurable_lem W l q A ⊞₂ Y fun ω => E ω + A ω)
    (absDef_484 (mvpoly_poly_eq_lem_28 A E) ((q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 fun ω => E ω + A ω)))))
    (absDef_484 (mvpoly_poly_eq_lem_28 A E) ((q B ⊞₂ a) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) (mvpolyPolyDef_12 (x ∘ Z) (core_arithmetic_iff_lem_206 E)))))
    (exp_le_of_measurable_lem W l q A ⊞₂ Y E)]

end Arithmetic2.E.CoreArithmeticNs4020
