import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.CoreArithmetic.ConvexMeasureNs72ConvexMeasureNe

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n j Q : ℕ} [NeZero Q] {J m e : ℝ}
  {X : towerBound → ZMod Q} {a : W.M.F} {y : ConvexMeasureNs1340 W j}

private theorem core_arithmetic_le_lem_1034 (matrix_eq_zero_lem_168 : 0 < J) (hQ : m * J ^ 5 ≤ Q) : m / Q ≤ J⁻¹ ^ 5 := by
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  rw [div_le_iff₀ h_ne_zero_hyp_604, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hQ

private theorem core_arithmetic_le_lem_6816 (matrix_eq_zero_lem_168 : 16 ≤ J) : J⁻¹ ^ 5 + J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) matrix_eq_zero_lem_168
  have : J⁻¹ ^ 5 = J⁻¹ ^ 4 * J⁻¹ := pow_succ _ _
  nlinarith [pow_nonneg h0 4]

omit [Fact p.Prime] in
private theorem zmod_ne_lem_48 {Δ : Type} {Z : towerBound → Δ} (hX : MatrixLinearNs1134 X) (hi : Indep X Z) (matrix_eq_zero_lem_168 : 1 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q) :
    ∃ E : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E ∧ Indep E Z ∧ card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω) ≤ J⁻¹ ^ 5 := by
  have hpn : (p : ℝ) ^ n * J ^ 5 ≤ Q := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hQ
  have hpQ : p ^ n ≤ Q := by
    have : (p : ℝ) ^ n ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ matrix_eq_zero_lem_168)) hpn
    exact_mod_cast this
  obtain ⟨E, hE, h_lt_hyp_2190, hpr⟩ := ConvexMeasureNs72.abs_le_lem_580 (m := p ^ n) hpQ hX hi
  refine ⟨E, hE, h_lt_hyp_2190, le_trans (le_of_eq (ConvexMeasureNs506.convex_measure_eq_zero_lem_322 fun ω => ?_)) (hpr.trans ?_)⟩
  · simp [matrixLinearDef_666, core_arithmetic_iff_lem_206]
  · push_cast
    exact core_arithmetic_le_lem_1034 (by linarith) hpn

private theorem zmod_le_of_abs_lem {Γ : Type} {T : towerBound → Γ} {S : Γ → ℤ} (hX : MatrixLinearNs1134 X) (hT : Indep T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m) (hjn : j ≤ n) (matrix_eq_zero_lem_168 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (hy : Eqv y)
    (sum_ne_zero_of_abs_lem : ∀ E : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E → card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, HasHasseSchmidtDerivationKernel X id J T S g ∧ ∃ E : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => zmodZmodDef p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) ≤ e := by
  have h_le_hyp_470 := hT.symm
  obtain ⟨g, h_le_hyp_11190, h_eq_hyp_538⟩ := convex_measure_eq_lem_5758 (f := fun ω => ((S (T ω) : ℤ) : ZMod Q)) hX h_le_hyp_470
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, h_step_hyp_40588, h_step_hyp_10158, h_step_hyp_27840⟩ := zmod_ne_lem_48 hX h_le_hyp_470 (by linarith) hm hQ
  have h_step_hyp_44514 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := core_arithmetic_le_lem_6816 matrix_eq_zero_lem_168
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have h_step_hyp_48742 : Indep (convex_measure_eq_lem_1760 g E₀) T := h_eq_hyp_538 ▸ h_step_hyp_10158.convex_measure_eq_lem_1760 g
  obtain ⟨h_step_hyp_23638, h_step_hyp_10016⟩ := ConvexMeasureNs506.convex_measure_eq_lem_2688 (f := fun ω => ((S (T ω) : ℤ) : ZMod (p ^ n))) (h_step_hyp_40588.convex_measure_eq_lem_1760 g) h_step_hyp_48742
    (fun ω ω' h => by simp only [h])
  refine ⟨g, ⟨h_eq_hyp_538, ?_⟩, _, h_step_hyp_23638, h_step_hyp_10016, sum_ne_zero_of_abs_lem _ h_step_hyp_23638 ?_, ?_⟩
  · rw [ConvexMeasureNs506.abs_eq_zero_lem_78 fun ω h => h (congrFun h_le_hyp_11190 ω)]
    positivity
  · have hloc : Loc fun ω => E₀ ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω :=
      ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_40588.1 (hX.1.convex_measure_eq_lem_7476 fun ω ω' h => by simp [matrixLinearDef_666, core_arithmetic_iff_lem_206, h]) fun u v => u ≠ v
    have IsSumEqZeroPred6 := convex_measure_eq_lem_3330 g hloc
    have wrap := convex_measure_ne_lem_50 (V := fun ω => S (T ω)) hX
      (ConvexMeasureNs506.convex_measure_eq_lem_5114 h_le_hyp_470 fun ω ω' h => by simp only [h]) hS
    refine (ConvexMeasureNs506.convex_measure_le_lem_1206 (IsSumEqZeroPred6.trans_le h_step_hyp_27840)
      (wrap.trans (core_arithmetic_le_lem_1034 (by linarith) hQ))
      fun ω h₁ h₂ => ?_).trans (core_arithmetic_le_lem_6816 matrix_eq_zero_lem_168)
    simp only [not_not, convex_measure_eq_lem_1760, Function.comp_apply] at h₁ h₂ ⊢
    have hx : X (g.1.symm ω) = X ω + ((S (T ω) : ℤ) : ZMod Q) := congrFun h_le_hyp_11190 ω
    simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206] at h₁ h₂ ⊢
    rw [h₁, hx]
    rw [show (((X ω + ((S (T ω) : ℤ) : ZMod Q)).val : ℕ) : ℤ) = ((X ω).val : ℤ) + S (T ω) from h₂]
    push_cast
    ring
  · have h₀ := sum_ne_zero_of_abs_lem E₀ h_step_hyp_40588 (h_step_hyp_27840.trans h_step_hyp_44514)
    have h_step_hyp_26672 : (fun ω => zmodZmodDef p j ((fun ω => convex_measure_eq_lem_1760 g E₀ ω - ((S (T ω) : ℤ) : ZMod (p ^ n))) ω) +
        ((S (T ω) : ℤ) : ZMod (p ^ j))) = convex_measure_eq_lem_1760 g (zmodZmodDef p j ∘ E₀) := funext fun ω => by
      simp only [zmod_eq_lem_752 hjn, map_sub, map_intCast, sub_add_cancel, convex_measure_eq_lem_1760, Function.comp_apply]
    rw [h_step_hyp_26672, ← hy g _ (h_step_hyp_40588.comp (inj_zmod_eq_lem_18 hjn)), _root_.dist_smul]
    exact h₀

private theorem core_arithmetic_prop_of_prime_zmod_lem_18 (ρ : ℝ≥0) (hX : MatrixLinearNs1134 X) (hjn : j ≤ n) (matrix_eq_zero_lem_168 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (sum_ne_zero_of_abs_lem : ∀ E : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E → card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ConvexMeasureNs2114 X id (ρ • a) j m J (2 * ρ * e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := zmod_le_of_abs_lem hX hT (fun ω => (hS ω).1) hjn matrix_eq_zero_lem_168 hm hQ hy sum_ne_zero_of_abs_lem
  refine ⟨g, hg, ?_⟩
  have zero : (fun ω => zmodZmodDef p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) = zmodZmodDef p j ∘ E := funext fun ω => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast (hS ω).2), add_zero]
    rfl
  rw [zero] at h₂
  rw [convex_measure_eq_lem_360 W g ρ a, tensor_liouville_eq_lem_858]
  have := (dist_triangle (g • a) (y.up n E) a).trans (add_le_add h₂ (dist_comm a _ ▸ h₁))
  calc (ρ : ℝ) * dist (g • a) a ≤ ρ * (e + e) := by gcongr
    _ = 2 * ρ * e := by ring

private theorem core_arithmetic_eq_of_zmod_lem_94 (ρ : ℝ≥0) (hX : MatrixLinearNs1134 X) (hjn : j ≤ n) (matrix_eq_zero_lem_168 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (sum_ne_zero_of_abs_lem : ∀ E : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E → card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {q : ConvexMeasureNs1340 W j} {b : ℝ} (hq : IsConvexMeasureLePred118 b y q) :
    AbsStruct68 X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, h_lt_hyp_2190, h₁, h₂⟩ := zmod_le_of_abs_lem hX hT hS hjn matrix_eq_zero_lem_168 hm hQ hy sum_ne_zero_of_abs_lem
  refine ⟨g, hg, ?_⟩
  have hind : Indep (zmodZmodDef p j ∘ E) (matrixLinearDef_666 (p ^ j) (S ∘ T)) :=
    ConvexMeasureNs506.convex_measure_eq_lem_6492 (ConvexMeasureNs506.convex_measure_eq_lem_5114 h_lt_hyp_2190 fun ω ω' h => by simp [matrixLinearDef_666, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (ConvexMeasureNs506.matrix_linear_prop_of_lin_indep_zmod_lem_2 (hE.comp (inj_zmod_eq_lem_18 hjn)) hB hind)
  rw [convex_measure_eq_lem_360 W g ρ a, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, tensor_liouville_eq_lem_858]
  gcongr
  set B := matrixLinearDef_666 (p ^ j) (S ∘ T)
  calc dist (g • a ⊞₂ q B) (a ⊞₂ q B)
      ≤ dist (g • a ⊞₂ q B) (y (fun ω => (zmodZmodDef p j ∘ E) ω + B ω) ⊞₂ q B) +
        dist (y (fun ω => (zmodZmodDef p j ∘ E) ω + B ω) ⊞₂ q B) (y (zmodZmodDef p j ∘ E) ⊞₂ q B) +
        dist (y (zmodZmodDef p j ∘ E) ⊞₂ q B) (a ⊞₂ q B) := dist_triangle4 _ _ _ _
    _ ≤ e + b + e :=
        add_le_add (add_le_add ((convex_measure_le_lem_2110 _ _ _).trans h₂) hle)
          ((convex_measure_le_lem_2110 _ _ _).trans (dist_comm a _ ▸ h₁))
    _ = b + 2 * e := by ring

private theorem core_arithmetic_prop_of_prime_zmod_lem_10 (h_step_hyp_25558 : CoreArithmeticStruct290) [W.IsDense] {l θ R ρ : ℝ≥0} {t : ℝ} (hN : CoreArithmeticNs2644 p n l θ R t J)
    (hX : MatrixLinearNs1134 X) (hjn : j ≤ n) (matrix_eq_zero_lem_168 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (sum_ne_zero_of_abs_lem : ∀ E : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E → card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {r : ConvexMeasureNs1340 W j} {c : ℝ} (hr : Eqv r) (h_step_hyp_29440 : Le r fun E => l • IsMvpolyPolyIdealEqZeroPred12 W E)
    (hc : IsConvexMeasureLePred118 c r fun E => ρ • y E) : CoreArithmeticNs3500 X id (ρ • a) r (c + 2 * ρ * e + 1) := by
  intro E hE h_step_hyp_42726
  obtain ⟨E₁, h_step_hyp_23638, -, h_step_hyp_62510⟩ := zmod_ne_lem_48 hX h_step_hyp_42726.symm (by linarith) hm hQ
  obtain ⟨h, h_step_hyp_41760, hind⟩ := h_step_hyp_25558 (T := X) (Z := E) (E := E₁) h_step_hyp_42726.symm h_step_hyp_23638.1
  set E₀ := convex_measure_eq_lem_1760 h E₁ with h_step_hyp_49804
  have h_step_hyp_40588 : MatrixLinearNs1134 E₀ := h_step_hyp_23638.convex_measure_eq_lem_1760 h
  have h_step_hyp_27840 : card_abs_prod_le_lem (fun ω => E₀ ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω) ≤ J⁻¹ ^ 5 := by
    have hloc : Loc fun ω => E₁ ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω :=
      ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_23638.1 (hX.1.convex_measure_eq_lem_7476 fun ω ω' h => by simp [matrixLinearDef_666, core_arithmetic_iff_lem_206, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((convex_measure_eq_lem_3330 h hloc).trans_le h_step_hyp_62510)
    refine ConvexMeasureNs506.convex_measure_eq_zero_lem_322 fun ω => ?_
    have hx : X (h.1.symm ω) = X ω := congrFun h_step_hyp_41760 ω
    simp only [h_step_hyp_49804, convex_measure_eq_lem_1760, Function.comp_apply, matrixLinearDef_666, core_arithmetic_iff_lem_206, hx]
  have h_step_hyp_44514 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := core_arithmetic_le_lem_6816 matrix_eq_zero_lem_168
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := zmodZmodDef p j ∘ E₀
  have hD : MatrixLinearNs1134 D := h_step_hyp_40588.comp (inj_zmod_eq_lem_18 hjn)
  have h_lt_hyp_2190 : Indep E (mvpoly_poly_eq_lem_28 E₀ X) := hind.symm
  have h_le_hyp_5052 := ConvexMeasureNs506.shift (f := fun ω => (((id (X ω)).val : ZMod (p ^ j)))) hE h_lt_hyp_2190
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have h_eq_hyp_5872 := ConvexMeasureNs506.shift (f := D) hE h_lt_hyp_2190 fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [D, h.1]
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E D) :=
    ConvexMeasureNs506.matrix_linear_prop_of_lin_indep_zmod_lem_2 hE hD (ConvexMeasureNs506.convex_measure_eq_lem_5114 h_lt_hyp_2190 fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; simp [D, h.1])
  have hτ : (2 : ℝ) * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) matrix_eq_zero_lem_168
    have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [pow_le_pow_left₀ h0 h1 3]
  have diff_on_diff_exists_lem_8 : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    obtain ⟨h_step_hyp_1538, -, hJt⟩ := hN.artinGaloisDef_934
    calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
      _ ≤ J := h_step_hyp_1538.trans hJt
  have h_step_hyp_30140 : ConvexMeasureOrderNs2 (ZMod (p ^ j)) (2 * J⁻¹ ^ 3)
      (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
    refine ⟨hτ, ?_⟩
    have : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
    gcongr
  have h_step_hyp_48690 : card_abs_prod_le_lem (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω) ≤ 2 * J⁻¹ ^ 3 := by
    have pt : ∀ ω, E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω → E₀ ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω := by
      intro ω coeff_ne_zero_of_val_lem heq
      refine coeff_ne_zero_of_val_lem ?_
      simp only [D, Function.comp_apply, heq, matrixLinearDef_666, core_arithmetic_iff_lem_206, zmod_eq_lem_752 hjn, map_intCast, id]
      push_cast
      rfl
    refine (ConvexMeasureNs506.convex_measure_iff_lem_124 pt).trans (h_step_hyp_27840.trans ?_)
    · have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) matrix_eq_zero_lem_168
      have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
      have : J⁻¹ ^ 5 = J⁻¹ ^ 3 * (J⁻¹ * J⁻¹) := by ring
      nlinarith [pow_nonneg h0 3, mul_nonneg h0 h0]
  have hF := h_step_hyp_30140.convex_measure_le_lem_3234 hr h_step_hyp_29440 h_le_hyp_5052.1 h_eq_hyp_5872.1 h_step_hyp_48690
  have hl : (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1 := by
    have := hN.coreArithmeticDef_620
    have : 0 ≤ (l : ℝ) * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by positivity
    nlinarith
  have ha : dist (ρ • a) (ρ • y D) ≤ ρ * e := by
    rw [tensor_liouville_eq_lem_858]
    exact mul_le_mul_of_nonneg_left (sum_ne_zero_of_abs_lem E₀ h_step_hyp_40588 (h_step_hyp_27840.trans h_step_hyp_44514)) ρ.2
  have h_step_hyp_41072 := hc E D h_step_hyp_18170
  calc dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • a)
      ≤ dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D) +
        dist (r E ⊞₂ ρ • y D) (r E ⊞₂ ρ • a) := by
        linarith [dist_triangle4 (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D),
          dist_triangle (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • y D)
            (r E ⊞₂ ρ • a)]
    _ ≤ ρ * e + 1 + c + ρ * e :=
        add_le_add (add_le_add (add_le_add ((core_arithmetic_ne_zero_lem_660 _ _ _).trans ha)
          ((convex_measure_le_lem_2110 _ _ _).trans (hF.trans hl))) h_step_hyp_41072)
          ((core_arithmetic_ne_zero_lem_660 _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c + 2 * ρ * e + 1 := by ring

theorem core_arithmetic_le_lem_4388 (h_step_hyp_25558 : CoreArithmeticStruct290) : IsPrimeZmodNePred2 := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn h_step_hyp_27270 hy matrix_linear_eq_lem_7668 sum_ne_zero_of_abs_lem
  have matrix_eq_zero_lem_168 : 16 ≤ J := by obtain ⟨-, h4, matrix_eq_zero_lem_168⟩ := hN.artinGaloisDef_934; nlinarith
  have hX : MatrixLinearNs1134 X := h_step_hyp_27270.deriv_norm_eventually_lem
  obtain ⟨-, hQ, -⟩ := h_step_hyp_27270.size
  exact ⟨core_arithmetic_prop_of_prime_zmod_lem_18 ρ hX hjn matrix_eq_zero_lem_168 matrix_linear_eq_lem_7668 hQ hy sum_ne_zero_of_abs_lem, fun r c hr h_step_hyp_29440 hc => core_arithmetic_prop_of_prime_zmod_lem_10 h_step_hyp_25558 hN hX hjn matrix_eq_zero_lem_168 matrix_linear_eq_lem_7668 hQ sum_ne_zero_of_abs_lem hr h_step_hyp_29440 hc,
    fun q b hq => core_arithmetic_eq_of_zmod_lem_94 ρ hX hjn matrix_eq_zero_lem_168 matrix_linear_eq_lem_7668 hQ hy sum_ne_zero_of_abs_lem hq⟩

end Arithmetic2.E.CoreArithmeticNs4020
