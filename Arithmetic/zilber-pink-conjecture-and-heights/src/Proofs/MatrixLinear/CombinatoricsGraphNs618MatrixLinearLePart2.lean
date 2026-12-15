module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart37

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

theorem matrix_linear_le_of_abs_lem_12 {a b Z S β m : ℝ} (hS : 0 ≤ S) (h_le_hyp_5150 : S ≤ Z) (ha : |a - Z| ≤ β)
    (hb : |b - S| ≤ β) (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := And.intro (abs_le.1 ha) (abs_le.1 hb)
  nlinarith [sq_nonneg (Z - S), sq_nonneg (a - Z - 2 * (b - S))]

def coreArithmeticDef_22 (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem inj_eq_lem_146 (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (coreArithmeticDef_22 k v : K) := by
  intro v w h
  simp only [coreArithmeticDef_22, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (((CharP.natCast_eq_natCast K p).1 h).eq_of_lt_of_lt (v.2.trans_le hk)
    (w.2.trans_le hk))

theorem matrix_linear_eq_lem_3684 (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    matrixMatrixDef_262 K !![1, ((v : ℕ) : ℤ); 0, 1] = ConvexMeasureNs2026.matrixDef_26 (((coreArithmeticDef_22 k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixMatrixDef_262, coreArithmeticDef_22, ConvexMeasureNs2026.matrixDef_26]

def injDef_72 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}
    (hk : Function.Injective fun v => (coreArithmeticDef_22 k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R) : ConvexMeasureNs2026.Data2 M k where
  g v := matrixMatrixDef_262 K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [matrixMatrixDef_262, Matrix.det_fin_two]
  IsMatrixLePred24 v w h e := h (hk (by simpa [matrixMatrixDef_262, coreArithmeticDef_22, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem matrix_linear_prop_lem_318 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k)
    (hg : ∀ v, D.g v = matrixMatrixDef_262 K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.MatrixLinearNs2764 ((Q : K), ((1 : ℤ) : K)) := by
  refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
  simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg, matrixMatrixDef_262, add_comm] using hQ v

variable {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {n j k : ℕ} {lam η α : ℝ}
  (S : ConvexMeasureIncNs CoreArithmeticNs632 n lam η)

theorem core_arithmetic_le_lem_2512 (hk : k ≤ p) (D : ConvexMeasureNs2026.Data2 CoreArithmeticNs632.M k)
    (hg : ∀ v, D.g v = matrixMatrixDef_262 _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.MatrixLinearNs2764 (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.convex_measure_eq_lem_120 (Q, (1 : ℤ))) (S.convexMeasureDef_4 (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 k) x Q)) ≤ ∑ v, dist (D.z v) (S.convexMeasureDef_4 (x v)) := by
  have hc := inj_eq_lem_146 (AlgClosureLoc6 p) p hk
  have h := convex_measure_eq_lem_7674 p hc CoreArithmeticNs632.mass D (fun v => (hg v).trans (matrix_linear_eq_lem_3684 _ v)) Q
  rw [Int.cast_one] at hQ
  rw [ConvexMeasureNs2026.Data2.h, D.convex_measure_ne_zero_lem_170 hQ] at h
  rw [Int.cast_one, ← h, ConvexMeasureIncNs.convexMeasureDef_4, ← convex_measure_prop_lem_618 p hc]
  exact sum_le_lem_792 p hc _ _ Q

def convexMeasureDef_462 {W : primeZmodDef_40 p} (T : TowerConstants W n lam η) (j : ℕ) (α : ℝ) (E E' : towerBound → ZMod (p ^ n)) : W.M.F :=
  zmodDef_76 η lam • (T.PolynomialRingsNs2238 j α E ⊞₂ T.G j E')

theorem matrix_linear_le_of_zmod_lem {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : towerBound → ℤ} (hX : Loc X)
    (hY : Loc Y) {z : CoreArithmeticNs632.M.F} {δ : ℝ}
    (h : ∀ E E', ConvexMeasureNs1482 s E X → ConvexMeasureNs1482 s E' Y → dist z (S.convexMeasureDef_4 (convexMeasureDef_462 S.T j α E E')) ≤ δ) (g : convexMeasureDef_312)
    {E E' : towerBound → ZMod (p ^ n)} (hE : ConvexMeasureNs1482 s E (convex_measure_eq_lem_1760 g X)) (h_exp_le_hyp_114 : ConvexMeasureNs1482 s E' (convex_measure_eq_lem_1760 g Y)) :
    dist (g • z) (S.convexMeasureDef_4 (convexMeasureDef_462 S.T j α E E')) ≤ δ := by
  have back : ∀ F : towerBound → ZMod (p ^ n), convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g⁻¹ F) = F := fun F => by
    simpa using core_arithmetic_eq_lem_12090 g⁻¹ F
  have h₁ := (S.T.convex_measure_prop_lem_406 j hj α hα).eqv g _ (hE.1.convex_measure_eq_lem_1760 g⁻¹)
  have h₂ := (S.T.convex_measure_le_lem_3974 j hj.le).eqv g _ (h_exp_le_hyp_114.1.convex_measure_eq_lem_1760 g⁻¹)
  rw [back] at h₁ h₂
  have e : convexMeasureDef_462 S.T j α E E' = g • convexMeasureDef_462 S.T j α (convex_measure_eq_lem_1760 g⁻¹ E) (convex_measure_eq_lem_1760 g⁻¹ E') := by
    rw [convexMeasureDef_462, convexMeasureDef_462, smul_comm g, convex_measure_eq_lem_3814, TowerConstants.PolynomialRingsNs2238, TowerConstants.PolynomialRingsNs2238, h₁, h₂]
  rw [e, ConvexMeasureIncNs.convex_measure_eq_lem_6066, _root_.dist_smul]
  exact h _ _ (convex_measure_prop_of_zmod_lem_34 hE hX) (convex_measure_prop_of_zmod_lem_34 h_exp_le_hyp_114 hY)

theorem matrix_linear_le_lem_580 {W : primeZmodDef_40 p} (T : TowerConstants W n lam η) (hj : j < n)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ absDef_16 η) (hl : 0 ≤ lo η lam) {E E'} (hE : MatrixLinearNs1134 E)
    (h_exp_le_hyp_114 : MatrixLinearNs1134 E') : norm_integral_eq_of_measurable_lem (convexMeasureDef_462 T j α E E') ≤ 2 * lo η lam * √(n * absDef_16 η) := by
  rw [convexMeasureDef_462, convex_measure_eq_lem_6884, zmodDef_76, Real.coe_toNNReal _ hl]
  nlinarith [convex_measure_le_lem_1508 (T.PolynomialRingsNs2238 j α E) (T.G j E'), convex_measure_le_lem_390 T hj hα hw hE, convex_measure_le_of_zmod_lem_48 T hj.le hw h_exp_le_hyp_114]

theorem witt_subspace_le_lem_792 {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν)
    (hω : 0 ≤ ω) (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (h_le_hyp_14048 : 0 ≤ Z)
    (IsConvexMeasureExistsPred82 : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have h_step_hyp_15398 : 0 < τ := by linarith
  have hA : 0 ≤ k * l ^ 2 * ω ^ 2 := by positivity
  have hβ' : β * ν * τ * 8 ≤ l * ω := by
    rw [le_div_iff₀ (by positivity)] at hβ; linarith
  have val_fld_128 : η * τ ≤ 1 := by rwa [le_div_iff₀ h_step_hyp_15398] at hη
  rw [← mul_le_mul_iff_of_pos_left h_step_hyp_15398]
  have e : τ * ((1 + 3 / τ) * (k * l ^ 2 * ω ^ 2)) = (τ + 3) * (k * l ^ 2 * ω ^ 2) := by
    field_simp
  rw [e]
  have h_le_hyp_10904 : β * 8 ≤ l * ω := by nlinarith [mul_nonneg hβ₀ (by nlinarith : (0 : ℝ) ≤ ν * τ - 1)]
  nlinarith [mul_le_mul_of_nonneg_left val_fld_128 hA, mul_le_mul_of_nonneg_left IsConvexMeasureExistsPred82 (mul_nonneg h_step_hyp_15398.le hβ₀),
    mul_le_mul_of_nonneg_left hβ' (by positivity : 0 ≤ k * l * ω),
    mul_le_mul_of_nonneg_left hβ' hβ₀, mul_le_mul_of_nonneg_left h_le_hyp_10904 (by positivity : 0 ≤ l * ω),
    mul_nonneg (by positivity : 0 ≤ β ^ 2 * τ) (by linarith : 0 ≤ ν - 1),
    mul_nonneg (by positivity : 0 ≤ l ^ 2 * ω ^ 2) (by linarith : 0 ≤ k - 1)]

variable (hw : ConvexMeasureNs1968 η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α)
  (hα' : α ≤ 1) {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem matrix_linear_prop_lem_932 {W : primeZmodDef_40 p} (T : TowerConstants W n lam η) :
    let x := fun v : Fin k => convexMeasureDef_462 T j α (mvpolyPolyDef_42 E₁ E₂ (coreArithmeticDef_22 k v)) E₂
    (∀ v, (k * norm_integral_eq_of_measurable_lem (x v)) ^ 2 - norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 k) x Q) ^ 2 ≤
        2 * k * lo η lam * (polynomial_rings_prop_lem_12 η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * zmodDef_76 η lam)⁻¹ • IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 k) x Q)
      (T.PolynomialRingsNs2238 j (α - 1 / k) (mvpolyPolyDef_42 E₁ E₂ Q) ⊞₂ T.PolynomialRingsNs2238 j (1 / k) E₂) ≤ η * √(2 * absDef_16 η) / k := by
  have h₅ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hα₂ : 2 * Real.exp (absDef_16 η) / k ≤ α := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hw.exp_le_of_log_lem_10, hw.small]
  exact T.core_arithmetic_prop_of_exp_lem_12 j hj k (coreArithmeticDef_22 k) Q α E₁ E₂ (by omega) (inj_eq_lem_146 _ p hkp) hα₂ hα' hE

include hl
theorem matrix_linear_le_lem_1970 {h : CoreArithmeticNs632.M.F} {e : ℝ}
    (hh : dist h (S.convexMeasureDef_4 (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 k) (fun v => convexMeasureDef_462 S.T j α (mvpolyPolyDef_42 E₁ E₂ (coreArithmeticDef_22 k v)) E₂) Q)) ≤
      k * lo η lam * e) :
    dist (((k : ℝ≥0) * zmodDef_76 η lam)⁻¹ • h)
      (S.convexMeasureDef_4 (S.T.PolynomialRingsNs2238 j (α - 1 / k) (mvpolyPolyDef_42 E₁ E₂ Q) ⊞₂ S.T.PolynomialRingsNs2238 j (1 / k) E₂)) ≤
      e + 2 * η * √(absDef_16 η) / k := by
  have hlo : 0 < lo η lam := by linarith [hw.convex_measure_le_lem_1784]
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have h_deriv_hyp_20 : 0 ≤ absDef_16 η := by linarith [hw.prop_fld_1486, hw.pos]
  refine (dist_triangle _ (S.convexMeasureDef_4 (((k : ℝ≥0) * zmodDef_76 η lam)⁻¹ • IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 k)
    (fun v => convexMeasureDef_462 S.T j α (mvpolyPolyDef_42 E₁ E₂ (coreArithmeticDef_22 k v)) E₂) Q)) _).trans (add_le_add ?_ ?_)
  · rw [ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_mul, zmodDef_76,
      Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact hh
  · rw [ConvexMeasureIncNs.prime_iff_lem_38]
    refine ((matrix_linear_prop_lem_932 hw hj hk hkp hα hα' hE Q S.T).2).trans ?_
    have : √(2 * absDef_16 η) ≤ 2 * √(absDef_16 η) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt h_deriv_hyp_20]⟩
    rw [show 2 * η * √(absDef_16 η) = η * (2 * √(absDef_16 η)) by ring]
    have := hw.pos.le
    gcongr

theorem sum_le_of_abs_lem_10 {W : primeZmodDef_40 p} (T : TowerConstants W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t)
    (hη : η ≤ 1 / √t) (hβ : β ≤ lo η lam * √(absDef_16 η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - norm_integral_eq_of_measurable_lem (convexMeasureDef_462 T j α (mvpolyPolyDef_42 E₁ E₂ (coreArithmeticDef_22 k v)) E₂)| ≤ β)
    (hb : |b - norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 k) (fun v => convexMeasureDef_462 T j α (mvpolyPolyDef_42 E₁ E₂ (coreArithmeticDef_22 k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * absDef_16 η) := by
  obtain ⟨h₁, -⟩ := matrix_linear_prop_lem_932 hw hj hk hkp hα hα' hE Q T
  set x := fun v : Fin k => convexMeasureDef_462 T j α (mvpolyPolyDef_42 E₁ E₂ (coreArithmeticDef_22 k v)) E₂
  have hk₀ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.convex_measure_le_lem_1784]
  have h_deriv_hyp_20 : 0 ≤ absDef_16 η := by linarith [hw.prop_fld_1486, hw.pos]
  have hS := sum_le_lem_174 p (inj_eq_lem_146 (AlgClosureLoc6 p) p hkp) x Q
  have hsq := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₁ v
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun v => norm_integral_eq_of_measurable_lem (x v))
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => ha v
  simp only [Finset.sum_sub_distrib, mul_pow, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq hcs hsum
  have hab : |∑ v, a v - ∑ v, norm_integral_eq_of_measurable_lem (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left hsum (by linarith))
  have hx : ∀ v, norm_integral_eq_of_measurable_lem (x v) ≤ 2 * lo η lam * (√n * √(absDef_16 η)) := fun v => by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact matrix_linear_le_lem_580 T hj ⟨by linarith, hα'⟩ h_deriv_hyp_20 hlo (convex_measure_eq_lem_7176 hE _) (convex_measure_iff_lem_102.1 hE).2.1
  have IsConvexMeasureExistsPred82 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hx v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at IsConvexMeasureExistsPred82
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (j.zero_le.trans_lt hj)
  have key := witt_subspace_le_lem_792 (k := k) (l := lo η lam) (η := η) (by linarith) hlo
    (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn) (Real.sqrt_nonneg _) hη
    ((abs_nonneg _).trans hb) hβ (Finset.sum_nonneg fun v _ => convex_measure_eq_zero_lem_728 _) IsConvexMeasureExistsPred82
  have hc := matrix_linear_le_of_abs_lem_12 (convex_measure_eq_zero_lem_728 _) hS hab hb (m := k * lo η lam * (polynomial_rings_prop_lem_12 η lam - lo η lam))
    (by nlinarith)
  rw [Real.sq_sqrt h_deriv_hyp_20] at key
  nlinarith [mul_le_mul_of_nonneg_left hw.len (by positivity : (0 : ℝ) ≤ k * lo η lam)]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
