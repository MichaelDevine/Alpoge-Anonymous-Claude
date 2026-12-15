module

public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart9

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
open CoreArithmeticNs3666

theorem matrix_linear_le_of_abs_lem_12 {a b Z S β m : ℝ} (hS : 0 ≤ S) (h_le_hyp_5150 : S ≤ Z) (ha : |a - Z| ≤ β) (hb : |b - S| ≤ β)
    (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = S + u := ⟨b - S, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, a = Z + v := ⟨a - Z, by ring⟩
  rw [add_sub_cancel_left, abs_le] at ha hb
  have hβ : 0 ≤ β := by linarith [ha.1, ha.2]
  have main : S * (Z - S) ≤ m := by nlinarith
  have h₁ : S * v ≤ S * β := mul_le_mul_of_nonneg_left ha.2 hS
  have h₂ : u * (Z - S) ≤ β * (Z - S) := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.2 h_le_hyp_5150)
  have h₃ : -u * S ≤ β * S := mul_le_mul_of_nonneg_right (by linarith [hb.1]) hS
  have h₄ : β * S ≤ β * Z := mul_le_mul_of_nonneg_left h_le_hyp_5150 hβ
  have h₅ : u * v ≤ β ^ 2 := by nlinarith [sq_nonneg (u - v), sq_le_sq' ha.1 ha.2, sq_le_sq' hb.1 hb.2]
  nlinarith [sq_nonneg u, sq_nonneg β]

def coreArithmeticDef_22 (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem inj_eq_lem_146 (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (coreArithmeticDef_22 k v : K) := fun v w h => by
  simp only [coreArithmeticDef_22, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

theorem matrix_linear_eq_lem_3684 (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    matrixMatrixDef_262 K !![1, ((v : ℕ) : ℤ); 0, 1] = ConvexMeasureNs2026.matrixDef_26 (((coreArithmeticDef_22 k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ConvexMeasureNs2026.matrixDef_26, matrixMatrixDef_262, coreArithmeticDef_22]

def injDef_72 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (hk : Function.Injective fun v => (coreArithmeticDef_22 k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R) : ConvexMeasureNs2026.Data2 M k where
  g v := matrixMatrixDef_262 K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [matrixMatrixDef_262, Matrix.det_fin_two]
  IsMatrixLePred24 v w h e := h (hk (by simpa [matrixMatrixDef_262, coreArithmeticDef_22, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem matrix_linear_prop_lem_318 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k)
    (hg : ∀ v, D.g v = matrixMatrixDef_262 K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ} (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.MatrixLinearNs2764 ((Q : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun v => by simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg, matrixMatrixDef_262] using hQ v⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {n j k : ℕ} {lam η α : ℝ} (S : ConvexMeasureIncNs CoreArithmeticNs632 n lam η)

theorem core_arithmetic_le_lem_2512 (hk : k ≤ p) (D : ConvexMeasureNs2026.Data2 CoreArithmeticNs632.M k) (hg : ∀ v, D.g v = matrixMatrixDef_262 _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.MatrixLinearNs2764 (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.convex_measure_eq_lem_120 (Q, (1 : ℤ))) (S.convexMeasureDef_4 (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 k) x Q)) ≤ ∑ v, dist (D.z v) (S.convexMeasureDef_4 (x v)) := by
  have hc := inj_eq_lem_146 (AlgebraicClosure (ZMod p)) p hk
  have e : D.convex_measure_eq_lem_120 (Q, (1 : ℤ)) = IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 k) D.z Q := by
    rw [convex_measure_eq_lem_7674 p hc CoreArithmeticNs632.mass D (fun v => (hg v).trans (matrix_linear_eq_lem_3684 _ v)), ← D.convex_measure_ne_zero_lem_170 hQ, Int.cast_one]
  rw [e, ConvexMeasureIncNs.convexMeasureDef_4, ← convex_measure_prop_lem_618 p hc]
  exact sum_le_lem_792 p hc _ _ Q

def convexMeasureDef_462 {W : primeZmodDef_40 p} (T : TowerConstants W n lam η) (j : ℕ) (α : ℝ) (E E' : towerBound → ZMod (p ^ n)) : W.M.F :=
  zmodDef_76 η lam • (T.PolynomialRingsNs2238 j α E ⊞₂ T.G j E')

theorem matrix_linear_le_of_zmod_lem {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : towerBound → ℤ} (hX : Loc X) (hY : Loc Y)
    {z : CoreArithmeticNs632.M.F} {δ : ℝ} (h : ∀ E E', ConvexMeasureNs1482 s E X → ConvexMeasureNs1482 s E' Y → dist z (S.convexMeasureDef_4 (convexMeasureDef_462 S.T j α E E')) ≤ δ) (g : convexMeasureDef_312)
    {E E' : towerBound → ZMod (p ^ n)} (hE : ConvexMeasureNs1482 s E (convex_measure_eq_lem_1760 g X)) (h_exp_le_hyp_114 : ConvexMeasureNs1482 s E' (convex_measure_eq_lem_1760 g Y)) :
    dist (g • z) (S.convexMeasureDef_4 (convexMeasureDef_462 S.T j α E E')) ≤ δ := by
  refine le_of_eq_of_le ?_ (h _ _ (convex_measure_prop_of_zmod_lem_34 hE hX) (convex_measure_prop_of_zmod_lem_34 h_exp_le_hyp_114 hY))
  rw [← dist_smul g⁻¹, inv_smul_smul, ← S.convex_measure_eq_lem_6066, convexMeasureDef_462, convexMeasureDef_462, smul_comm, convex_measure_eq_lem_3814, (convex_measure_lt_lem_284 S.T hj hα).eqv _ _ hE.1,
    (S.T.convex_measure_le_lem_3974 j hj.le).eqv _ _ h_exp_le_hyp_114.1]

theorem matrix_linear_le_lem_580 {W : primeZmodDef_40 p} (T : TowerConstants W n lam η) (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ absDef_16 η)
    (hl : 0 ≤ lo η lam) {E E'} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_462 T j α E E') ≤ 2 * lo η lam * √(n * absDef_16 η) := by
  rw [convexMeasureDef_462, convex_measure_eq_lem_6884, zmodDef_76, Real.coe_toNNReal _ hl]
  have := (convex_measure_le_lem_1508 _ _).trans (add_le_add (convex_measure_le_lem_390 T hj hα hw hE) (convex_measure_le_of_zmod_lem_48 T hj.le hw h_exp_le_hyp_114))
  nlinarith

theorem witt_subspace_le_lem_792 {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν) (hω : 0 ≤ ω)
    (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (h_le_hyp_14048 : 0 ≤ Z) (IsConvexMeasureExistsPred82 : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have h_le_hyp_8702 : 0 < τ := by linarith
  have h₁ : k * l * ((1 + η) * l * ω ^ 2) ≤ (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) :=
    calc _ = (1 + η) * (k * l ^ 2 * ω ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h₂ : 2 * β * Z ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β * Z ≤ 2 * (l * ω / (8 * ν * τ)) * (k * (2 * l * (ν * ω))) := by gcongr
      _ = 1 / 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by field_simp; ring
      _ ≤ _ := by
        have : 0 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) := by positivity
        linarith
  have h₃ : 2 * β ^ 2 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β ^ 2 ≤ 2 * (l * ω / (8 * ν * τ)) ^ 2 := by gcongr
      _ = 1 / τ * (1 / (32 * ν ^ 2 * τ) * l ^ 2 * ω ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ hk
        rw [div_le_one (by positivity)]
        nlinarith [one_le_pow₀ (n := 2) hν]
  have : (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) = (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) + 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by
    ring
  linarith

variable (hw : ConvexMeasureNs1968 η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1)
  {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem matrix_linear_prop_lem_932 {W : primeZmodDef_40 p} (T : TowerConstants W n lam η) :
    let x := fun v : Fin k => convexMeasureDef_462 T j α (mvpolyPolyDef_42 E₁ E₂ (coreArithmeticDef_22 k v)) E₂
    (∀ v, (k * norm_integral_eq_of_measurable_lem (x v)) ^ 2 - norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 k) x Q) ^ 2 ≤ 2 * k * lo η lam * (polynomial_rings_prop_lem_12 η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * zmodDef_76 η lam)⁻¹ • IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 k) x Q)
      (T.PolynomialRingsNs2238 j (α - 1 / k) (mvpolyPolyDef_42 E₁ E₂ Q) ⊞₂ T.PolynomialRingsNs2238 j (1 / k) E₂) ≤ η * √(2 * absDef_16 η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  refine T.core_arithmetic_prop_of_exp_lem_12 j hj k (coreArithmeticDef_22 k) Q α E₁ E₂ (by omega) (inj_eq_lem_146 _ p hkp) (le_trans ?_ hα) hα' hE
  rw [div_le_iff₀ (by linarith)]
  linarith [hw.exp_le_of_log_lem_10, hw.small]

include hl
theorem matrix_linear_le_lem_1970 {h : CoreArithmeticNs632.M.F} {e : ℝ}
    (hh : dist h (S.convexMeasureDef_4 (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 k) (fun v => convexMeasureDef_462 S.T j α (mvpolyPolyDef_42 E₁ E₂ (coreArithmeticDef_22 k v)) E₂) Q)) ≤ k * lo η lam * e) :
    dist (((k : ℝ≥0) * zmodDef_76 η lam)⁻¹ • h) (S.convexMeasureDef_4 (S.T.PolynomialRingsNs2238 j (α - 1 / k) (mvpolyPolyDef_42 E₁ E₂ Q) ⊞₂ S.T.PolynomialRingsNs2238 j (1 / k) E₂)) ≤
      e + 2 * η * √(absDef_16 η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 < lo η lam := by linarith [hw.convex_measure_le_lem_1784]
  have h₁ := (matrix_linear_prop_lem_932 hw hj hk hkp hα hα' hE Q S.T).2
  rw [← S.prime_iff_lem_38, S.convex_measure_eq_zero_lem_566] at h₁
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (h₁.trans ?_))
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, zmodDef_76, Real.coe_toNNReal _ hlo.le,
      inv_mul_le_iff₀ (by positivity)]
    exact hh
  · have : √(2 * absDef_16 η) ≤ 2 * √(absDef_16 η) := by
      rw [Real.sqrt_mul two_pos.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have := hw.pos
    calc η * √(2 * absDef_16 η) / k ≤ η * (2 * √(absDef_16 η)) / k := by gcongr
      _ = _ := by ring

theorem sum_le_of_abs_lem_10 {W : primeZmodDef_40 p} (T : TowerConstants W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / √t)
    (hβ : β ≤ lo η lam * √(absDef_16 η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - norm_integral_eq_of_measurable_lem (convexMeasureDef_462 T j α (mvpolyPolyDef_42 E₁ E₂ (coreArithmeticDef_22 k v)) E₂)| ≤ β)
    (hb : |b - norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 k) (fun v => convexMeasureDef_462 T j α (mvpolyPolyDef_42 E₁ E₂ (coreArithmeticDef_22 k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * absDef_16 η) := by
  set x := fun v : Fin k => convexMeasureDef_462 T j α (mvpolyPolyDef_42 E₁ E₂ (coreArithmeticDef_22 k v)) E₂ with hx
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.convex_measure_le_lem_1784]
  have hw0 : 0 ≤ absDef_16 η := by linarith [hw.prop_fld_1486, hw.pos]
  have h_le_hyp_14048 : 0 ≤ ∑ v, norm_integral_eq_of_measurable_lem (x v) := Finset.sum_nonneg fun v _ => convex_measure_eq_zero_lem_728 _
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v => norm_integral_eq_of_measurable_lem (x v)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have IsConvexMeasureExistsPred82 : ∑ v, norm_integral_eq_of_measurable_lem (x v) ≤ k * norm_integral_eq_of_measurable_lem (x v₀) := by simpa using Finset.sum_le_card_nsmul _ _ _ hv₀
  have hm := (matrix_linear_prop_lem_932 hw hj hk hkp hα hα' hE Q T).1 v₀
  have hsum : |∑ v, a v - ∑ v, norm_integral_eq_of_measurable_lem (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < k by linarith))
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => ha v
  refine (matrix_linear_le_of_abs_lem_12 (m := k * lo η lam * ((1 + η) * lo η lam * √(absDef_16 η) ^ 2)) (convex_measure_eq_zero_lem_728 _)
    (sum_le_lem_174 p (inj_eq_lem_146 _ p hkp) x Q) hsum hb ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left hw.len (show 0 ≤ 2 * k * lo η lam by positivity)
    rw [Real.sq_sqrt hw0]
    linarith [pow_le_pow_left₀ h_le_hyp_14048 IsConvexMeasureExistsPred82 2]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have := witt_subspace_le_lem_792 (k := k)     (by linarith) hlo (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn)
      (Real.sqrt_nonneg (absDef_16 η)) hη ((abs_nonneg _).trans hb) hβ h_le_hyp_14048 (IsConvexMeasureExistsPred82.trans ?_)
    · rwa [Real.sq_sqrt hw0] at this ⊢
    · gcongr
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact matrix_linear_le_lem_580 T hj ⟨by linarith, hα'⟩ hw0 hlo (convex_measure_eq_lem_7176 hE _) (convex_measure_iff_lem_102.1 hE).2.1

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
