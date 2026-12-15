import Proofs.MatrixLinear.CoreArithmeticNs3740CardIff18
import Proofs.MatrixLinear.AMatrixLinearEqPart5
import Proofs.CoreArithmetic.CoreArithmeticNs3758CoreArithmeticEq
import Proofs.CoreArithmetic.RArtinGaloisLt
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix PureShimura.L
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint IsPolynomialRingsNeZeroPred)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 CoreArithmeticNs2402 Dual CoreArithmeticNs632 MatrixLinearNs466 matrixLinearDef_1292 submodule_iff_lem_102 tensor_liouville_eventually_of_submodule_lem submodule_le_lem_34 tensor_liouville_mem_lem_48 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836 CombinatoricsGraphNs324 ideal_eq_lem_78 artin_galois_exists_of_prod_lem)
open scoped N.CoreArithmeticNs3758
scoped notation:max "𝐐[" D ", " y "]" => N.A.CoreArithmeticNs2378 (N.CoreArithmeticNs3758.abs_ne_zero_lem_140 D) (N.CoreArithmeticNs3758.polynomial_rings_eq_lem_48 D y)
variable {n : ℕ} {D : PolynomialRingsNs280} {x y u v h : IsPolynomialRingsEqPred490 D.n ℝ} {g : CoreArithmeticNs1920 D.n ℝ} {P : matrixLinearDef_768 D.n} {T : ℝ}

theorem matrix_linear_eq_zero_lem_976 (y v : IsPolynomialRingsEqPred490 D.n ℝ) : euclid_norm_eq_lem_8 D y v = 𝐐[D, y] v v := (ideal_eq_lem_78 y v v).symm
theorem card_prod_eq_lem_8 (D : PolynomialRingsNs280) : CombinatoricsGraphNs324 D := N.CoreArithmeticNs3758.matrixLinearDef_510 artin_galois_eq_lem_2426 core_arithmetic_eq_lem_13940 core_arithmetic_eq_lem_18636 N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762
  (N.MatrixLinearNs1484.core_arithmetic_le_lem_5768 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 (N.CoreArithmeticNs2508.abelian_heights_le_lem_94 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478) N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762)
theorem matrix_linear_le_lem_368 (h : y ∈ D.X) : SchemesCurvesNs156 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) := artin_galois_exists_of_prod_lem (matrix_linear_mem_lem_2604 h)

theorem norm_le_lem_1184 {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) + 1 ≤ T ^ n := by
  have : (m : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast l.trans_lt Nat.lt_two_pow_self
  exact this.trans (pow_le_pow_left₀ zero_le_two t n)
theorem matrix_linear_le_lem_1394 {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) ≤ T ^ n := by linarith [norm_le_lem_1184 l t]
theorem computable_le_lem_16 (t : 2 ≤ T) {i j : ℕ} (l : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ (by linarith) l
theorem core_arithmetic_eq_lem_14088 (t : 2 ≤ T) {i : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ i) : a + b ≤ T ^ (i + 1) := by
  have : 0 ≤ T ^ i := by positivity
  rw [pow_succ]
  nlinarith
theorem artin_galois_le_lem_212 (t : 2 ≤ T) {i j : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) := by
  rw [pow_add]
  exact mul_le_mul k l z (by positivity)
theorem det_abs_le_lem_12 {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) {A : CoreArithmeticNs1920 m ℝ} (k : ∀ i j, |A i j| ≤ T) : |A.det| ≤ T ^ (n * n + n) := by
  have := det_le (abv := AbsoluteValue.abs) k
  rw [Fintype.card_fin, nsmul_eq_mul] at this
  refine le_trans this (artin_galois_le_lem_212 t ?_ (computable_le_lem_16 t l) (by positivity))
  have e : (m.factorial : ℝ) ≤ m ^ m := by exact_mod_cast m.factorial_le_pow
  exact e.trans ((pow_le_pow_left₀ m.cast_nonneg (matrix_linear_le_lem_1394 l t) m).trans ((pow_mul T n m).ge.trans (computable_le_lem_16 t (by gcongr))))
theorem card_abs_le_lem_130 {r : ℝ} (k : ∃ m : ℤ, r = m) (z : r ≠ 0) : 1 ≤ r ^ 2 := by
  obtain ⟨m, rfl⟩ := k
  exact_mod_cast sq_pos_of_ne_zero (Int.cast_ne_zero.1 z)

@[simp] theorem matrix_eq_lem_2058 (v : IsPolynomialRingsEqPred490 n ℤ) (i : Fin n) : card_iff_lem_18 v i = v i := Rat.cast_intCast _
theorem submodule_abs_exists_lem_46 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : IsPolynomialRingsEqPred490 n ℤ) : card_iff_lem_18 (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ card_iff_lem_18 v :=
  funext fun i => by simp [mulVec, dotProduct]
theorem inj_eq_lem_130 : Function.Injective (card_iff_lem_18 (n := n)) := fun a b e => funext fun i => by simpa using congrFun e i
theorem submodule_matrix_eq_zero_lem_8 : matrix_linear_mem_lem_2370 D.L ℝ = (matrix_linear_mem_lem_2370 D.L ℤ).map (Int.cast : ℤ → ℝ) := rfl
theorem matrix_linear_eq_lem_1802 (a b : IsPolynomialRingsEqPred490 D.n ℤ) : ⁅card_iff_lem_18 a, card_iff_lem_18 b⁆ = card_iff_lem_18 (ad D.L ℤ a *ᵥ b) := (congrArg (· *ᵥ card_iff_lem_18 b) (N.CoreArithmeticNs3758.matrix_sum_eq_zero_lem_8 a)).trans (submodule_abs_exists_lem_46 _ b).symm
theorem matrix_linear_eq_lem_9642 (a b : IsPolynomialRingsEqPred490 D.n ℤ) : abs_ne_zero_lem_140 D (card_iff_lem_18 a) (card_iff_lem_18 b) = (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ b : ℤ) := by
  show card_iff_lem_18 a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ card_iff_lem_18 b = _
  rw [submodule_matrix_eq_zero_lem_8, ← submodule_abs_exists_lem_46]
  simp [dotProduct]
def matrixLinearDef_154 (n : ℕ) : IsPolynomialRingsEqPred490 n ℤ →+ IsPolynomialRingsEqPred490 n ℝ := .mk' card_iff_lem_18 fun _ _ => funext fun _ => by simp
def abelianHeightsDef_72 (n : ℕ) : AddSubgroup (IsPolynomialRingsEqPred490 n ℝ) := (matrixLinearDef_154 n).range
theorem matrix_linear_mem_lem_484 (a : IsPolynomialRingsEqPred490 n ℤ) : card_iff_lem_18 a ∈ abelianHeightsDef_72 n := ⟨a, rfl⟩
theorem matrix_linear_exists_lem_448 : u ∈ abelianHeightsDef_72 D.n → v ∈ abelianHeightsDef_72 D.n → ⁅u, v⁆ ∈ abelianHeightsDef_72 D.n := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, (matrix_linear_eq_lem_1802 a b).symm⟩
theorem matrix_linear_mem_lem_2428 : u ∈ abelianHeightsDef_72 D.n → v ∈ abelianHeightsDef_72 D.n → ∃ m : ℤ, abs_ne_zero_lem_140 D u v = m := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, matrix_linear_eq_lem_9642 a b⟩
theorem matrix_linear_exists_lem_392 (A : CoreArithmeticNs1920 n ℤ) {u : IsPolynomialRingsEqPred490 n ℝ} : u ∈ abelianHeightsDef_72 n → A.map (Int.cast : ℤ → ℝ) *ᵥ u ∈ abelianHeightsDef_72 n := by
  rintro ⟨a, rfl⟩
  exact ⟨_, submodule_abs_exists_lem_46 A a⟩
theorem matrix_linear_mem_lem_1932 {c : ℝ} (k : ∃ m : ℤ, c = m) {u : IsPolynomialRingsEqPred490 n ℝ} (a : u ∈ abelianHeightsDef_72 n) : c • u ∈ abelianHeightsDef_72 n := by
  obtain ⟨m, rfl⟩ := k
  rw [Int.cast_smul_eq_zsmul]
  exact zsmul_mem a m
theorem matrix_eq_lem_1448 {t : CoreArithmeticNs1920 n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) : ∃ A : CoreArithmeticNs1920 n ℤ, A.map (Int.cast : ℤ → ℝ) = (q : ℝ) • artin_galois_iff_lem_86 t := by
  choose c hc using k
  refine ⟨of fun i j => (t i j).num * c i j, Matrix.ext fun i j => ?_⟩
  have : (((t i j).num * c i j : ℤ) : ℚ) = q * t i j := by
    rw [hc i j]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  show (((t i j).num * c i j : ℤ) : ℝ) = q * (t i j : ℝ)
  exact_mod_cast this
theorem matrix_linear_mem_lem_1806 {t : CoreArithmeticNs1920 n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) {u : IsPolynomialRingsEqPred490 n ℝ} (a : u ∈ abelianHeightsDef_72 n) : (q : ℝ) • artin_galois_iff_lem_86 t *ᵥ u ∈ abelianHeightsDef_72 n := by
  obtain ⟨A, e⟩ := matrix_eq_lem_1448 k
  rw [← smul_mulVec, ← e]
  exact matrix_linear_exists_lem_392 A a

def combinatoricsGraphDef_40 (P : matrixLinearDef_768 D.n) : Module.Basis (Fin D.n) ℝ (IsPolynomialRingsEqPred490 D.n ℝ) := .ofEquivFun (toLin'OfInv (matrix_linear_eq_lem_8980 P).1 (matrix_linear_eq_lem_8980 P).2)
theorem matrix_linear_eq_lem_410 (x : IsPolynomialRingsEqPred490 D.n ℝ) (i : Fin D.n) : (combinatoricsGraphDef_40 P).repr x i = (artinGaloisDef_1108 ℝ P⁻¹ *ᵥ x) i := rfl
theorem mvpoly_poly_eq_lem_456 (i : Fin D.n) : combinatoricsGraphDef_40 P i = artinGaloisDef_1108 ℝ P *ᵥ Pi.single i 1 := congrFun (Module.Basis.coe_ofEquivFun _) i
theorem matrix_linear_mem_lem_56 (i : Fin D.n) : combinatoricsGraphDef_40 P i = card_iff_lem_18 (P.1ᵀ i) := (mvpoly_poly_eq_lem_456 i).trans (funext fun j => by simp)
theorem matrix_linear_exists_lem_610 (i : Fin D.n) : combinatoricsGraphDef_40 P i ∈ abelianHeightsDef_72 D.n := ⟨_, (matrix_linear_mem_lem_56 i).symm⟩
theorem matrix_linear_eq_lem_2812 (a : u ∈ abelianHeightsDef_72 D.n) (i : Fin D.n) : ∃ m : ℤ, (combinatoricsGraphDef_40 P).repr u i = m :=
  let ⟨b, e⟩ := matrix_linear_exists_lem_392 P⁻¹.1 a
  ⟨b i, (congrFun e i).symm.trans (matrix_eq_lem_2058 b i)⟩
theorem card_prop_of_matrix_lem_6 (γ : matrixLinearDef_768 D.n) (i : Fin D.n) : combinatoricsGraphDef_40 (γ * P) i = artinGaloisDef_1108 ℝ γ *ᵥ combinatoricsGraphDef_40 P i := by rw [mvpoly_poly_eq_lem_456, mvpoly_poly_eq_lem_456, mulVec_mulVec, matrix_eq_lem_940]
theorem mvpoly_poly_card_le_lem_12 (c : IsPolynomialRingsEqPred490 D.n ℝ) : artinGaloisDef_1108 ℝ P *ᵥ c = ∑ i, c i • combinatoricsGraphDef_40 P i := by
  rw [← (combinatoricsGraphDef_40 P).sum_repr (artinGaloisDef_1108 ℝ P *ᵥ c)]
  simp only [matrix_linear_eq_lem_410, mulVec_mulVec, (matrix_linear_eq_lem_8980 P).2, one_mulVec]
def mvpoly_poly_tot_deg_le_lem_236 (P : matrixLinearDef_768 D.n) (i : Fin D.n) : IsPolynomialRingsEqPred490 D.n ℝ := card_iff_lem_18 ((matrix_linear_mem_lem_2370 D.L ℤ).adjugate *ᵥ P⁻¹.1 i)
def matrixDef_2 (D : PolynomialRingsNs280) : ℝ := ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℤ)
theorem matrix_eq_lem_1230 : matrixDef_2 D = (matrix_linear_mem_lem_2370 D.L ℝ).det := (Int.castRingHom ℝ).map_det _
theorem matrix_linear_ne_zero_lem_652 : matrixDef_2 D ≠ 0 := matrix_eq_lem_1230.trans_ne (det_ne_zero_lem_14 D.mem)
theorem matrix_linear_eq_lem_6460 (x : IsPolynomialRingsEqPred490 D.n ℝ) (i : Fin D.n) : abs_ne_zero_lem_140 D x (mvpoly_poly_tot_deg_le_lem_236 P i) = matrixDef_2 D * (combinatoricsGraphDef_40 P).repr x i := by
  rw [matrix_linear_eq_lem_410]
  show x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ card_iff_lem_18 _ = _
  rw [submodule_matrix_eq_zero_lem_8, ← submodule_abs_exists_lem_46, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  simp only [dotProduct, mulVec, matrixDef_2, Finset.mul_sum, matrix_eq_lem_2058, Pi.smul_apply, smul_eq_mul, Int.cast_mul, map_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem matrix_linear_eq_lem_9224 (a : N.MatrixLinearNs34 D g) (u v : IsPolynomialRingsEqPred490 D.n ℝ) : g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆ := MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 a.2 u v
theorem matrix_linear_eq_lem_10018 (a : N.MatrixLinearNs34 D g) (u v : IsPolynomialRingsEqPred490 D.n ℝ) : abs_ne_zero_lem_140 D (g *ᵥ u) (g *ᵥ v) = abs_ne_zero_lem_140 D u v := by
  show (g *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ g *ᵥ v = u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v
  rw [← vecMul_transpose _ u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, MatrixLinearNs2814.matrix_linear_mem_lem_2370 a.2 (mul_nonsing_inv _ a.1)]
theorem matrix_linear_eq_lem_11328 (a : N.MatrixLinearNs34 D g) (y v : IsPolynomialRingsEqPred490 D.n ℝ) : polynomial_rings_eq_lem_48 D (g *ᵥ y) (g *ᵥ v) = g *ᵥ polynomial_rings_eq_lem_48 D y v := by
  rw [(card_prod_eq_lem_8 D).mvpolyPolyDef_720, (card_prod_eq_lem_8 D).mvpolyPolyDef_720, mulVec_add, mulVec_smul, matrix_linear_eq_lem_9224 a, matrix_linear_eq_lem_9224 a]
theorem matrix_linear_exists_lem_320 (a : N.MatrixLinearNs34 D g) (y u v : IsPolynomialRingsEqPred490 D.n ℝ) : 𝐐[D, g *ᵥ y] (g *ᵥ u) (g *ᵥ v) = 𝐐[D, y] u v := by
  rw [SchemesCurvesNs156.ideal_eq_lem_78, SchemesCurvesNs156.ideal_eq_lem_78, matrix_linear_eq_lem_11328 a, matrix_linear_eq_lem_10018 a]
theorem matrix_linear_exists_lem_1008 (a : N.MatrixLinearNs34 D g) (v : IsPolynomialRingsEqPred490 D.n ℝ) : ∃ u, g *ᵥ u = v := ⟨g⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec]⟩
theorem det_mem_lem_34 {l : CoreArithmeticNs1920 D.n ℚ} (a : D.MatrixLinearNs62 D l) : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D (artin_galois_iff_lem_86 l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (bij_subset_lem a).1.1), submodule_abs_mem_lem_16 a.2.2⟩, a.2.2.2⟩
theorem matrix_linear_eq_lem_4614 {M : ℕ} {γ : matrixLinearDef_768 D.n} (a : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D (artinGaloisDef_1108 ℝ γ) :=
  have b := ((card_abs_eq_lem_4 D M).1 γ).1 a
  ⟨⟨isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 γ).1, matrix_linear_eq_lem_11240 b.1⟩, fun _ => WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 b.1⟩

theorem matrix_linear_le_lem_1386 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) : 𝐐[D, y] y y ≤ D.n := by
  obtain ⟨k, a, b⟩ := R.card_le_of_matrix_lem_4 (e := -(ad D.L ℝ y * ad D.L ℝ y)) (by
    rw [neg_mul_neg, mul_assoc, ← pow_three, h.1, mul_neg])
  rw [SchemesCurvesNs156.ideal_eq_lem_78, show polynomial_rings_eq_lem_48 D y y = y from matrix_eq_lem_2460, show abs_ne_zero_lem_140 D y y = _ from matrix_linear_eq_lem_12614 y y, ← trace_neg, b]
  exact_mod_cast a.trans_eq (Fintype.card_fin _)
theorem val_mem_lem {θ : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ} (C : SchemesCurvesNs156 (abs_ne_zero_lem_140 D) θ) (x v : IsPolynomialRingsEqPred490 D.n ℝ) :
    𝐐[D, x] v v ≤ (1 + 2 * CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) θ x x) * CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) θ v v := by
  have k : ∀ u, |abs_ne_zero_lem_140 D u u| ≤ CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) θ u u := fun u => abs_le_of_sq_le_sq' ((C.matrix_linear_eq_lem_6312 u u).trans_eq (pow_two _).symm) (C.complex_analytic_le_lem_20 u) |> abs_le.2
  have e := C.core_arithmetic_eq_lem_90 x v ⁅x, v⁆
  rw [SchemesCurvesNs156.ideal_eq_lem_78, (card_prod_eq_lem_8 D).mvpolyPolyDef_720, map_add, map_smul, smul_eq_mul]
  linarith [abs_le.1 (k v), abs_le.1 (k ⁅x, v⁆), C.mvpoly_poly_lin_indep_le_lem x v]

variable (D) in
def MatrixLinearNs1958 (x : IsPolynomialRingsEqPred490 D.n ℝ) (P : matrixLinearDef_768 D.n) (T : ℝ) : Prop := x ∈ D.X ∧ 2 ≤ T ∧ ∀ i, 𝐐[D, x] (combinatoricsGraphDef_40 P i) (combinatoricsGraphDef_40 P i) ≤ T
theorem MatrixLinearNs1958.IsConvexMeasureLePred100 (s : MatrixLinearNs1958 D x P T) {Z : ℕ} (l : T ≤ Z) : MatrixLinearReductionNs D Z x := ⟨s.1, fun a a0 => by
  have C := matrix_linear_le_lem_368 s.1
  obtain ⟨i, k⟩ : ∃ i, abs_ne_zero_lem_140 D (combinatoricsGraphDef_40 P i) (card_iff_lem_18 a) ≠ 0 := not_forall.1 fun z => a0 (inj_eq_lem_130 ((C.polynomial_rings_dvd_of_mvpoly_poly_lem fun u =>
    LinearMap.congr_fun ((combinatoricsGraphDef_40 P).ext (f₁ := (abs_ne_zero_lem_140 D).flip (card_iff_lem_18 a)) (f₂ := 0) z) u).trans (map_zero (matrixLinearDef_154 _)).symm))
  exact (card_abs_le_lem_130 (matrix_linear_mem_lem_2428 (matrix_linear_exists_lem_610 i) (matrix_linear_mem_lem_484 a)) k).trans ((C.matrix_linear_eq_lem_6312 _ _).trans ((mul_le_mul_of_nonneg_right ((s.2.2 i).trans l)
    (C.complex_analytic_le_lem_20 _)).trans_eq (congrArg _ (ideal_eq_lem_78 _ _ _))))⟩
theorem artin_galois_prop_lem_674 {Z : ℕ} (s : MatrixLinearReductionNs D Z x) (a : u ∈ abelianHeightsDef_72 D.n) (z : u ≠ 0) : 1 ≤ Z * 𝐐[D, x] u u := by
  obtain ⟨b, rfl⟩ := a
  exact (s.2 b fun e => z (e ▸ map_zero _)).trans_eq (congrArg _ (ideal_eq_lem_78 _ _ _).symm)
theorem MatrixLinearNs1958.mono (s : MatrixLinearNs1958 D x P T) {T' : ℝ} (l : T ≤ T') : MatrixLinearNs1958 D x P T' := ⟨s.1, s.2.1.trans l, fun i => (s.2.2 i).trans l⟩
theorem core_arithmetic_eq_lem_5852 (h : x ∈ D.X) {A : ℝ} (k : ∀ i, (combinatoricsGraphDef_40 P).repr v i ^ 2 * 𝐐[D, x] (combinatoricsGraphDef_40 P i) (combinatoricsGraphDef_40 P i) ≤ A) :
    𝐐[D, x] v v ≤ D.n ^ 2 * A := by
  have := (matrix_linear_le_lem_368 h).card_sum_le_lem_124 (s := Finset.univ) fun i _ => (matrix_linear_le_lem_2160 _ _).trans_le (k i)
  rwa [(combinatoricsGraphDef_40 P).sum_repr, Finset.card_univ, Fintype.card_fin] at this
def complexAnalyticDef_42 (n : ℕ) : ℕ := 2 * (n * n) + 4 * n + 1
theorem MatrixLinearNs1958.det_sum_exists_lem (s : MatrixLinearNs1958 D x P T) (l : D.n ≤ n) : matrixDef_2 D ^ 2 ≤ T ^ complexAnalyticDef_42 n ∧ ∀ i, 𝐐[D, x] (mvpoly_poly_tot_deg_le_lem_236 P i) (mvpoly_poly_tot_deg_le_lem_236 P i) ≤ T ^ complexAnalyticDef_42 n := by
  have C := matrix_linear_le_lem_368 s.1
  have t := s.2.1
  obtain ⟨K, hK⟩ : ∃ K, K = (artinGaloisDef_1108 ℝ P)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ * artinGaloisDef_1108 ℝ P := ⟨_, rfl⟩
  have linear_recurrence_eq_lem_476 : ∀ c j, (K *ᵥ c) j = abs_ne_zero_lem_140 D (combinatoricsGraphDef_40 P j) (artinGaloisDef_1108 ℝ P *ᵥ c) := fun c j => by
    show _ = combinatoricsGraphDef_40 P j ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ _
    rw [mvpoly_poly_eq_lem_456, ← vecMul_transpose _ (Pi.single j 1), ← dotProduct_mulVec, single_dotProduct, one_mul, mulVec_mulVec,
      mulVec_mulVec, hK]
  have linear_recurrence_eq_lem_486 : ∀ i j, |K i j| ≤ T := fun i j => by
    have := linear_recurrence_eq_lem_476 (Pi.single j 1) i
    rw [← mvpoly_poly_eq_lem_456, mulVec_single_one] at this
    refine abs_le.2 (abs_le_of_sq_le_sq' (((congrArg (· ^ 2) this).trans_le (C.matrix_linear_eq_lem_6312 _ _)).trans ?_) (by linarith))
    exact (mul_le_mul (s.2.2 i) (s.2.2 j) (C.complex_analytic_le_lem_20 _) (by linarith)).trans_eq (pow_two _).symm
  have linear_recurrence_eq_lem_500 : K.det = matrixDef_2 D := by
    have : (artinGaloisDef_1108 ℝ P).det * (artinGaloisDef_1108 ℝ P).det = 1 := by
      rw [show (artinGaloisDef_1108 ℝ P).det = ((P.1.det : ℤ) : ℝ) from ((Int.castRingHom ℝ).map_det _).symm]
      exact_mod_cast Int.isUnit_mul_self ((isUnit_iff_isUnit_det _).1 P.isUnit)
    rw [hK, det_mul, det_mul, det_transpose, matrix_eq_lem_1230, mul_right_comm, this, one_mul]
  have sq : ∀ r, |r| ≤ T ^ (n * n + n) → r ^ 2 ≤ T ^ (n * n + n + (n * n + n)) := fun r a => by
    rw [← sq_abs, pow_two]
    exact artin_galois_le_lem_212 t a a (abs_nonneg _)
  refine ⟨(sq _ (linear_recurrence_eq_lem_500 ▸ det_abs_le_lem_12 l t linear_recurrence_eq_lem_486)).trans (computable_le_lem_16 t (by rw [complexAnalyticDef_42]; omega)), fun i => ?_⟩
  have linear_recurrence_eq_lem_320 : K *ᵥ artinGaloisDef_1108 ℝ P⁻¹ *ᵥ mvpoly_poly_tot_deg_le_lem_236 P i = matrixDef_2 D • Pi.single i 1 := funext fun j => by
    rw [linear_recurrence_eq_lem_476, mulVec_mulVec, (matrix_linear_eq_lem_8980 P).1, one_mulVec, matrix_linear_eq_lem_6460, Module.Basis.repr_self, Finsupp.single_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
  replace linear_recurrence_eq_lem_320 := congrArg (K.adjugate *ᵥ ·) linear_recurrence_eq_lem_320
  simp only [mulVec_mulVec _ K.adjugate, adjugate_mul, linear_recurrence_eq_lem_500, smul_mulVec, one_mulVec, mulVec_smul, mulVec_single_one] at linear_recurrence_eq_lem_320
  replace linear_recurrence_eq_lem_320 := smul_right_injective _ matrix_linear_ne_zero_lem_652 linear_recurrence_eq_lem_320
  refine (core_arithmetic_eq_lem_5852 s.1 (P := P) fun j => artin_galois_le_lem_212 t (sq _ ?_) ((s.2.2 j).trans_eq (pow_one T).symm) (C.complex_analytic_le_lem_20 _)).trans
    ((artin_galois_le_lem_212 t ((pow_two _).trans_le (artin_galois_le_lem_212 t (matrix_linear_le_lem_1394 l t) (matrix_linear_le_lem_1394 l t) (Nat.cast_nonneg _))) le_rfl (by positivity)).trans
      (computable_le_lem_16 t (by rw [complexAnalyticDef_42]; omega)))
  rw [matrix_linear_eq_lem_410, linear_recurrence_eq_lem_320, col_apply, adjugate_apply]
  refine det_abs_le_lem_12 l t fun a b => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by rw [abs_one]; linarith, by rw [abs_zero]; linarith, linear_recurrence_eq_lem_486 a b]
theorem mvpolyPolySuppDef_10 (h : x ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) (i : Fin D.n) : (combinatoricsGraphDef_40 P).repr v i ^ 2 ≤ 𝐐[D, x] v v * 𝐐[D, x] (mvpoly_poly_tot_deg_le_lem_236 P i) (mvpoly_poly_tot_deg_le_lem_236 P i) := by
  refine le_trans ?_ ((matrix_linear_le_lem_368 h).matrix_linear_eq_lem_6312 _ _)
  rw [matrix_linear_eq_lem_6460, mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (card_abs_le_lem_130 ⟨_, rfl⟩ matrix_linear_ne_zero_lem_652)

def matrixLinearDef_1582 (a : Fin n → ℤ) (o : Option (Fin n)) : ℤ := o.elim 0 a
theorem submodule_eq_lem_358 (a : Option (Fin D.n) → ℤ) (b : ℤ) : matrixLinearDef_666 (CoreArithmeticNs2910 P (a ∘ some) b) = CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a b :=
  le_antisymm (submodule_iff_lem_198.2 ((Submodule.span_le (p := N.CoreArithmeticNs3758.artin_galois_le_lem_2234 (CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a b))).2 (Set.image_subset_iff.2 fun i l =>
    (matrix_linear_mem_lem_56 (P := P) i ▸ submodule_le_lem_34 l (tensor_liouville_mem_lem_48 i) : card_iff_lem_18 (P.1ᵀ i) ∈ CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a b))))
    (tensor_liouville_eventually_of_submodule_lem fun i l => (matrix_linear_mem_lem_56 (P := P) i).symm ▸ submodule_iff_lem_144 (Submodule.subset_span ⟨i, l, rfl⟩))
theorem matrix_linear_eq_lem_8452 (φ : ℝ →ₗ[ℚ] ℚ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (z : IsPolynomialRingsEqPred490 D.n ℚ) : (φ ∘ x) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ z = φ (abs_ne_zero_lem_140 D (matrix_linear_prop_of_prime_lem_26 z) x) := by
  have : matrix_linear_mem_lem_2370 D.L ℝ = submoduleMatrixMatrixDef_2 (matrix_linear_mem_lem_2370 D.L ℚ) := Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  show _ = φ (matrix_linear_prop_of_prime_lem_26 z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x)
  rw [matrix_linear_eq_lem_2948, ← matrix_iff_lem_134, this]
  simp only [dotProduct, map_sum, matrix_linear_prop_of_prime_lem_26, ← Rat.smul_def, map_smul, smul_eq_mul, Function.comp_apply]
theorem matrix_linear_iff_of_submodule_lem_6 {W : ℤ → MatrixLinearNs1520 D.n} {V : ℤ → Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (e : ∀ b, matrixLinearDef_666 (W b) = V b) :
    N.FilteredRingGrading D W ↔ CoreArithmeticNs2402 V ∧ Dual (abs_ne_zero_lem_140 D) V := by
  obtain rfl := funext e
  have z : matrixLinearDef_666 (⊥ : MatrixLinearNs1520 D.n) = ⊥ := le_bot_iff.1 (submodule_iff_lem_198.2 fun x (k : x = 0) => funext fun i => by simp [k, matrix_linear_prop_of_prime_lem_26])
  have k : ∀ (S : MatrixLinearNs1520 D.n) x, (∀ u ∈ matrixLinearDef_666 S, abs_ne_zero_lem_140 D u x = 0) ↔ ∀ u ∈ S, abs_ne_zero_lem_140 D (matrix_linear_prop_of_prime_lem_26 u) x = 0 := fun S x =>
    submodule_iff_lem_198 (W := LinearMap.ker ((abs_ne_zero_lem_140 D).flip x))
  have k' : ∀ u x, abs_ne_zero_lem_140 D (matrix_linear_prop_of_prime_lem_26 u) (matrix_linear_prop_of_prime_lem_26 x) = 0 ↔ x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ u = 0 := fun u x => by
    rw [show abs_ne_zero_lem_140 D (matrix_linear_prop_of_prime_lem_26 u) (matrix_linear_prop_of_prime_lem_26 x) = _ from WittSubspaceNs26.matrix_linear_mem_lem_958 u x, Rat.cast_eq_zero, matrix_linear_eq_lem_2948]
  refine ⟨fun F => ⟨⟨fun _ _ l => matrix_linear_iff_lem_238.2 (F.anti l), F.coreArithmeticDef_324.imp fun b a => ⟨by rw [a.1, z], by
    rw [a.2]; exact top_le_iff.1 fun _ _ => matrix_linear_mem_lem_2534⟩, fun b c => matrix_linear_mem_of_submodule_lem_100 fun x m x' m' => submodule_iff_lem_144 (F.matrix_linear_le_of_matrix_lem_2 b c x m x' m')⟩,
    fun b x => ⟨fun m => (k _ _).2 fun u a => submodule_iff_lem_198 (W := LinearMap.ker (abs_ne_zero_lem_140 D (matrix_linear_prop_of_prime_lem_26 u))).2
      (fun w r => (k' _ _).2 ((F.dual b w).1 r u a)) m, fun a => matrix_linear_iff_lem_1258.2 fun φ => (F.dual b _).2 fun u m => by
        rw [matrix_linear_eq_lem_8452, a _ (submodule_iff_lem_144 m), map_zero]⟩⟩, fun ⟨F, E⟩ => ⟨fun _ _ l => matrix_linear_iff_lem_238.1 (F.anti l), F.coreArithmeticDef_324.imp fun b a =>
    ⟨le_bot_iff.1 (matrix_linear_iff_lem_238.1 (a.1.le.trans bot_le)), top_le_iff.1 (matrix_linear_iff_lem_238.1 (le_top.trans a.2.ge))⟩,
    fun b c x m x' m' => matrix_linear_iff_lem_854.1 ((congrArg (· ∈ matrixLinearDef_666 (W (b + c))) (matrix_linear_eq_lem_6016 x x')).mp (F.matrix_linear_le_of_matrix_lem_2 b c _ (submodule_iff_lem_144 m) _ (submodule_iff_lem_144 m'))), fun b x =>
      matrix_linear_iff_lem_854.symm.trans ((E b _).trans ((k _ _).trans (forall₂_congr fun u _ => k' u x)))⟩⟩

theorem log_exists_lem_38 {T C : ℕ} (s : MatrixLinearNs1282 D T C y x h) : ∃ P a ψ, MatrixLinearNs466 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D x) (combinatoricsGraphDef_40 P) a ψ h (C * Real.log T) ∧ MatrixLinearNs1958 D x P T ∧
    y = wittSubspaceDef_836 D h x := by
  obtain ⟨⟨t, m, p, e⟩, P, a, ψ, F, k, z, g⟩ := s
  have w : ∀ b, matrixLinearDef_666 (CoreArithmeticNs2910 P a b) = CoreArithmeticNs632 (combinatoricsGraphDef_40 P) (matrixLinearDef_1582 a) b := submodule_eq_lem_358 (matrixLinearDef_1582 a)
  have r : ∀ i, matrixLinearDef_1582 a i ∈ insert 0 (Set.range a) := fun i => i.rec (.inl rfl) fun i => .inr ⟨i, rfl⟩
  obtain ⟨PolynomialRingsNs1186, MatrixLinearNs1124⟩ := (matrix_linear_iff_of_submodule_lem_6 w).1 F
  simp only [w, ← matrix_linear_mem_lem_56, matrix_linear_eq_zero_lem_976] at k
  exact ⟨P, matrixLinearDef_1582 a, ψ, ⟨matrix_linear_le_lem_368 m.1, PolynomialRingsNs1186, MatrixLinearNs1124, (matrix_linear_iff_lem_1196 (matrix_linear_mem_lem_2604 m.1)).1 p, fun i => (k i).2, ⟨rfl, z, by positivity⟩,
    fun i j => g _ (r i) _ (r j)⟩, ⟨m.1, by exact_mod_cast t, fun i => (k i).1⟩, e⟩

variable {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ}
theorem matrix_linear_eq_lem_2150 (p : polynomial_rings_eq_lem_48 D x h = -h) (e : ⁅u, h⁆ = 0) : polynomial_rings_eq_lem_48 D (wittSubspaceDef_836 D u x) h = -h := by
  have k := (card_prod_eq_lem_8 D).norm_le_of_matrix_abs_lem_2 u 0 h (e.trans (zero_smul _ _).symm)
  rw [Real.exp_zero, one_smul] at k
  simpa only [p, map_neg, k] using (card_prod_eq_lem_8 D).matrix_linear_eq_lem_1942 u x h
variable (S : MatrixLinearNs466 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D x) (combinatoricsGraphDef_40 P) a ψ h γ)
include S
theorem matrix_linear_eq_lem_120 (m : x ∈ D.X) (e : ⁅u, h⁆ = 0) : MatrixLinearNs466 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D (wittSubspaceDef_836 D u x)) (combinatoricsGraphDef_40 P) a ψ h γ :=
  ⟨matrix_linear_le_lem_368 ((card_prod_eq_lem_8 D).mem _ _ m), S.F, S.D, matrix_linear_eq_lem_2150 S.p e, S.det_eq_lem_342, S.z, S.abelian_heights_eq_lem_3072⟩
theorem deriv_norm_integral_le_lem_2 {b : ℤ} (m : v ∈ CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a b) {μ : ℝ} (k : ∀ i, b ≤ a i → μ ≤ ψ (a i)) :
    𝐐[D, wittSubspaceDef_836 D h x] v v ≤ Real.exp (-μ) ^ 2 * 𝐐[D, x] v v := by
  have e := (card_prod_eq_lem_8 D).abs_exists_lem_168 h x (wittSubspaceDef_836 D (-h) v) (wittSubspaceDef_836 D (-h) v)
  rw [(card_prod_eq_lem_8 D).inv] at e
  refine e.trans_le (N.A.core_arithmetic_exists_lem_338 S.C S.F S.D (N.A.coreArithmeticDef_100 S.C S.F S.D) (f := fun b => Real.exp (-ψ b))
    (fun b w r => (card_prod_eq_lem_8 D).norm_le_of_matrix_abs_lem_2 _ _ _ (by rw [neg_lie, S.ac b w r, neg_smul])) m fun c r l => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  gcongr
  exact k i l
theorem artin_galois_le_lem_1608 (i : Option (Fin D.n)) (m : v ∈ CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a (a i)) :
    𝐐[D, wittSubspaceDef_836 D h x] v v ≤ Real.exp (-ψ (a i)) ^ 2 * 𝐐[D, x] v v := deriv_norm_integral_le_lem_2 S m fun _ => S.mono
theorem artin_galois_prop_lem_600 (m : x ∈ D.X) {A : ℝ} (k : ∀ i, Real.exp (ψ (a i)) ^ 2 ≤ A) (v : IsPolynomialRingsEqPred490 D.n ℝ) :
    𝐐[D, x] v v ≤ A * 𝐐[D, wittSubspaceDef_836 D h x] v v := by
  have S' := matrix_linear_eq_lem_120 S m (lie_self h)
  obtain ⟨B, -, t⟩ := S.F.coreArithmeticDef_324
  refine ((card_prod_eq_lem_8 D).abs_exists_lem_168 h x v v).ge.trans (N.A.core_arithmetic_exists_lem_338 S'.C S.F S.D (N.A.coreArithmeticDef_100 S'.C S.F S.D) (f := fun b => Real.exp (ψ b))
    (fun b w r => (card_prod_eq_lem_8 D).norm_le_of_matrix_abs_lem_2 _ _ _ (S'.ac b w r)) (t.ge trivial) fun c r _ => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  exact k i
theorem matrix_linear_mem_lem_468 (i : Fin D.n) : mvpoly_poly_tot_deg_le_lem_236 P i ∈ CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a (-a (some i)) := (S.D _ _).2 fun u m => by
  rw [matrix_linear_eq_lem_6460, mul_eq_zero]
  exact .inr (by_contra fun z => absurd (submodule_iff_lem_102.1 m i z) (by omega))

end PureShimura.CoreArithmeticNs3740.U
