import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsExistsPart2
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixCardStruct6
import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticEqPart2
import Proofs.PolynomialRings.MatrixLinearNs1842PolynomialRingsLe
import Proofs.PolynomialRings.MatrixLinearNs1842TensorLiouvilleEq
import Proofs.ComplexAnalytic.OptimalSubvarietiesArtinGaloisNs1316
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.N
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840 (sum_mem_lem_1990 CoreArithmeticNs626 IsAbsExistsPred18 IsComplexAnalyticExistsPred16)
variable {g r : ℕ}

def ArtinGaloisNs42 {ι E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (f : ι → E) : Prop := ∀ i, ‖f i‖ ≤ B i ^ k
def PolynomialRingsRingNs {ι m n E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (F : ι → Matrix m n E) : Prop := ∀ p q, ArtinGaloisNs42 k B fun i => F i p q
def CoreArithmeticNs2000 {ι : Type} (R : ℕ) (B : ι → ℝ) : Prop := ∀ i, 2 ≤ B i ∧ (R : ℝ) ≤ B i
section
variable {ι E E' m n l k : Type} {B : ι → ℝ} [NormedRing E] [NormedRing E'] {f f' : ι → E} {a b c d R : ℕ}
theorem ArtinGaloisNs42.core_arithmetic_le_lem_78 {f' : ι → E'} (h : ArtinGaloisNs42 a B f) (e : ∀ i, ‖f' i‖ ≤ ‖f i‖) : ArtinGaloisNs42 a B f' := fun i => (e i).trans (h i)
theorem ArtinGaloisNs42.self (h : ∀ i, ‖f i‖ ≤ B i) : ArtinGaloisNs42 1 B f := fun i => by simpa using h i
theorem ArtinGaloisNs42.mul (h : ArtinGaloisNs42 a B f) (h' : ArtinGaloisNs42 b B f') : ArtinGaloisNs42 (a + b) B fun i => f i * f' i := fun i => (norm_mul_le _ _).trans (by
  rw [pow_add]; exact mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))
theorem ArtinGaloisNs42.pow {f : ι → ℝ} (h : ArtinGaloisNs42 a B f) (c : ℕ) : ArtinGaloisNs42 (a * c) B fun i => f i ^ c := fun i => by
  rw [norm_pow, pow_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (h i) c
theorem ArtinGaloisNs42.tensor_liouville_prop_lem_2 {x : E} (h : ‖x‖ ≤ 1) : ArtinGaloisNs42 0 B fun _ => x := fun _ => by rwa [pow_zero]
theorem PolynomialRingsRingNs.congr {F F' : ι → Matrix m n E} (h : PolynomialRingsRingNs a B F) (e : ∀ i, F' i = F i) : PolynomialRingsRingNs a B F' := by rwa [funext e]
theorem PolynomialRingsRingNs.mvpoly_poly_eq_lem_14 {F : ι → Matrix m n E} (h : PolynomialRingsRingNs a B F) : PolynomialRingsRingNs a B fun i => -F i := fun p q =>
  (h p q).core_arithmetic_le_lem_78 fun _ => (norm_neg _).le
theorem PolynomialRingsRingNs.mvpoly_poly_eq_lem_4 {F : ι → Matrix m n E} (h : PolynomialRingsRingNs a B F) : PolynomialRingsRingNs a B fun i => (F i)ᵀ := fun p q => h q p
theorem PolynomialRingsRingNs.sub' {F : ι → Matrix m n E} (h : PolynomialRingsRingNs a B F) (x : l → m) (y : k → n) : PolynomialRingsRingNs a B fun i => (F i).submatrix x y :=
  fun _ _ => h _ _
theorem PolynomialRingsRingNs.map {F : ι → Matrix m n E} (h : PolynomialRingsRingNs a B F) {φ : E → E'} (e : ∀ x, ‖φ x‖ ≤ ‖x‖) : PolynomialRingsRingNs a B fun i => (F i).map φ :=
  fun p q => (h p q).core_arithmetic_le_lem_78 fun _ => e _
theorem PolynomialRingsRingNs.mvpoly_poly_eq_lem_20 : PolynomialRingsRingNs 0 B fun _ => (0 : Matrix m n E) := fun _ _ => ArtinGaloisNs42.tensor_liouville_prop_lem_2 (norm_zero.trans_le zero_le_one)
theorem PolynomialRingsRingNs.mvpoly_poly_eq_lem [DecidableEq m] [NormOneClass E] : PolynomialRingsRingNs 0 B fun _ => (1 : Matrix m m E) := fun p q => ArtinGaloisNs42.tensor_liouville_prop_lem_2 (by
  rw [Matrix.one_apply]; split_ifs <;> simp)
theorem PolynomialRingsRingNs.combinatoricsGraphDef_306 {E : Type} [NormedCommRing E] [NormOneClass E] : PolynomialRingsRingNs 0 B fun _ => J (Fin g) E := by
  rintro (p | p) (q | q)
  exacts [PolynomialRingsRingNs.mvpoly_poly_eq_lem_20 p q, PolynomialRingsRingNs.mvpoly_poly_eq_lem.mvpoly_poly_eq_lem_14 p q, PolynomialRingsRingNs.mvpoly_poly_eq_lem p q, PolynomialRingsRingNs.mvpoly_poly_eq_lem_20 p q]
theorem PolynomialRingsRingNs.smul {F : ι → Matrix m n E} (h : PolynomialRingsRingNs a B F) {x : E} (e : ‖x‖ ≤ 1) : PolynomialRingsRingNs (0 + a) B fun i => x • F i := fun p q =>
  (ArtinGaloisNs42.tensor_liouville_prop_lem_2 e).mul (h p q)
theorem PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 {F : ι → Matrix m n E} {K : ι → ℝ} (h : ArtinGaloisNs42 a B K) (e : ∀ i, AbelianHeightsNs314 (K i) (F i)) :
    PolynomialRingsRingNs a B F := fun p q => h.core_arithmetic_le_lem_78 fun i => (e i p q).trans (le_abs_self _)
theorem PolynomialRingsRingNs.linear_recurrence_eq_of_computable_lem {F : ι → Matrix m n ℂ} (h : PolynomialRingsRingNs a B F) : PolynomialRingsRingNs a B fun i => (F i).map re := h.map abs_re_le_norm
theorem PolynomialRingsRingNs.IsSubmoduleAbsExistsPred2 {F : ι → Matrix m n ℂ} (h : PolynomialRingsRingNs a B F) : PolynomialRingsRingNs a B fun i => (F i).map im := h.map abs_im_le_norm
theorem PolynomialRingsRingNs.matrixMatrixDef_14 {F : ι → Matrix m n ℝ} (h : PolynomialRingsRingNs a B F) : PolynomialRingsRingNs a B fun i => matrixMatrixDef_14 (F i) := h.map fun x => (norm_real x).le
theorem PolynomialRingsRingNs.IsMvpolyPolyCardExistsPred10 {F : ι → Matrix m n E} (h : PolynomialRingsRingNs a B F) (e : a ≤ 65536 := by decide) :
    ∃ c ≤ 65536, ∀ i, AbelianHeightsNs314 (B i ^ c) (F i) := ⟨a, e, fun i p q => h p q i⟩
variable (hB : CoreArithmeticNs2000 R B)
include hB
theorem ArtinGaloisNs42.mono (h : ArtinGaloisNs42 a B f) (e : a ≤ b) : ArtinGaloisNs42 b B f := fun i =>
  (h i).trans (pow_le_pow_right₀ (one_le_two.trans (hB i).1) e)
theorem ArtinGaloisNs42.polynomial_rings_eq_of_mvpoly_poly_lem_4 (x : E) (c : ℕ) (h : ‖x‖ ≤ c := by norm_num) : ArtinGaloisNs42 c B fun _ => x := fun i =>
  h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (hB i).1 c))
theorem ArtinGaloisNs42.const (x : ℝ) (h0 : 0 ≤ x) (h : x ≤ R) : ArtinGaloisNs42 1 B fun _ => x := ArtinGaloisNs42.self fun i =>
  (Real.norm_of_nonneg h0).trans_le (h.trans (hB i).2)
theorem ArtinGaloisNs42.polynomial_rings_eq_lem_6 : ArtinGaloisNs42 1 B B := ArtinGaloisNs42.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i).1)).le
theorem ArtinGaloisNs42.add (h : ArtinGaloisNs42 a B f) (h' : ArtinGaloisNs42 b B f') : ArtinGaloisNs42 (a + b + 1) B fun i => f i + f' i := fun i => by
  have a1 := h.mono hB (Nat.le_add_right a b) i
  have a2 := h'.mono hB (Nat.le_add_left b a) i
  refine (norm_add_le _ _).trans ?_
  rw [pow_succ]
  nlinarith [(hB i).1, (norm_nonneg _).trans a1]
theorem PolynomialRingsRingNs.disjointDef {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} {F₃ : ι → Matrix l n E} {F₄ : ι → Matrix l k E}
    (h₁ : PolynomialRingsRingNs a B F₁) (h₂ : PolynomialRingsRingNs b B F₂) (h₃ : PolynomialRingsRingNs c B F₃) (h₄ : PolynomialRingsRingNs d B F₄) :
    PolynomialRingsRingNs (a + b + c + d) B fun i => fromBlocks (F₁ i) (F₂ i) (F₃ i) (F₄ i) := by
  rintro (p | p) (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega), (h₃ p q).mono hB (by omega), (h₄ p q).mono hB (by omega)]
theorem PolynomialRingsRingNs.det_ne_zero_of_lin_indep_lem {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} (h₁ : PolynomialRingsRingNs a B F₁) (h₂ : PolynomialRingsRingNs b B F₂) :
    PolynomialRingsRingNs (a + b) B fun i => fromCols (F₁ i) (F₂ i) := by
  rintro p (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem PolynomialRingsRingNs.polynomial_rings_eq_lem_4394 {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix k n E} (h₁ : PolynomialRingsRingNs a B F₁) (h₂ : PolynomialRingsRingNs b B F₂) :
    PolynomialRingsRingNs (a + b) B fun i => fromRows (F₁ i) (F₂ i) := by
  rintro (p | p) q
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem PolynomialRingsRingNs.add {F F' : ι → Matrix m n E} (h : PolynomialRingsRingNs a B F) (h' : PolynomialRingsRingNs b B F') : PolynomialRingsRingNs (a + b + 1) B fun i => F i + F' i :=
  fun p q => ArtinGaloisNs42.add hB (h p q) (h' p q)
theorem PolynomialRingsRingNs.core_arithmetic_prop_lem_12 {F F' : ι → Matrix m n E} (h : PolynomialRingsRingNs a B F) (h' : PolynomialRingsRingNs b B F') : PolynomialRingsRingNs (a + b + 1) B fun i => F i - F' i :=
  (PolynomialRingsRingNs.add hB h h'.mvpoly_poly_eq_lem_14).congr fun _ => sub_eq_add_neg _ _
theorem PolynomialRingsRingNs.mul [Fintype n] {F : ι → Matrix m n E} {F' : ι → Matrix n k E} (h : PolynomialRingsRingNs a B F) (h' : PolynomialRingsRingNs b B F')
    (e : Fintype.card n ≤ R := by simp only [Fintype.card_sum, Fintype.card_fin]; omega) :
    PolynomialRingsRingNs (a + b + 1) B fun i => F i * F' i := fun p q i => by
  refine (norm_sum_le_of_le Finset.univ fun x _ => (h p x).mul (h' x q) i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ', Finset.card_univ]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 e).trans (hB i).2) (pow_nonneg (zero_le_two.trans (hB i).1) _)
theorem PolynomialRingsRingNs.artinGaloisDef_132 {τ : ι → ArtinGaloisNs1088 g} (h : PolynomialRingsRingNs a B τ) (h' : PolynomialRingsRingNs b B fun i => ((τ i).map Complex.im)⁻¹) (e : g + 1 ≤ R := by omega) :
    PolynomialRingsRingNs (5 * (a + b + 1)) B fun i => artinGaloisDef_132 (τ i) := fun p q => (PolynomialRingsRingNs.disjointDef hB (h.linear_recurrence_eq_of_computable_lem.mul hB h')
  (h.IsSubmoduleAbsExistsPred2.add hB ((h.linear_recurrence_eq_of_computable_lem.mul hB h').mul hB h.linear_recurrence_eq_of_computable_lem)).mvpoly_poly_eq_lem_14 h' (h'.mul hB h.linear_recurrence_eq_of_computable_lem).mvpoly_poly_eq_lem_14 p q).mono hB (by omega)
theorem PolynomialRingsRingNs.artin_galois_exists_lem_268 {x : ι → ℂ} (h : ArtinGaloisNs42 a B x) : PolynomialRingsRingNs (0 + 0 + 0 + (a + 0)) B fun i => IsMatrixCoeffMatrixEqZeroPred g (x i • (1 : ArtinGaloisNs1088 r)) :=
  (PolynomialRingsRingNs.disjointDef hB PolynomialRingsRingNs.mvpoly_poly_eq_lem_20 PolynomialRingsRingNs.mvpoly_poly_eq_lem_20 PolynomialRingsRingNs.mvpoly_poly_eq_lem_20 fun p q => h.mul (PolynomialRingsRingNs.mvpoly_poly_eq_lem p q)).sub' _ _
theorem PolynomialRingsRingNs.polynomial_rings_eq_lem_3212 {τ : ι → ArtinGaloisNs1088 g} (h : ∀ i, τ i ∈ absDef_314 g ∧ AbelianHeightsNs314 (B i) (MatrixLinearNs2372.artinGaloisDef_132 (τ i))) (e : g + 1 ≤ R := by omega) :
    PolynomialRingsRingNs (1 + 1 * 2) B τ := PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 ((ArtinGaloisNs42.const hB ((g : ℝ) + 1) (by positivity) (by exact_mod_cast e)).mul
  ((ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB).pow 2)) fun i => matrix_linear_eq_lem_12954 _ (h i).1 _ (one_le_two.trans (hB i).1) (h i).2
end
theorem norm_le_lem_26 : ‖(2 : ℂ)⁻¹‖ ≤ 1 := by norm_num
theorem norm_le_lem_352 : ‖(2 * I)⁻¹‖ ≤ 1 := by norm_num
theorem norm_le_lem_480 : ‖(2 : ℝ)⁻¹‖ ≤ 1 := by norm_num
theorem norm_le_lem_540 : ‖(2 : ℚ)⁻¹‖ ≤ 1 := by rw [← Rat.norm_cast_real]; norm_num
theorem polynomial_rings_le_lem_1850 {B : ℝ} {R : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R) (h : 2 ≤ B) : B ≤ B ^ R ∧ 2 ≤ B ^ R ∧ (R : ℝ) ≤ B ^ R :=
  have a := le_self_pow₀ (one_le_two.trans h) (lt_of_lt_of_le (by norm_num) hR).ne'
  ⟨a, h.trans a, le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h R)⟩
theorem log_supp_eq_of_matrix_lem {R c : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R) (h : c ≤ 65536) : R * c ≤ CoreArithmeticNs1418.E 1 R :=
  CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (CoreArithmeticNs1418.Le.mul (CoreArithmeticNs1418.Le.coreArithmeticDef_56 le_rfl) (CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126 h))

theorem polynomial_rings_eq_lem_5490 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) : IsAbsExistsPred18 := by
  intro g r R₀ hF₀
  have hl := hF₀.lin
  let ι := {x : ℝ × complexAnalyticDef_90 (g + r) × ℝ // x.2.1 ∈ ArtinGaloisNs2080 (g + r) ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ |x.1| ≤ x.2.2 ∧ AbelianHeightsNs314 x.2.2 (IsAbsExistsPred380 x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : CoreArithmeticNs2000 R₀ B := fun i => i.2.2.1
  let T : ι → ArtinGaloisNs1088 (g + r) := fun i => sum_mem_lem_1990 i.1.1 i.1.2.1
  have p1 : PolynomialRingsRingNs _ B T := (PolynomialRingsRingNs.polynomial_rings_eq_lem_3212 hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (PolynomialRingsRingNs.artin_galois_exists_lem_268 hB (ArtinGaloisNs42.self fun i => by simpa using i.2.2.2.1))
  have p2 : PolynomialRingsRingNs _ B fun i => tau_2 (T i) := p1.sub' _ _
  have core_arithmetic_ne_zero_lem_70 : PolynomialRingsRingNs _ B fun i => ((tau_2 (T i)).map im)⁻¹ := PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB) fun i => by
    rw [show tau_2 (T i) = tau_2 (sym i.1.2.1) from matrix_linear_mem_lem_576 _ _]
    refine matrix_abs_le_of_sum_lem (matrix_linear_mem_lem_1084 i.2.1).2.2 (zero_le_two.trans (hB i).1) fun x a => ?_
    have := matrix_linear_le_lem_1944 l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [matrix_linear_eq_lem_1482, Fin.append_left] at this
  have matrix_linear_le_lem_512 : PolynomialRingsRingNs _ B fun i => submoduleDef_176 (T i) := p1.sub' _ _
  have core_arithmetic_iff_lem_736 : PolynomialRingsRingNs _ B fun i => polynomial_rings_eq_lem_2610 (T i) := PolynomialRingsRingNs.polynomial_rings_eq_lem_4394 hB (matrix_linear_le_lem_512.linear_recurrence_eq_of_computable_lem.core_arithmetic_prop_lem_12 hB (p2.linear_recurrence_eq_of_computable_lem.mul hB (core_arithmetic_ne_zero_lem_70.mul hB matrix_linear_le_lem_512.IsSubmoduleAbsExistsPred2))) (core_arithmetic_ne_zero_lem_70.mul hB matrix_linear_le_lem_512.IsSubmoduleAbsExistsPred2).mvpoly_poly_eq_lem_14
  have matrix_linear_eq_lem_10522 : PolynomialRingsRingNs _ B fun i => matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T i)).toRows₂ := PolynomialRingsRingNs.matrixMatrixDef_14 fun p q => core_arithmetic_iff_lem_736 (.inr p) q
  have val_fld_5902 : PolynomialRingsRingNs _ B fun i => matrixLinearDef_1370 (T i) := (p1.sub' _ _).add hB (((matrix_linear_eq_lem_10522.mvpoly_poly_eq_lem_4.mul hB matrix_linear_le_lem_512).add hB (matrix_linear_le_lem_512.mvpoly_poly_eq_lem_4.mul hB matrix_linear_eq_lem_10522)).smul norm_le_lem_26)
  obtain ⟨c, k₁, hc⟩ := (PolynomialRingsRingNs.disjointDef hB (PolynomialRingsRingNs.disjointDef hB p1 PolynomialRingsRingNs.mvpoly_poly_eq_lem_20 PolynomialRingsRingNs.mvpoly_poly_eq_lem_20 val_fld_5902) PolynomialRingsRingNs.mvpoly_poly_eq_lem_20 PolynomialRingsRingNs.mvpoly_poly_eq_lem_20
    (PolynomialRingsRingNs.det_ne_zero_of_lin_indep_lem hB (p2.artinGaloisDef_132 hB core_arithmetic_ne_zero_lem_70).matrixMatrixDef_14 core_arithmetic_iff_lem_736.matrixMatrixDef_14)).IsMvpolyPolyCardExistsPred10
  refine ⟨R₀ * c, log_supp_eq_of_matrix_lem hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 k₁, fun lam w hw => ⟨matrix_linear_mem_lem_1534 (matrix_linear_mem_lem_1084 hw) (matrix_linear_eq_lem_5962 _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [sum_mem_lem_1990, sum_mem_lem_1990, polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 γ w hw, (matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 hγ (matrix_linear_mem_lem_1084 hw)).2.2 _ (matrix_linear_eq_lem_5962 _)]
  · have b := polynomial_rings_le_lem_1850 hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 h1
    have := hc ⟨(lam, w, B ^ R₀), hw, b.2, h2.trans b.1, artin_galois_le_lem_50 h3 b.1⟩
    rw [pow_mul]
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem abs_le_lem_566 (l1 : coefficientNorm) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (g r R₀ : ℕ) (hF₀ : ArtinGaloisNs1316 (g + r) R₀) : ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
    ∀ T ∈ absDef_574 g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    IsMatrixLinearLePred20 lam T → AbelianHeightsNs314 B (matrixLinearDef_1292 T) → AbelianHeightsNs314 (B ^ c) (artinGaloisDef_132 (up (lam + 1) T)) := by
  have hl := hF₀.lin
  let ι := {x : ℝ × ArtinGaloisNs1088 (g + r) × ℝ // x.2.1 ∈ absDef_574 g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧
    |x.1 + 1| ≤ x.2.2 ∧ IsMatrixLinearLePred20 x.1 x.2.1 ∧ AbelianHeightsNs314 x.2.2 (matrixLinearDef_1292 x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : CoreArithmeticNs2000 R₀ B := fun i => i.2.2.1
  let T : ι → ArtinGaloisNs1088 (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, AbelianHeightsNs314 (B i) (linearRecurrenceDef I (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 (T i)))) (I • matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T i)) - matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 (T i)) * polynomial_rings_eq_lem_2610 (T i)))
      ((2 * I) • matrixLinearDef_1370 (T i) - (2 : ℂ)⁻¹ • matrixMatrixDef_14 (matrixLinearDef_962 (polynomial_rings_eq_lem_2610 (T i)) (artinGaloisDef_132 (tau_2 (T i)) * polynomial_rings_eq_lem_2610 (T i))))) := fun i =>
    (val_fld_1812 g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have mvpoly_poly_eq_lem_1986 : ∀ i, AbelianHeightsNs314 (B i) (artinGaloisDef_132 (tau_2 (T i))) := fun i p q => by
    have := hg i (matrix_linear_eq_lem_9940 g r (.inl p)) (matrix_linear_eq_lem_9940 g r (.inl q))
    rw [(matrix_linear_eq_lem_5994 _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : PolynomialRingsRingNs _ B fun i => artinGaloisDef_132 (tau_2 (T i)) := PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB) mvpoly_poly_eq_lem_1986
  have p2 : PolynomialRingsRingNs _ B fun i => tau_2 (T i) := PolynomialRingsRingNs.polynomial_rings_eq_lem_3212 hB fun i => ⟨i.2.1.2, mvpoly_poly_eq_lem_1986 i⟩
  have core_arithmetic_ne_zero_lem_70 : PolynomialRingsRingNs _ B fun i => polynomial_rings_eq_lem_2610 (T i) := PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (matrix_linear_eq_lem_9940 g r (.inl p)) (matrix_linear_eq_lem_9940 g r (.inr (.inr q))))
    rw [(matrix_linear_eq_lem_5994 _ _ _ _).2.1] at this
    simpa [matrixMatrixDef_14] using this
  have matrix_linear_le_lem_512 : PolynomialRingsRingNs _ B fun i => (2 * I) • matrixLinearDef_1370 (T i) - (2 : ℂ)⁻¹ • matrixMatrixDef_14 (matrixLinearDef_962 (polynomial_rings_eq_lem_2610 (T i)) (artinGaloisDef_132 (tau_2 (T i)) * polynomial_rings_eq_lem_2610 (T i))) :=
    PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB) fun i p q => by
      have := hg i (matrix_linear_eq_lem_9940 g r (.inr (.inl p))) (matrix_linear_eq_lem_9940 g r (.inr (.inr q)))
      rwa [(matrix_linear_eq_lem_5994 _ _ _ _).2.2] at this
  have core_arithmetic_iff_lem_736 := p1.mul hB core_arithmetic_ne_zero_lem_70
  have matrix_linear_eq_lem_10522 : PolynomialRingsRingNs _ B fun i => matrixLinearDef_962 (polynomial_rings_eq_lem_2610 (T i)) (artinGaloisDef_132 (tau_2 (T i)) * polynomial_rings_eq_lem_2610 (T i)) :=
    ((core_arithmetic_iff_lem_736.mvpoly_poly_eq_lem_4.mul hB PolynomialRingsRingNs.combinatoricsGraphDef_306).mul hB core_arithmetic_ne_zero_lem_70).core_arithmetic_prop_lem_12 hB ((core_arithmetic_ne_zero_lem_70.mvpoly_poly_eq_lem_4.mul hB PolynomialRingsRingNs.combinatoricsGraphDef_306).mul hB core_arithmetic_iff_lem_736)
  have val_fld_5902 : PolynomialRingsRingNs _ B fun i => matrixLinearDef_1370 (T i) := ((matrix_linear_le_lem_512.add hB (matrix_linear_eq_lem_10522.matrixMatrixDef_14.smul norm_le_lem_26)).smul norm_le_lem_352).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have core_arithmetic_le_lem_5828 : PolynomialRingsRingNs _ B fun i => matrixDef_792 (tau_2 (T i)) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T i)) := (PolynomialRingsRingNs.det_ne_zero_of_lin_indep_lem hB PolynomialRingsRingNs.mvpoly_poly_eq_lem p2.mvpoly_poly_eq_lem_14).mul hB core_arithmetic_ne_zero_lem_70.matrixMatrixDef_14
  have h_eq_hyp_2622 : PolynomialRingsRingNs _ B fun i => matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T i)).toRows₂ := PolynomialRingsRingNs.matrixMatrixDef_14 fun p q => core_arithmetic_ne_zero_lem_70 (.inr p) q
  have witt_subspace_eq_lem_336 : PolynomialRingsRingNs _ B fun i => IsConvexMeasureExistsPred2 (tau_2 (T i)) (polynomial_rings_eq_lem_2610 (T i)) (matrixLinearDef_1370 (T i)) :=
    (PolynomialRingsRingNs.disjointDef hB p2 core_arithmetic_le_lem_5828 core_arithmetic_le_lem_5828.mvpoly_poly_eq_lem_4 (val_fld_5902.core_arithmetic_prop_lem_12 hB (((h_eq_hyp_2622.mvpoly_poly_eq_lem_4.mul hB core_arithmetic_le_lem_5828).add hB (core_arithmetic_le_lem_5828.mvpoly_poly_eq_lem_4.mul hB h_eq_hyp_2622)).smul norm_le_lem_26))).sub' _ _
  have core_arithmetic_exists_lem_182 : PolynomialRingsRingNs _ B fun i => up (i.1.1 + 1) (T i) := (witt_subspace_eq_lem_336.congr fun i => ((abelian_heights_eq_lem_2914 g r).1 _ i.2.1).1.symm).add hB
    (PolynomialRingsRingNs.artin_galois_exists_lem_268 hB (ArtinGaloisNs42.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  have n1 := ArtinGaloisNs42.const hB ((g + r : ℕ) : ℝ) (Nat.cast_nonneg _) (Nat.cast_le.2 hF₀.s)
  have matrix_linear_ne_zero_lem_334 : PolynomialRingsRingNs _ B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2
    ((ArtinGaloisNs42.polynomial_rings_eq_of_mvpoly_poly_lem_4 hB 1 1).add hB ((ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB).mul ((ArtinGaloisNs42.polynomial_rings_eq_of_mvpoly_poly_lem_4 hB 2 2).add hB ((ArtinGaloisNs42.polynomial_rings_eq_of_mvpoly_poly_lem_4 hB 2 2).mul (n1.mul
      (n1.mul ((ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB).pow _))))))) fun i =>
    matrix_linear_prop_lem_2056 l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i).1) (pow_nonneg (zero_le_two.trans (hB i).1) _) (mvpoly_poly_eq_lem_1986 i)
      fun p q => core_arithmetic_exists_lem_182.IsSubmoduleAbsExistsPred2 p q i
  obtain ⟨c', k₁, hc'⟩ := (core_arithmetic_exists_lem_182.artinGaloisDef_132 hB matrix_linear_ne_zero_lem_334).IsMvpolyPolyCardExistsPred10
  refine ⟨R₀ * c', log_supp_eq_of_matrix_lem hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 k₁, fun T h1 lam B h2 h3 h4 h5 => ?_⟩
  have b := polynomial_rings_le_lem_1850 hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 h2
  rw [pow_mul]
  exact hc' ⟨(lam, T, B ^ R₀), h1, b.2, h3.trans b.1, h4, artin_galois_le_lem_50 h5 b.1⟩

theorem abs_le_lem_2334 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (g r R₀ : ℕ) (hF₀ : ArtinGaloisNs1316 (g + r) R₀) :
    ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧ ∀ T ∈ absDef_574 g r, ∀ (lam B : ℝ)
    (γ : IsMultiplicativeSpectrumPoint (g + r)), MatrixLinearNs1276 γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ absDef_314 (g + r) → AbelianHeightsNs314 B (matrixLinearDef_1292 (arithmeticAction γ.1 T)) →
    AbelianHeightsNs314 (B ^ c) (artinGaloisDef_132 (arithmeticAction γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, k₁, H⟩ := abs_le_lem_566 l1 abelian_heights_eq_lem_2914 val_fld_1812 g r R₀ hF₀
  refine ⟨c, k₁, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 hγ hT
  have := (polynomial_rings_mem_lem_572 sqrtNormIntegralDef γ h3).1
  rw [up, a3 _ (matrix_linear_eq_lem_5962 _)] at this ⊢
  exact H _ a1 lam B h1 h2 (matrix_linear_eq_lem_3258 this) h4

theorem abs_le_lem_1750 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (witt_subspace_eq_lem_3180 : IsAbsExistsPred98) (g : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hR₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀)
    (hg₀ : g ≤ R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ K : ℝ, K ≤ CoreArithmeticNs1418.E 3 R₀ ∧ 1 ≤ K ∧ ∀ τ ∈ absDef_314 g,
    ∀ (γ : IsMultiplicativeSpectrumPoint g) (B : ℝ), 1 ≤ B → AbelianHeightsNs314 B (artinGaloisDef_132 τ) → CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ) → AbelianHeightsNs314 (K * B) (complexAnalyticDef_30 ℝ γ) := by
  obtain ⟨c', k₁, h', witt_subspace_eq_lem_3180⟩ := witt_subspace_eq_lem_3180 g c hc R₀ hR₀ hg₀ hc₀
  have linear_recurrence_eq_lem_486 : 0 < c⁻¹ / c' := by positivity
  have linear_recurrence_eq_lem_500 : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.CoreArithmeticNs580.coreArithmeticDef_56 (j := j) (inv_nonneg.2 h'.le) (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (k := 2) k₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.CoreArithmeticNs580.coreArithmeticDef_56 (j := j) (inv_nonneg.2 hc.le) (CoreArithmeticNs1418.core_arithmetic_le_lem_154 2 hc₀)
    refine CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  clear k₁ hc₀ hg₀ hR₀
  obtain ⟨⟨-, -, complexAnalyticDef_128, -⟩, -⟩ := witt_subspace_eq_lem_3180 _ hr
  have sumDef_200 : ∀ i, 0 < (arithmeticAction γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (arithmeticAction γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : complexAnalyticDef_30 ℝ γ *ᵥ complexAnalyticDef_30 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← matrix_eq_lem_2256, mul_inv_cancel, matrix_eq_lem_336, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show complexAnalyticDef_30 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, complexAnalyticDef_30, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (matrix_linear_le_lem_1754 l1 τ hτ B hb (complexAnalyticDef_30 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ hτ, e, matrix_linear_le_lem_798, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * matrixMatrixDef_250 (arithmeticAction γ.1 τ) (.inl i) (.inl i) ≤ (arithmeticAction γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (complexAnalyticDef_128 (.inl i) (.inl i))
    have polynomial_rings_le_lem_1128 : c' ≤ B * (arithmeticAction γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (sumDef_200 i)] at polynomial_rings_le_lem_1128
    rwa [le_inv_mul_iff₀ h']
  have witt_subspace_eq_lem_336 : AbelianHeightsNs314 ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (matrixMatrixDef_250 (arithmeticAction γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((complexAnalyticDef_128 (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((complexAnalyticDef_128 (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have core_arithmetic_exists_lem_182 := matrix_abs_eq_lem_28 _ _ witt_subspace_eq_lem_336
  rw [matrixMatrixDef_250, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at core_arithmetic_exists_lem_182
  have := matrix_linear_prop_lem_950 l1 τ _ hr.1 _ 1 (complexAnalyticDef_30 ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) core_arithmetic_exists_lem_182
    (fun x => by rw [matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem polynomial_rings_eq_lem_2852 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (witt_subspace_eq_lem_3180 : IsAbsExistsPred98) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) : IsComplexAnalyticExistsPred16 := by
  intro g r c hc R₁ hF₁ hc₁
  obtain ⟨K, k₀, hK, H⟩ := abs_le_lem_1750 l1 sqrtNormIntegralDef witt_subspace_eq_lem_3180 g hc R₁ hF₁.matrix_linear_mem_of_mvpoly_poly_lem_134 hF₁.core_arithmetic_mem_lem_6 hc₁
  have hF₀ := hF₁.up 3
  rw [← CoreArithmeticNs1418.abs_le_lem_1444 1 3]
  generalize CoreArithmeticNs1418.E 3 R₁ = R₀ at k₀ hF₀ ⊢
  have hl := hF₀.lin
  let ι := {x : ArtinGaloisNs1088 (g + r) × IsMultiplicativeSpectrumPoint (g + r) × ℝ // x.1 ∈ absDef_574 g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ CoreArithmeticNs626 x.2.2 x.1 ∧ MatrixLinearNs1276 x.2.1 ∧
    IsSubmoduleMatrixAbsLePred c (arithmeticAction x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : CoreArithmeticNs2000 R₀ B := fun i => i.2.2.1
  choose γ₀ b s e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 using fun i : ι => polynomial_rings_exists_lem_594 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 i.2.2.2.2.1 i.2.1
  have p1 : PolynomialRingsRingNs _ B fun i => complexAnalyticDef_30 ℝ (γ₀ i) := PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 ((ArtinGaloisNs42.const hB K (by linarith) k₀).mul (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i).1) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB) fun i : ι => i.2.2.2.1.2.1)
  have core_arithmetic_ne_zero_lem_70 : PolynomialRingsRingNs _ B fun i => submoduleMatrixMatrixDef_2 (b i) := ((PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (F := fun i : ι => polynomial_rings_eq_lem_2610 (arithmeticAction i.1.2.1.1 i.1.1)) (ArtinGaloisNs42.polynomial_rings_eq_of_mvpoly_poly_lem_4 hB 1 1)
    fun i => i.2.2.2.2.2.2.2.1).core_arithmetic_prop_lem_12 hB p2).congr matrix_linear_eq_lem_9940
  have matrix_linear_le_lem_512 : PolynomialRingsRingNs _ B fun i => (matrixLinearDef_1370 (arithmeticAction i.1.2.1.1 i.1.1)).map re := PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.polynomial_rings_eq_of_mvpoly_poly_lem_4 hB 1 1) fun i => i.2.2.2.2.2.2.2.2
  have core_arithmetic_iff_lem_736 : PolynomialRingsRingNs _ B fun i => submoduleMatrixMatrixDef_2 (s i) := ((matrix_linear_le_lem_512.core_arithmetic_prop_lem_12 hB (PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB) fun i : ι => i.2.2.2.1.2.2).linear_recurrence_eq_of_computable_lem).core_arithmetic_prop_lem_12 hB
    ((((p2.mvpoly_poly_eq_lem_4.mul hB PolynomialRingsRingNs.combinatoricsGraphDef_306).mul hB core_arithmetic_ne_zero_lem_70).core_arithmetic_prop_lem_12 hB ((core_arithmetic_ne_zero_lem_70.mvpoly_poly_eq_lem_4.mul hB PolynomialRingsRingNs.combinatoricsGraphDef_306).mul hB p2)).smul norm_le_lem_480)).congr matrix_linear_eq_lem_662
  have witt_subspace_eq_lem_336 : PolynomialRingsRingNs _ B fun i => combinatoricsGraphDef_32 (γ₀ i).1 := fun p q => (p1 p q).core_arithmetic_le_lem_78 fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have matrix_linear_ne_zero_lem_334 : PolynomialRingsRingNs _ B b := fun p q => (core_arithmetic_ne_zero_lem_70 p q).core_arithmetic_le_lem_78 fun i => (Rat.norm_cast_real _).ge
  have polynomial_rings_eq_lem_2634 : PolynomialRingsRingNs _ B s := fun p q => (core_arithmetic_iff_lem_736 p q).core_arithmetic_le_lem_78 fun i => (Rat.norm_cast_real _).ge
  have core_arithmetic_eq_lem_8902 := matrix_linear_ne_zero_lem_334.mvpoly_poly_eq_lem_4.mul hB (PolynomialRingsRingNs.combinatoricsGraphDef_306 (g := g) (E := ℚ))
  have h_le_hyp_9824 : PolynomialRingsRingNs _ B fun i => combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 (γ₀ i).1) (b i) (s i) := PolynomialRingsRingNs.sub' (PolynomialRingsRingNs.disjointDef hB witt_subspace_eq_lem_336 (PolynomialRingsRingNs.det_ne_zero_of_lin_indep_lem hB PolynomialRingsRingNs.mvpoly_poly_eq_lem_20 matrix_linear_ne_zero_lem_334)
    (PolynomialRingsRingNs.polynomial_rings_eq_lem_4394 hB (core_arithmetic_eq_lem_8902.mul hB witt_subspace_eq_lem_336).mvpoly_poly_eq_lem_14 PolynomialRingsRingNs.mvpoly_poly_eq_lem_20)
    (PolynomialRingsRingNs.disjointDef hB PolynomialRingsRingNs.mvpoly_poly_eq_lem (polynomial_rings_eq_lem_2634.core_arithmetic_prop_lem_12 hB ((core_arithmetic_eq_lem_8902.mul hB matrix_linear_ne_zero_lem_334).smul norm_le_lem_540)) PolynomialRingsRingNs.mvpoly_poly_eq_lem_20 PolynomialRingsRingNs.mvpoly_poly_eq_lem)) _ _
  have core_arithmetic_exists_lem_160 : PolynomialRingsRingNs _ B fun i => i.1.2.1.1 := fun p q => ((h_le_hyp_9824.congr e1) p q).core_arithmetic_le_lem_78 fun i => (Int.norm_cast_rat _).ge
  have h_le_hyp_1460 : PolynomialRingsRingNs _ B fun i => i.1.2.1⁻¹.1 := (PolynomialRingsRingNs.combinatoricsGraphDef_306.mvpoly_poly_eq_lem_14.mul hB core_arithmetic_exists_lem_160.mvpoly_poly_eq_lem_4).mul hB PolynomialRingsRingNs.combinatoricsGraphDef_306
  obtain ⟨e, k₁, he⟩ := (PolynomialRingsRingNs.det_ne_zero_of_lin_indep_lem hB core_arithmetic_exists_lem_160 h_le_hyp_1460).IsMvpolyPolyCardExistsPred10
  refine ⟨R₀ * e, log_supp_eq_of_matrix_lem hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 k₁, fun T h1 γ B h2 h3 h4 h5 => ?_⟩
  have x := polynomial_rings_le_lem_1850 hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 h2
  have := he ⟨(T, γ, B ^ R₀), h1, x.2, ⟨artin_galois_le_lem_50 h3.1 x.1, artin_galois_le_lem_50 h3.2.1 x.1, artin_galois_le_lem_50 h3.2.2 x.1⟩, h4, h5⟩
  rw [pow_mul]
  exact ⟨fun p q => this p (.inl q), fun p q => this p (.inr q)⟩

theorem polynomial_rings_le_lem_1668 (sqrtNormIntegralDef : ArtinGaloisNs94) (matrix_linear_le_lem_506 : IsPolynomialRingsExistsPred302) (G R₀ : ℕ) (hF₀ : ArtinGaloisNs1316 G R₀) : ∃ C : ℝ, C ≤ CoreArithmeticNs1418.E 1 R₀ ∧
    1 ≤ C ∧ ∀ τ ∈ absDef_314 G, ∀ τ' ∈ absDef_314 G, ∀ (α α' κ : IsMultiplicativeSpectrumPoint G) (B K : ℝ),
    1 ≤ K → AbelianHeightsNs314 B (artinGaloisDef_132 (arithmeticAction α.1 τ)) → AbelianHeightsNs314 B (artinGaloisDef_132 (arithmeticAction α'.1 τ')) → Eqv K τ' (arithmeticAction κ.1 τ) → AbelianHeightsNs314 (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, k₁, hC, E⟩ := matrix_linear_le_lem_506 G R₀ hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 hF₀.s
  have am : ∀ (γ : IsMultiplicativeSpectrumPoint G), ∀ τ ∈ absDef_314 G, arithmeticAction γ.1 τ ∈ absDef_314 G := fun γ τ h => by
    rw [(sqrtNormIntegralDef G).1]; exact (((sqrtNormIntegralDef G).2.2.2 _ ((sqrtNormIntegralDef G).2.1 γ).1).2 τ h).1
  refine ⟨C, k₁, hC, fun τ h τ' h' α α' κ B K hK mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (complexAnalyticDef_30 ℝ (α' * κ * α⁻¹)) (by linarith) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (complexAnalyticDef_30 ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← matrix_eq_lem_2256, mul_inv_cancel, matrix_eq_lem_336, one_mulVec] at a1
  rw [matrix_eq_lem_2256, matrix_eq_lem_2256, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : complexAnalyticDef τ' _ ≤ K * complexAnalyticDef (arithmeticAction κ.1 τ) _ := (e (complexAnalyticDef_30 ℝ κ *ᵥ complexAnalyticDef_30 ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (polynomial_rings_le_lem_764 τ h _))

theorem polynomial_rings_le_lem_986 (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) (R₀ : ℕ) (hR₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (k₀ : c₀ ≤ R₀) (k₁ : c₁ ≤ R₀) (k₂ : c₂ ≤ R₀)
    (k₄ : c₄ ≤ R₀) (h0 : 0 ≤ C) (h_le_hyp_6352 : C ≤ R₀) : ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧ ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : CoreArithmeticNs2000 0 fun i : {X : ℝ // 2 ≤ X} => i.1 := fun i => ⟨i.2, Nat.cast_zero.trans_le (zero_le_two.trans i.2)⟩
  have x := ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB
  have w := x.pow c₁
  have y := (((ArtinGaloisNs42.polynomial_rings_eq_of_mvpoly_poly_lem_4 hB (c₂ : ℝ) c₂).mul (((((x.add hB w).pow c₀).add hB (x.mul w))).add hB (ArtinGaloisNs42.polynomial_rings_eq_of_mvpoly_poly_lem_4 hB 1 1))).add hB
    ((ArtinGaloisNs42.polynomial_rings_eq_of_mvpoly_poly_lem_4 hB 4 4).mul ((w.add hB ((ArtinGaloisNs42.polynomial_rings_eq_of_mvpoly_poly_lem_4 hB 2 2).mul x)).add hB (ArtinGaloisNs42.polynomial_rings_eq_of_mvpoly_poly_lem_4 hB 2 2)))).add hB
    (ArtinGaloisNs42.polynomial_rings_eq_of_mvpoly_poly_lem_4 hB C R₀ ((Real.norm_of_nonneg h0).trans_le h_le_hyp_6352))
  have hc := (ArtinGaloisNs42.polynomial_rings_eq_of_mvpoly_poly_lem_4 hB 2 2).mul (y.add hB (y.pow c₄))
  refine ⟨_, ?_, fun X Y hX e =>
    (congrArg (fun Y => 2 * (Y + Y ^ c₄)) e).trans_le ((le_abs_self _).trans (hc ⟨X, hX⟩))⟩
  exact (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 k₀)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 k₁)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 k₂)
    have polynomial_rings_eq_lem_3516 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 k₄)
    have polynomial_rings_exists_lem_690 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 (le_refl R₀))
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible exact polynomial_rings_eq_lem_3516 _
      | with_reducible exact polynomial_rings_exists_lem_690 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done))

end OptimalSubvarieties.MatrixLinearNs1842.N
