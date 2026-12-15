import Mathlib
import Proofs.MatrixLinear.CombinatoricsGraphNs948MvpolyPoly1138
import Proofs.MatrixLinear.CombinatoricsGraphNs948MatrixLinearEqPart3
import Proofs.MatrixLinear.CombinatoricsGraphNs948MatrixLinearEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948
open MvPolynomial Classical
open PolynomialRingsNs606 (IsLinearRecurrenceMemPred2 ConvexMeasureCellNs8)
open W (ComplexAnalyticNs64 ComplexAnalyticNs18 deriv_dvd_lem matrix_eq_lem_36 deriv_eq_zero_lem CombinatoricsGraphNs12 CoreArithmeticNs40 CombinatoricsGraphNs186 PolynomialRingsNs988 CoreArithmeticNs86)

section h_step_hyp_37008
variable {D : PolynomialRingsNs280}

theorem sum_mem_lem_1060 {ι : Type} (Γ : Subgroup (matrixLinearDef_768 D.n)) {k : ℕ} (s : Finset ι) (c : ι → ℂ)
    (g : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (hg : ∀ i, IsLinearRecurrenceMemPred2 D Γ k (g i)) : IsLinearRecurrenceMemPred2 D Γ k (fun y => ∑ i ∈ s, c i * g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact matrix_linear_eq_lem_7426 Γ k
  | @insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, c i * g i y) = c a • g a + fun y => ∑ i ∈ s, c i * g i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [e]; exact matrix_linear_eq_lem_1792 Γ (matrix_linear_eq_lem_11178 Γ _ (hg a)) ih

theorem matrix_linear_eq_of_mvpoly_poly_lem_358 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (t : ℂ)
    (v : ι → ℂ) : eval (fun i => t * v i) P = t ^ n * eval v P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, e i = n := by
    have := hP (mem_support_iff.1 he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

def matrixDetDef_62 (s : IsPolynomialRingsEqPred490 D.n ℝ → mvpolyPolyDef_1138 D → ℂ) (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Matrix (mvpolyPolyDef_1138 D) (mvpolyPolyDef_1138 D) ℂ :=
  Matrix.of fun j => (Fin.cons (s y j) fun a => matrix_eq_lem_36 D (β a) (s · j) y : mvpolyPolyDef_1138 D → ℂ)

theorem det_eq_lem_144 (s : IsPolynomialRingsEqPred490 D.n ℝ → mvpolyPolyDef_1138 D → ℂ) (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (i : mvpolyPolyDef_1138 D) (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ)
    (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrix_linear_le_of_matrix_lem_2 β s i k f y = ((matrixDetDef_62 s β y).updateRow i (Fin.cons (k * f y) fun a => matrix_eq_lem_36 D (β a) f y)).det :=
  rfl

theorem matrix_linear_eq_lem_11334 (s : IsPolynomialRingsEqPred490 D.n ℝ → mvpolyPolyDef_1138 D → ℂ) (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (i : mvpolyPolyDef_1138 D) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    matrix_linear_le_of_matrix_lem_2 β s i 1 (s · i) y = deriv_dvd_lem D β s y := by
  rw [det_eq_lem_144]
  have : (Fin.cons (((1 : ℕ) : ℂ) * s y i) fun a => matrix_eq_lem_36 D (β a) (s · i) y : mvpolyPolyDef_1138 D → ℂ) = matrixDetDef_62 s β y i := by
    simp only [Nat.cast_one, one_mul]; rfl
  rw [this, Matrix.updateRow_eq_self]; rfl

theorem matrix_linear_eq_zero_lem_1624 (s : IsPolynomialRingsEqPred490 D.n ℝ → mvpolyPolyDef_1138 D → ℂ) (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) {i l : mvpolyPolyDef_1138 D} (hl : l ≠ i)
    (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrix_linear_le_of_matrix_lem_2 β s i 1 (s · l) y = 0 := by
  rw [det_eq_lem_144]
  have : (Fin.cons (((1 : ℕ) : ℂ) * s y l) fun a => matrix_eq_lem_36 D (β a) (s · l) y : mvpolyPolyDef_1138 D → ℂ) = matrixDetDef_62 s β y l := by
    simp only [Nat.cast_one, one_mul]; rfl
  rw [this]; exact Matrix.det_updateRow_eq_zero hl

def derivDef_76 (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (F : D.X × ℂ → ℂ) (p : D.X × ℂ) : mvpolyPolyDef_1138 D → ℂ :=
  Fin.cons (p.2 * deriv (fun u => F (p.1, u)) p.2) fun a => matrix_eq_lem_36 D (β a) (matrixLinearDef_414 F p.2) p.1

def matrixLinearDef_1002 (s : IsPolynomialRingsEqPred490 D.n ℝ → mvpolyPolyDef_1138 D → ℂ) (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (h : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (d : ℕ) (i : mvpolyPolyDef_1138 D)
    (F : D.X × ℂ → ℂ) : D.X × ℂ → ℂ :=
  fun p => p.2 ^ d * h p.1 * ((matrixDetDef_62 s β p.1).updateRow i (derivDef_76 β F p)).det

def IsMatrixLinearMemPred58 (D : PolynomialRingsNs280) (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) : Prop := ∀ a f g (c : ℂ), D.ComplexAnalyticNs154 f → D.ComplexAnalyticNs154 g → ∀ y ∈ D.X,
  matrix_eq_lem_36 D (β a) (f * g) y = f y * matrix_eq_lem_36 D (β a) g y + g y * matrix_eq_lem_36 D (β a) f y ∧
    ∀ u, Set.EqOn u (c • f + g) D.X → matrix_eq_lem_36 D (β a) u y = c * matrix_eq_lem_36 D (β a) f y + matrix_eq_lem_36 D (β a) g y

theorem matrix_linear_eq_lem_12468 {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} (hc : IsMatrixLinearMemPred58 D β) {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f)
    (hg : D.ComplexAnalyticNs154 g) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (a : Fin (deriv_eq_zero_lem D)) (c : ℂ) (u : IsPolynomialRingsEqPred490 D.n ℝ → ℂ)
    (hu : Set.EqOn u (c • f + g) D.X) : matrix_eq_lem_36 D (β a) u y = c * matrix_eq_lem_36 D (β a) f y + matrix_eq_lem_36 D (β a) g y :=
  (hc a f g c hf hg y hy).2 u hu

theorem matrix_linear_eq_zero_lem_1558 (v : IsPolynomialRingsEqPred490 D.n ℂ) (c : ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrix_eq_lem_36 D v (fun _ => c) y = 0 := by simp [matrix_eq_lem_36]

theorem matrix_linear_lt_lem_220 (F G : D.X × ℂ → ℂ) (t : ℂ) : matrixLinearDef_414 (F + G) t = matrixLinearDef_414 F t + matrixLinearDef_414 G t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [matrixLinearDef_414, hy]

theorem matrix_linear_lt_lem_446 (F G : D.X × ℂ → ℂ) (t : ℂ) : matrixLinearDef_414 (F * G) t = matrixLinearDef_414 F t * matrixLinearDef_414 G t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [matrixLinearDef_414, hy]

theorem matrix_linear_lt_lem_374 (c : ℂ) (F : D.X × ℂ → ℂ) (t : ℂ) : matrixLinearDef_414 (c • F) t = c • matrixLinearDef_414 F t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [matrixLinearDef_414, hy]

theorem diff_eq_lem_120 (F : D.X × ℂ → ℂ) (y : D.X) (t : ℂ) : matrixLinearDef_414 F t y = F (y, t) := by
  simp [matrixLinearDef_414, y.2]

theorem diff_eq_lem_34 {F : D.X × ℂ → ℂ} (hF : SumStruct28 D F) (y : D.X) : Differentiable ℂ (fun u => F (y, u)) := by
  obtain ⟨ι, _, e, g, -, hF⟩ := hF
  have : (fun u => F (y, u)) = fun u => ∑ i, u ^ e i * g i y := funext fun u => hF (y, u)
  rw [this]
  have h' := Differentiable.sum (u := Finset.univ) (A := fun i (u : ℂ) => u ^ e i * g i y)
    fun i _ => ((differentiable_pow (e i) : Differentiable ℂ fun u : ℂ => u ^ e i)).mul_const (g i y)
  convert h' using 1
  funext u; simp [Finset.sum_apply]

theorem matrix_linear_eq_lem_13560 {F : D.X × ℂ → ℂ} (hF : SumStruct28 D F) (t : ℂ) : D.ComplexAnalyticNs154 (matrixLinearDef_414 F t) := (matrix_linear_mem_lem_440 hF t).1

variable (s : IsPolynomialRingsEqPred490 D.n ℝ → mvpolyPolyDef_1138 D → ℂ) {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} (h : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (d : ℕ)

theorem matrix_linear_eq_lem_7190 (hc : IsMatrixLinearMemPred58 D β) {F G : D.X × ℂ → ℂ} (hF : SumStruct28 D F) (hG : SumStruct28 D G) (i : mvpolyPolyDef_1138 D) :
    matrixLinearDef_1002 s β h d i (F + G) = matrixLinearDef_1002 s β h d i F + matrixLinearDef_1002 s β h d i G := by
  funext ⟨y, t⟩
  have core_arithmetic_eq_lem_15176 : derivDef_76 β (F + G) (y, t) = derivDef_76 β F (y, t) + derivDef_76 β G (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [derivDef_76, Fin.cons_zero, Pi.add_apply]
      first
        | rw [deriv_fun_add ((diff_eq_lem_34 hF y) _) ((diff_eq_lem_34 hG y) _)]
        | rw [show (fun u => (F + G) (y, u)) = fun u => F (y, u) + G (y, u) from rfl,
            deriv_fun_add ((diff_eq_lem_34 hF y) _) ((diff_eq_lem_34 hG y) _)]
      ring
    · simp only [derivDef_76, Fin.cons_succ, Pi.add_apply]
      have := matrix_linear_eq_lem_12468 hc (matrix_linear_eq_lem_13560 hF t) (matrix_linear_eq_lem_13560 hG t) y.2 a 1 (matrixLinearDef_414 (F + G) t)
        (by intro z _; simp [matrix_linear_lt_lem_220])
      rw [this, one_mul]
  simp only [matrixLinearDef_1002, Pi.add_apply, core_arithmetic_eq_lem_15176, Matrix.det_updateRow_add]
  ring

end h_step_hyp_37008

section h_step_hyp_44732
variable {D : PolynomialRingsNs280} {M w : ℕ} (s : IsPolynomialRingsEqPred490 D.n ℝ → mvpolyPolyDef_1138 D → ℂ) {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} (h : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (d : ℕ)

theorem matrix_linear_eq_lem_1986 (hc : IsMatrixLinearMemPred58 D β) {F : D.X × ℂ → ℂ} (hF : SumStruct28 D F) (c : ℂ) (i : mvpolyPolyDef_1138 D) :
    matrixLinearDef_1002 s β h d i (c • F) = c • matrixLinearDef_1002 s β h d i F := by
  funext ⟨y, t⟩
  have core_arithmetic_eq_lem_15176 : derivDef_76 β (c • F) (y, t) = c • derivDef_76 β F (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [derivDef_76, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      first
        | rw [deriv_const_mul c ((diff_eq_lem_34 hF y) _)]
        | rw [show (fun u => (c • F) (y, u)) = fun u => c * F (y, u) from rfl,
            deriv_const_mul c ((diff_eq_lem_34 hF y) _)]
      ring
    · simp only [derivDef_76, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have := matrix_linear_eq_lem_12468 hc (matrix_linear_eq_lem_13560 hF t) (matrix_linear_eq_lem_8100 (D := D) 0) y.2 a c (matrixLinearDef_414 (c • F) t)
        (by intro z _; simp [matrix_linear_lt_lem_374])
      rw [this]; simp [matrix_linear_eq_zero_lem_1558]
  simp only [matrixLinearDef_1002, Pi.smul_apply, core_arithmetic_eq_lem_15176, Matrix.det_updateRow_smul, smul_eq_mul]
  ring

theorem matrix_linear_eq_lem_8936 (hc : IsMatrixLinearMemPred58 D β) {F G : D.X × ℂ → ℂ} (hF : SumStruct28 D F) (hG : SumStruct28 D G) (i : mvpolyPolyDef_1138 D) :
    matrixLinearDef_1002 s β h d i (F * G) = F * matrixLinearDef_1002 s β h d i G + G * matrixLinearDef_1002 s β h d i F := by
  funext ⟨y, t⟩
  have core_arithmetic_eq_lem_15176 : derivDef_76 β (F * G) (y, t) = F (y, t) • derivDef_76 β G (y, t) + G (y, t) • derivDef_76 β F (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [derivDef_76, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      first
        | rw [deriv_fun_mul ((diff_eq_lem_34 hF y) _) ((diff_eq_lem_34 hG y) _)]
        | rw [show (fun u => (F * G) (y, u)) = fun u => F (y, u) * G (y, u) from rfl,
            deriv_fun_mul ((diff_eq_lem_34 hF y) _) ((diff_eq_lem_34 hG y) _)]
      ring
    · simp only [derivDef_76, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [matrix_linear_lt_lem_446, (hc a _ _ 0 (matrix_linear_eq_lem_13560 hF t) (matrix_linear_eq_lem_13560 hG t) y y.2).1, diff_eq_lem_120, diff_eq_lem_120]
  simp only [matrixLinearDef_1002, Pi.add_apply, Pi.mul_apply, core_arithmetic_eq_lem_15176, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  ring

theorem matrix_linear_eq_zero_lem_948 (hc : IsMatrixLinearMemPred58 D β) (c : ℂ) (i : mvpolyPolyDef_1138 D) : matrixLinearDef_1002 s β h d i (fun _ => c) = 0 := by
  funext ⟨y, t⟩
  have core_arithmetic_eq_lem_15176 : derivDef_76 β (fun _ => c) (y, t) = 0 := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [derivDef_76]
    · simp only [derivDef_76, Fin.cons_succ, Pi.zero_apply]
      have := matrix_linear_eq_lem_12468 hc (matrix_linear_eq_lem_8100 (D := D) 0) (matrix_linear_eq_lem_8100 (D := D) c) y.2 a 0
        (matrixLinearDef_414 (fun _ => c) t) (by intro z hz; simp [matrixLinearDef_414, hz])
      rw [this]; simp [matrix_linear_eq_zero_lem_1558]
  simp only [matrixLinearDef_1002, core_arithmetic_eq_lem_15176, Pi.zero_apply]
  rw [Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp), mul_zero]

theorem matrix_linear_eq_lem_4772 (hc : IsMatrixLinearMemPred58 D β) {k : ℕ} {g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hg : D.ComplexAnalyticNs154 g) (i : mvpolyPolyDef_1138 D) :
    matrixLinearDef_1002 s β h d i (hat D k g) = hat D (k + d) (fun y => h y * matrix_linear_le_of_matrix_lem_2 β s i k g y) := by
  funext ⟨y, t⟩
  have core_arithmetic_eq_lem_15176 : derivDef_76 β (hat D k g) (y, t) = t ^ k • (Fin.cons (k * g y) fun a => matrix_eq_lem_36 D (β a) g y : mvpolyPolyDef_1138 D → ℂ) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [derivDef_76, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, hat]
      rw [deriv_mul_const ((differentiable_pow k : Differentiable ℂ fun u : ℂ => u ^ k) t), deriv_pow_field]
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring
    · simp only [derivDef_76, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have := matrix_linear_eq_lem_12468 hc hg (matrix_linear_eq_lem_8100 (D := D) 0) y.2 a (t ^ k) (matrixLinearDef_414 (hat D k g) t)
        (by intro z hz; simp [matrixLinearDef_414, hz, hat])
      rw [this]; simp [matrix_linear_eq_zero_lem_1558]
  simp only [matrixLinearDef_1002, core_arithmetic_eq_lem_15176, Matrix.det_updateRow_smul, hat, det_eq_lem_144]
  ring

theorem matrix_linear_mem_lem_366 (hc : IsMatrixLinearMemPred58 D β) (i : mvpolyPolyDef_1138 D)
    (sumDef_264 : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → D.ArtinGaloisNs1316 M (w * (k + d)) (fun y => h y * matrix_linear_le_of_matrix_lem_2 β s i k f y))
    {F : D.X × ℂ → ℂ} (hF : F ∈ PolynomialRingsNs1660 D M w) : matrixLinearDef_1002 s β h d i F ∈ PolynomialRingsNs1660 D M w := by
  unfold PolynomialRingsNs1660 at hF
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, f, hf, rfl⟩ := hx
    rw [matrix_linear_eq_lem_4772 s h d hc hf.1.1]
    exact matrix_linear_mem_lem_1234 (sumDef_264 k f hf)
  | algebraMap c =>
    have e : algebraMap ℂ (D.X × ℂ → ℂ) c = fun _ => c := by funext _; simp
    rw [e, matrix_linear_eq_zero_lem_948 s h d hc]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    rw [matrix_linear_eq_lem_7190 s h d hc (abs_eq_lem_782 hx) (abs_eq_lem_782 hy)]; exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [matrix_linear_eq_lem_8936 s h d hc (abs_eq_lem_782 hx) (abs_eq_lem_782 hy)]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

def matrixLinearDef_314 (hc : IsMatrixLinearMemPred58 D β) (i : mvpolyPolyDef_1138 D)
    (sumDef_264 : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → D.ArtinGaloisNs1316 M (w * (k + d)) (fun y => h y * matrix_linear_le_of_matrix_lem_2 β s i k f y)) :
    Derivation ℂ (PolynomialRingsNs1660 D M w) (PolynomialRingsNs1660 D M w) :=
  Derivation.mk'
    { toFun := fun r => ⟨matrixLinearDef_1002 s β h d i r.1, matrix_linear_mem_lem_366 s h d hc i sumDef_264 r.2⟩
      map_add' := fun a b => Subtype.ext (matrix_linear_eq_lem_7190 s h d hc (abs_eq_lem_782 a.2) (abs_eq_lem_782 b.2) i)
      map_smul' := fun c a => Subtype.ext (matrix_linear_eq_lem_1986 s h d hc (abs_eq_lem_782 a.2) c i) }
    fun a b => Subtype.ext (matrix_linear_eq_lem_8936 s h d hc (abs_eq_lem_782 a.2) (abs_eq_lem_782 b.2) i)

theorem matrix_linear_eq_lem_11932 (hc : IsMatrixLinearMemPred58 D β) (i : mvpolyPolyDef_1138 D)
    (sumDef_264 : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → D.ArtinGaloisNs1316 M (w * (k + d)) (fun y => h y * matrix_linear_le_of_matrix_lem_2 β s i k f y)) (r : PolynomialRingsNs1660 D M w) :
    (matrixLinearDef_314 s h d hc i sumDef_264 r).1 = matrixLinearDef_1002 s β h d i r.1 := rfl

theorem matrix_linear_eq_of_mvpoly_poly_lem_448 {σ : Type} (x : σ → PolynomialRingsNs1660 D M w) (P : MvPolynomial σ ℂ) (p : D.X × ℂ) :
    (aeval x P : PolynomialRingsNs1660 D M w).1 p = eval (fun j => (x j).1 p) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.aeval_C]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

end h_step_hyp_44732

variable (S : WittSubspaceNs1120)

theorem matrix_linear_prop_lem_810 (h5 : F.MatrixLinearNs992) (hB : IsPolynomialRingsLtPred112)
    (hint : ∀ (D : PolynomialRingsNs280) Γ M w Ξ Y s 𝔇 β h, CoreArithmeticNs812 S D Γ M w Ξ Y s 𝔇 β h → ∀ x : mvpolyPolyDef_1138 D → PolynomialRingsNs1660 D M w,
      (∀ i, (x i).1 = hat D 1 (s · i)) → ∀ r, MatrixLinearNs2282 x ⊤ r) : IsCardEqPred4 S := by
  intro D Γ M w Ξ Y s 𝔇 β h hch
  have h_eq_hyp_3726 := hch
  obtain ⟨⟨r, Δ, z, -, h_eq_hyp_2418, -, h_step_hyp_260⟩, ⟨hbs, ⟨m, h_le_hyp_5840, hm⟩, hWr⟩, ⟨⟨-, -, h_step_hyp_21168, h_le_hyp_12074⟩, -, -, h_step_hyp_60028, b, hb, -⟩⟩ := hch
  obtain ⟨⟨A, -, hsA⟩, -, -, hhom, h_step_hyp_24646, coeff_ne_zero_of_val_lem, -⟩ := h_step_hyp_260
  have hM3 : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 3 := h_step_hyp_21168.trans h_le_hyp_12074
  set T := 𝔇.totalDegree with hT
  set d := T - 1 with hd
  have T1 : T = d + 1 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · rw [h0, mul_zero] at hm; simp at hm
    · omega
  have h_le_hyp_13608 : ∀ j, IsLinearRecurrenceMemPred2 D (D.core_arithmetic_eq_of_matrix_lem_476 3) w (s · j) := by
    intro j
    have e : (s · j) = fun y => ∑ i, ((A j i : ℤ) : ℂ) * z y i := by
      funext y; rw [hsA y]; simp [Matrix.mulVec, dotProduct]
    rw [e]; exact sum_mem_lem_1060 (D.core_arithmetic_eq_of_matrix_lem_476 3) Finset.univ (fun i => ((A j i : ℤ) : ℂ)) (fun i y => z y i) h_eq_hyp_2418.polynomial_rings_iff_lem_218
  have h_log_height_eq_hyp_6 : IsLinearRecurrenceMemPred2 D (D.core_arithmetic_eq_of_matrix_lem_476 3) m h := h_le_hyp_5840
  have hw : ∀ k, m + (w * (k + deriv_eq_zero_lem D) + 1) = w * (k + d) := by
    intro k; rw [T1] at hm; simp only [mul_add, mul_one] at hm ⊢; first | omega | linarith
  have sumDef_264 : ∀ (Γ' : Subgroup (matrixLinearDef_768 D.n)), Γ' ≤ D.core_arithmetic_eq_of_matrix_lem_476 3 → ∀ i k f, IsLinearRecurrenceMemPred2 D Γ' (w * k) f →
      IsLinearRecurrenceMemPred2 D Γ' (w * (k + d)) (fun y => h y * matrix_linear_le_of_matrix_lem_2 β s i k f y) := by
    intro Γ' h_step_hyp_63162 i k f hf
    rw [← hw k]
    exact matrix_linear_le_lem_396 Γ' (matrix_linear_prop_lem_530 _ h_step_hyp_63162 h_log_height_eq_hyp_6)
      ((hB D β hbs).2 Γ' h_step_hyp_63162 w k s f i (fun j => matrix_linear_prop_lem_530 _ h_step_hyp_63162 (h_le_hyp_13608 j)) hf)
  have hc : IsMatrixLinearMemPred58 D β := fun a f g c hf hg => ((hB D β hbs).1 a f g c hf hg).2
  let x : mvpolyPolyDef_1138 D → PolynomialRingsNs1660 D M w := fun i => ⟨hat D 1 (s · i), matrix_linear_mem_lem_1234 (by rw [mul_one]; exact matrix_linear_prop_lem_530 _ hM3 (h_le_hyp_13608 i))⟩
  let δ : mvpolyPolyDef_1138 D → Derivation ℂ (PolynomialRingsNs1660 D M w) (PolynomialRingsNs1660 D M w) := fun i => matrixLinearDef_314 s h d hc i (sumDef_264 _ hM3 i)
  have hx : ∀ j (p : D.X × ℂ), (x j).1 p = p.2 * s p.1 j := fun j p => by simp [x, hat]
  refine ⟨x, δ, fun i => ⟨rfl, fun k r hr y hy => ?_⟩, ⟨⟨matrix_linear_mem_lem_766 (matrix_linear_mem_lem_1102 h5 D), hint D Γ M w Ξ Y s 𝔇 β h h_eq_hyp_3726 x
      fun i => rfl⟩, ⟨matrix_linear_mem_lem_94 Γ, fun i => matrix_linear_iff_lem_144.2 ⟨(s · i), by rw [mul_one]; exact matrix_linear_prop_lem_530 _ h_le_hyp_12074 (h_le_hyp_13608 i), rfl⟩,
      fun j k a ha b hb => matrix_linear_mem_lem_1200 ha hb⟩, fun s' v core_arithmetic_eq_lem_15176 h0 => matrix_linear_eq_zero_of_sum_lem_34 s' v core_arithmetic_eq_lem_15176 h0, fun i => ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨hfm, h_eq_hyp_2206⟩ := (matrix_linear_iff_lem_1220 hM3 k r).1 hr
    show matrixLinearDef_414 (matrixLinearDef_1002 s β h d i r.1) 1 y = _
    rw [h_eq_hyp_2206, matrix_linear_eq_lem_4772 s h d hc hfm.1.1]
    simp [matrixLinearDef_414, hy, hat]
  · intro k r hr
    obtain ⟨f, hf, e⟩ := matrix_linear_iff_lem_144.1 hr
    refine matrix_linear_iff_lem_144.2 ⟨_, sumDef_264 Γ h_le_hyp_12074 i k f hf, ?_⟩
    show matrixLinearDef_1002 s β h d i r.1 = _
    rw [e, matrix_linear_eq_lem_4772 s h d hc hf.1.1]
  · apply Subtype.ext
    show matrixLinearDef_1002 s β h d i (hat D 1 (s · i)) = _
    rw [matrix_linear_eq_lem_4772 s h d hc (h_le_hyp_13608 i).1.1]
    funext ⟨y, t⟩
    rw [matrix_linear_eq_of_mvpoly_poly_lem_448]
    have e1 : (fun j => (x j).1 (y, t)) = fun j => t * s y j := funext fun j => hx j (y, t)
    rw [e1, matrix_linear_eq_of_mvpoly_poly_lem_358 hhom, hWr y y.2]
    simp only [hat, matrix_linear_eq_lem_11334]
    rw [T1]; ring
  · intro l hl
    apply Subtype.ext
    show matrixLinearDef_1002 s β h d i (hat D 1 (s · l)) = _
    rw [matrix_linear_eq_lem_4772 s h d hc (h_le_hyp_13608 l).1.1]
    funext ⟨y, t⟩
    simp [hat, matrix_linear_eq_zero_lem_1624 s β hl]
  · refine ⟨by rw [← T1]; exact hhom, fun h0 => ?_, fun μ => ?_⟩
    · have hb' : b ∈ D.X := h_step_hyp_60028 (Finset.mem_coe.2 hb)
      have := congrArg (fun q : PolynomialRingsNs1660 D M w => q.1 (⟨b, hb'⟩, 1)) h0
      simp only [matrix_linear_eq_of_mvpoly_poly_lem_448, hx, one_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at this
      exact coeff_ne_zero_of_val_lem b hb this
    · exact Subalgebra.mem_toSubring.2 ((mem_integralClosure_iff ℤ ℂ).2 (h_step_hyp_24646 μ).1)

theorem mvpoly_poly_eq_zero_lem_232 {D : PolynomialRingsNs280} {M w : ℕ} {κ : Type} [Fintype κ] {k : ℕ} (P : Polynomial (MvPolynomial κ ℂ))
    (hP : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) (a : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (matrix_det_ne_zero_of_lin_indep_lem_4 : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ)
    (hrel : ∀ y ∈ D.X, P.eval₂ (eval (matrix_det_ne_zero_of_lin_indep_lem_4 y)) (a y) = 0) (B : κ → PolynomialRingsNs1660 D M w)
    (hB : ∀ j (p : D.X × ℂ), (B j).1 p = p.2 * matrix_det_ne_zero_of_lin_indep_lem_4 p.1 j) (a' : PolynomialRingsNs1660 D M w) (ha : ∀ p, a'.1 p = p.2 ^ k * a p.1) :
    P.eval₂ (aeval B : MvPolynomial κ ℂ →ₐ[ℂ] PolynomialRingsNs1660 D M w).toRingHom a' = 0 := by
  apply Subtype.ext
  funext ⟨y, t⟩
  let ψ : PolynomialRingsNs1660 D M w →+* ℂ := (matrixLinearDef_252 (M := M) (w := w) y t).toRingHom
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r : PolynomialRingsNs1660 D M w, r.1 (y, t) = ψ r := fun r => rfl
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12 0, map_zero, Polynomial.hom_eval₂]
  have hc : ψ.comp (aeval B : MvPolynomial κ ℂ →ₐ[ℂ] PolynomialRingsNs1660 D M w).toRingHom =
      eval (fun j => t * matrix_det_ne_zero_of_lin_indep_lem_4 y j) := by
    refine RingHom.ext fun q => ?_
    show (aeval B q : PolynomialRingsNs1660 D M w).1 (y, t) = _
    rw [matrix_linear_eq_of_mvpoly_poly_lem_448]
    have hBf : (fun j => (B j).1 (y, t)) = fun j => t * matrix_det_ne_zero_of_lin_indep_lem_4 y j := funext fun j => hB j (y, t)
    rw [hBf]
  rw [hc, ← matrix_linear_eq_of_mvpoly_poly_lem_12 a', ha, Polynomial.eval₂_eq_sum_range]
  have e := hrel y y.2
  rw [Polynomial.eval₂_eq_sum_range] at e
  calc ∑ m ∈ Finset.range (P.natDegree + 1), eval (fun j => t * matrix_det_ne_zero_of_lin_indep_lem_4 y j) (P.coeff m) * (t ^ k * a y) ^ m
      = t ^ (P.natDegree * k) * ∑ m ∈ Finset.range (P.natDegree + 1), eval (matrix_det_ne_zero_of_lin_indep_lem_4 y) (P.coeff m) * a y ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        rw [matrix_linear_eq_of_mvpoly_poly_lem_358 (hP m), mul_pow, ← pow_mul]
        have : P.natDegree * k = (P.natDegree - m) * k + k * m := by
          rw [mul_comm k m, ← add_mul, Nat.sub_add_cancel hm']
        rw [this, pow_add]; ring
    _ = 0 := by rw [e, mul_zero]

theorem matrix_linear_eq_lem_10196 : ∀ (D : PolynomialRingsNs280) Γ M w Ξ Y s 𝔇 β h, CoreArithmeticNs812 S D Γ M w Ξ Y s 𝔇 β h → ∀ x : mvpolyPolyDef_1138 D → PolynomialRingsNs1660 D M w,
    (∀ i, (x i).1 = hat D 1 (s · i)) → ∀ r, MatrixLinearNs2282 x ⊤ r := by
  intro D Γ M w Ξ Y s 𝔇 β h hch x hx0
  obtain ⟨⟨abelianHeightsDef_526, Δ, z, -, h_eq_hyp_2418, -, h_step_hyp_260⟩, -, ⟨⟨M0, -, h_step_hyp_21168, h_le_hyp_12074⟩, -⟩⟩ := hch
  obtain ⟨-, ⟨mvpoly_poly_det_exists_lem_2, h_step_hyp_47718, -, hdom⟩, -⟩ := h_step_hyp_260
  have hM3 : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 3 := h_step_hyp_21168.trans h_le_hyp_12074
  have hx : ∀ j (p : D.X × ℂ), (x j).1 p = p.2 * s p.1 j := fun j p => by rw [hx0]; simp [hat]
  letI : Algebra (MvPolynomial (mvpolyPolyDef_1138 D) (⊤ : Subring ℂ)) (PolynomialRingsNs1660 D M w) := (matrixDetDef_42 x ⊤).toAlgebra
  have hC : ∀ c : ℂ, algebraMap ℂ (PolynomialRingsNs1660 D M w) c =
      algebraMap (MvPolynomial (mvpolyPolyDef_1138 D) (⊤ : Subring ℂ)) (PolynomialRingsNs1660 D M w) (C ⟨c, Subring.mem_top c⟩) := by
    intro c; show _ = matrixDetDef_42 x ⊤ _; simp [matrixDetDef_42]
  have h_step_hyp_44032 : ∀ c : ℂ, IsIntegral (MvPolynomial (mvpolyPolyDef_1138 D) (⊤ : Subring ℂ)) (algebraMap ℂ (PolynomialRingsNs1660 D M w) c) := fun c => by
    rw [hC]; exact isIntegral_algebraMap
  let e : ℂ →+* (⊤ : Subring ℂ) := (RingHom.id ℂ).codRestrict ⊤ fun c => Subring.mem_top c
  have he : ∀ c, ((e c : (⊤ : Subring ℂ)) : ℂ) = c := fun c => rfl
  have h_step_hyp_16642 : (matrixDetDef_42 x ⊤).comp (MvPolynomial.map e) =
      (aeval x : MvPolynomial (mvpolyPolyDef_1138 D) ℂ →ₐ[ℂ] PolynomialRingsNs1660 D M w).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [matrixDetDef_42, he]
    · intro i; simp [matrixDetDef_42]
  let Z : Fin abelianHeightsDef_526 → PolynomialRingsNs1660 D M w := fun i =>
    ⟨hat D 1 (z · i), matrix_linear_mem_lem_1234 (by rw [mul_one]; exact matrix_linear_prop_lem_530 _ hM3 (h_eq_hyp_2418.polynomial_rings_iff_lem_218 i))⟩
  have IsConvexMeasureExistsPred82 : ∀ j (p : D.X × ℂ), (Z j).1 p = p.2 * z p.1 j := fun j p => by simp [Z, hat]
  have h_step_hyp_14122 : ∀ i, IsIntegral (MvPolynomial (mvpolyPolyDef_1138 D) (⊤ : Subring ℂ)) (Z i) := by
    intro i
    obtain ⟨Q, h_eq_hyp_5318, h_step_hyp_16638, h_eq_hyp_6570, -⟩ := hdom i
    have e0 := mvpoly_poly_eq_zero_lem_232 Q (fun m => (h_step_hyp_16638 m).1) (fun y => mvpoly_poly_det_exists_lem_2 * z y i) s h_eq_hyp_6570 x hx (mvpoly_poly_det_exists_lem_2 • Z i)
      (fun p => by simp [IsConvexMeasureExistsPred82]; try ring)
    have hI : IsIntegral (MvPolynomial (mvpolyPolyDef_1138 D) (⊤ : Subring ℂ)) (mvpoly_poly_det_exists_lem_2 • Z i) := by
      refine ⟨Q.map (MvPolynomial.map e), h_eq_hyp_5318.map _, ?_⟩
      rw [Polynomial.eval₂_map,
        show algebraMap (MvPolynomial (mvpolyPolyDef_1138 D) (⊤ : Subring ℂ)) (PolynomialRingsNs1660 D M w) = matrixDetDef_42 x ⊤ from rfl, h_step_hyp_16642]
      exact e0
    have e : Z i = algebraMap ℂ (PolynomialRingsNs1660 D M w) mvpoly_poly_det_exists_lem_2⁻¹ * (mvpoly_poly_det_exists_lem_2 • Z i) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ h_step_hyp_47718, one_smul]
    rw [e]; exact (h_step_hyp_44032 _).mul hI
  let IsLogHeightDiscrFinrankExistsPred30 := Algebra.adjoin (MvPolynomial (mvpolyPolyDef_1138 D) (⊤ : Subring ℂ)) (Set.range Z)
  haveI : Algebra.IsIntegral (MvPolynomial (mvpolyPolyDef_1138 D) (⊤ : Subring ℂ)) IsLogHeightDiscrFinrankExistsPred30 :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact h_step_hyp_14122 i)
  have h_mem_hyp_2668 : ∀ q : MvPolynomial (Fin abelianHeightsDef_526) ℂ, aeval Z q ∈ IsLogHeightDiscrFinrankExistsPred30 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, hC]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hgen : ∀ k f (hf : D.ArtinGaloisNs1316 M (w * k) f),
      IsIntegral (MvPolynomial (mvpolyPolyDef_1138 D) (⊤ : Subring ℂ)) (⟨hat D k f, matrix_linear_mem_lem_1234 hf⟩ : PolynomialRingsNs1660 D M w) := by
    intro k f hf
    obtain ⟨P, h_step_hyp_1450, h_step_hyp_40060, h_prod_le_hyp_18⟩ := h_eq_hyp_2418.int M k f M0 hf
    have e0 := mvpoly_poly_eq_zero_lem_232 P (fun m => (h_step_hyp_40060 m).1) f z h_prod_le_hyp_18 Z IsConvexMeasureExistsPred82 ⟨hat D k f, matrix_linear_mem_lem_1234 hf⟩ (fun p => rfl)
    let φ : MvPolynomial (Fin abelianHeightsDef_526) ℂ →+* IsLogHeightDiscrFinrankExistsPred30 :=
      (aeval Z : MvPolynomial (Fin abelianHeightsDef_526) ℂ →ₐ[ℂ] PolynomialRingsNs1660 D M w).toRingHom.codRestrict IsLogHeightDiscrFinrankExistsPred30 h_mem_hyp_2668
    have hI : IsIntegral IsLogHeightDiscrFinrankExistsPred30 (⟨hat D k f, matrix_linear_mem_lem_1234 hf⟩ : PolynomialRingsNs1660 D M w) := by
      refine ⟨P.map φ, h_step_hyp_1450.map _, ?_⟩
      rw [Polynomial.eval₂_map, show (algebraMap IsLogHeightDiscrFinrankExistsPred30 (PolynomialRingsNs1660 D M w)).comp φ =
        (aeval Z : MvPolynomial (Fin abelianHeightsDef_526) ℂ →ₐ[ℂ] PolynomialRingsNs1660 D M w).toRingHom from RingHom.ext fun q => rfl]
      exact e0
    exact isIntegral_trans _ hI
  have key : ∀ (F : D.X × ℂ → ℂ) (hF : F ∈ PolynomialRingsNs1660 D M w),
      IsIntegral (MvPolynomial (mvpolyPolyDef_1138 D) (⊤ : Subring ℂ)) (⟨F, hF⟩ : PolynomialRingsNs1660 D M w) := by
    intro F hF
    unfold PolynomialRingsNs1660 at hF
    induction hF using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨k, f, hf, rfl⟩ := hu
      exact hgen k f hf
    | algebraMap c => exact h_step_hyp_44032 c
    | add u v _ _ hu core_arithmetic_eq_lem_15176 => exact hu.add core_arithmetic_eq_lem_15176
    | mul u v _ _ hu core_arithmetic_eq_lem_15176 => exact hu.mul core_arithmetic_eq_lem_15176
  intro r
  exact key r.1 r.2

theorem matrix_linear_eq_lem_9822 (h5 : F.MatrixLinearNs992) (hB : IsPolynomialRingsLtPred112) : IsCardEqPred4 S := matrix_linear_prop_lem_810 S h5 hB (matrix_linear_eq_lem_10196 S)

theorem matrix_linear_eq_lem_14008 (h5 : F.MatrixLinearNs992) : IsCardEqPred4 S := matrix_linear_eq_lem_9822 S h5 matrix_linear_eq_lem_10838

end PureShimura.CombinatoricsGraphNs948
