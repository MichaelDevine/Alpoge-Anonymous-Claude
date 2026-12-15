import Proofs.ComplexAnalytic.CMatrixAbsExists
import Proofs.ComplexAnalytic.ComplexAnalyticNs182MatrixDetEq
import Proofs.CoreArithmetic.PCoreArithmeticEqPart3

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.C.ComplexAnalyticNs182
open MatrixLinearNs2372 CoreArithmeticNs1418 CoreArithmeticNs1418.P Matrix Complex Filter Topology Finset
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
variable {g M : ℕ}

def core_arithmetic_le_lem_90 (ν : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ) (F : MatrixLinearNs774 g → ℂ) (p : complexAnalyticDef_90 g × MatrixLinearNs774 g) : ℂ := ν (fun u => F u * complexAnalyticDef_58 p.2 u) p.1
def IsDerivSumMemPred (ν : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ) : Prop := ∀ F (p : complexAnalyticDef_90 g × MatrixLinearNs774 g), ConvexMeasureDynNs F → p.1 ∈ ArtinGaloisNs2080 g → AnalyticAt ℂ (core_arithmetic_le_lem_90 ν F) p ∧
  ∀ ξ, fderiv ℂ (core_arithmetic_le_lem_90 ν F) p ξ = ∑ q : Fin g × Fin g, Real.pi * I * sym ξ.1 q.1 q.2 * core_arithmetic_le_lem_90 ν (fun u => F u * u q.1 * u q.2) p +
    ∑ k, ξ.2 k * core_arithmetic_le_lem_90 ν (fun u => F u * u k) p
def matrixLinearDef_10 (g : ℕ) : complexAnalyticDef_90 g × MatrixLinearNs774 g →L[ℂ] complexAnalyticDef_90 g × MatrixLinearNs774 g := (ContinuousLinearMap.fst ℂ _ _).prod 0
def MatrixLinearNs1124 (i j : Option (Fin g)) (u : MatrixLinearNs774 g) : ℂ := mvpolyPolySumDef_62 i u * mvpolyPolySumDef_62 j u
def val_iff_lem_8 (M : ℕ) (ν : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ) (F : MatrixLinearNs774 g → ℂ) (p : complexAnalyticDef_90 g × MatrixLinearNs774 g) : ℂ := core_arithmetic_le_lem_90 ν F p / MatrixLinearNs2180 M p.1
def den (M : ℕ) : (Option (Fin g) × Option (Fin g)) × MatrixLinearNs1568 g M ⊕ Bool → complexAnalyticDef_90 g × MatrixLinearNs774 g → ℂ
  | .inl k => fun p => val_iff_lem_8 M (CoreArithmeticNs1748 M (complexAnalyticDef_42 k.1.1 + complexAnalyticDef_42 k.1.2) fun i => k.2 i) (MatrixLinearNs1124 none none) (matrixLinearDef_10 g p)
  | .inr false => fun p => (of fun i j => val_iff_lem_8 M (CoreArithmeticNs1748 M (complexAnalyticDef_42 (some i)) 0) (MatrixLinearNs1124 (some j) none) (matrixLinearDef_10 g p)).det
  | .inr true => val_iff_lem_8 M (CoreArithmeticNs1748 M 0 0) (MatrixLinearNs1124 none none)
def MatrixLinearNs1222 (g M : ℕ) : Set (complexAnalyticDef_90 g × MatrixLinearNs774 g → ℂ) :=
  {f | (∃ c i j, f = fun p => val_iff_lem_8 M (sumDef_210 M c) (MatrixLinearNs1124 i j) (matrixLinearDef_10 g p)) ∨ ∃ c i, f = val_iff_lem_8 M (sumDef_210 M c) (MatrixLinearNs1124 i none)}
def CoreArithmeticNs3954 (g M : ℕ) : Set (complexAnalyticDef_90 g × MatrixLinearNs774 g → ℂ) := MatrixLinearNs1222 g M ∪ Set.range fun a p => (den M a p)⁻¹

theorem complex_analytic_eq_lem_176 : MatrixLinearNs1124 (g := g) none none = 1 := funext fun _ => one_mul _
theorem complex_analytic_eq_lem_314 (j : Fin g) : MatrixLinearNs1124 (some j) none = fun u => u j := funext fun _ => mul_one _
theorem prod_lt_lem_4 (a : CoreArithmeticNs2062 g M) (p : complexAnalyticDef_90 g × MatrixLinearNs774 g) : mvpolyPolyDef_182 M a p = val_iff_lem_8 M (sumDef_210 M a.1) (MatrixLinearNs1124 a.2.1 a.2.2) p := by
  unfold mvpolyPolyDef_182 val_iff_lem_8 core_arithmetic_le_lem_90 MatrixLinearNs1124; rfl
theorem core_arithmetic_eq_zero_lem_166 (ν : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ) (F : MatrixLinearNs774 g → ℂ) (p : complexAnalyticDef_90 g × MatrixLinearNs774 g) : core_arithmetic_le_lem_90 ν F (matrixLinearDef_10 g p) = ν F p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [complexAnalyticDef_58, matrixLinearDef_10])
theorem complex_analytic_eq_lem_622 (ν : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ) (F : MatrixLinearNs774 g → ℂ) (p : complexAnalyticDef_90 g × MatrixLinearNs774 g) : val_iff_lem_8 M ν F (matrixLinearDef_10 g p) = ν F p.1 / MatrixLinearNs2180 M p.1 := by
  rw [val_iff_lem_8, core_arithmetic_eq_zero_lem_166]; rfl
theorem complex_analytic_eq_lem_38 (ν : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ) (p : complexAnalyticDef_90 g × MatrixLinearNs774 g) : core_arithmetic_le_lem_90 ν (MatrixLinearNs1124 none none) p = ν (complexAnalyticDef_58 p.2) p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [complex_analytic_eq_lem_176])
theorem val_norm_lt_lem_2 {ν : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ} {F F' : MatrixLinearNs774 g → ℂ} (h : ∀ u, F u = F' u) (p : complexAnalyticDef_90 g × MatrixLinearNs774 g) :
    val_iff_lem_8 M ν F p = val_iff_lem_8 M ν F' p := by rw [funext h]
theorem absDef_12 (sum_eq_lem_1098 : IsDetNeZeroPred8) (hM : MatrixLinearNs1324 g M) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1340 g) : MatrixLinearNs2180 M v ≠ 0 := core_arithmetic_ne_zero_lem_236 sum_eq_lem_1098 hM core_arithmetic_eq_lem_15176 0
theorem complex_analytic_eq_zero_lem_24 (p : complexAnalyticDef_90 g × MatrixLinearNs774 g) : MatrixLinearNs2180 M p.1 = core_arithmetic_le_lem_90 (CoreArithmeticNs1748 M 0 0) 1 (matrixLinearDef_10 g p) := (core_arithmetic_eq_zero_lem_166 (CoreArithmeticNs1748 M 0 0) 1 p).symm
theorem matrix_linear_eq_zero_lem_894 (i j : Fin g) : sym (0 : complexAnalyticDef_90 g) i j = 0 := by simp [sym]

section
variable (core_arithmetic_iff_lem_726 : IsConvexLtPred)
include core_arithmetic_iff_lem_726

theorem core_arithmetic_eq_lem_18228 (i : Option (Fin g)) : ConvexMeasureDynNs (mvpolyPolySumDef_62 i) := by
  cases i
  exacts [combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726, combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 _]

theorem complex_analytic_eq_lem_392 (exp_norm_eq_lem_26 : CoreArithmeticNs780) {Λ : ℕ} (hΛ : 0 < Λ) (a b : Fin g → ℝ) : IsDerivSumMemPred (matrix_linear_le_lem_2338 Λ a b) := fun F p hF hp => by
  have f : CombinatoricsGraphNs120 (matrix_linear_le_lem_2338 Λ a b) := (core_arithmetic_iff_lem_726 g).2.2.2.2.2.2.1 _ _ _ hΛ
  have t1 := fun k => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 hF (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 k)) (combinatorics_graph_eq_lem_3748 core_arithmetic_iff_lem_726 p.2)
  have t2 := fun q : Fin g × Fin g => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 hF (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 q.1)) (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 q.2)) (combinatorics_graph_eq_lem_3748 core_arithmetic_iff_lem_726 p.2)
  refine ⟨(exp_norm_eq_lem_26 g Λ a b F p hΛ hF hp).1, fun ξ => ((exp_norm_eq_lem_26 g Λ a b F p hΛ hF hp).2 ξ).trans ?_⟩
  simp only [core_arithmetic_le_lem_90]
  rw [← f.core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 hp _ _ t1, ← f.core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 hp _ _ t2, ← f.add' hp (sum_mem_lem_1500 core_arithmetic_iff_lem_726 _ fun q => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _) (t2 q))
    (sum_mem_lem_1500 core_arithmetic_iff_lem_726 _ fun q => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _) (t1 q))]
  refine congrArg (matrix_linear_le_lem_2338 Λ a b · p.1) (funext fun u => ?_)
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, mul_sum, sum_mul, add_mul]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

theorem complex_analytic_eq_lem_436 (exp_norm_eq_lem_26 : CoreArithmeticNs780) (c : MatrixLinearNs1568 g M) : IsDerivSumMemPred (sumDef_210 M c) := fun F p hF hp => by
  obtain ⟨a, b⟩ := complex_analytic_eq_lem_392 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 one_pos (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F p hF hp
  refine ⟨analyticAt_const.mul a, fun ξ => (DFunLike.congr_fun (fderiv_const_mul a.differentiableAt _) ξ).trans ?_⟩
  rw [ContinuousLinearMap.smul_apply, b, smul_eq_mul, mul_add, mul_sum, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => mul_left_comm _ _ _) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem deriv_eq_lem_468 {ν : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ} (h : IsDerivSumMemPred ν) {F : MatrixLinearNs774 g → ℂ} (hF : ConvexMeasureDynNs F) {p : complexAnalyticDef_90 g × MatrixLinearNs774 g} (hp : p.1 ∈ ConvexMeasureNs1340 g) (k : Fin g)
    (ε : ℂ) : fderiv ℂ (core_arithmetic_le_lem_90 ν F) p (0, ε • Pi.single k 1) = ε * core_arithmetic_le_lem_90 ν (fun u => F u * u k) p := by
  rw [(h F p hF (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 hp)).2]
  simp [matrix_linear_eq_zero_lem_894, Pi.single_apply]

theorem complex_analytic_eq_lem_202 (exp_norm_eq_lem_26 : CoreArithmeticNs780) (hM : MatrixLinearNs1324 g M) : IsDerivSumMemPred (CoreArithmeticNs1748 (g := g) M 0 0) :=
  complex_analytic_eq_lem_392 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 (by have := Nat.le_of_dvd hM.nat_deg_exists_lem_2 hM.2; omega) _ _

theorem matrix_linear_iff_of_mvpoly_poly_lem_2 (i j : Option (Fin g)) : ConvexMeasureDynNs (MatrixLinearNs1124 i j) := combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (core_arithmetic_eq_lem_18228 core_arithmetic_iff_lem_726 i) (core_arithmetic_eq_lem_18228 core_arithmetic_iff_lem_726 j)

attribute [local irreducible] matrix_linear_le_lem_2338 sumDef_210 CoreArithmeticNs1748 P.MatrixLinearNs2180

theorem mvpoly_poly_ideal_eq_zero_lem_10 {ν : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ} (h : IsDerivSumMemPred ν) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1340 g) : MatrixLinearNs166 fun i j t => core_arithmetic_le_lem_90 ν (MatrixLinearNs1124 i j) (v, t) := by
  refine ⟨fun i => by simp only [show MatrixLinearNs1124 none i = MatrixLinearNs1124 i none from funext fun _ => mul_comm _ _], fun i j t ε => ?_⟩
  have artinGaloisDef_74 := matrix_linear_iff_of_mvpoly_poly_lem_2 core_arithmetic_iff_lem_726 i none
  refine ((h _ (v, t) artinGaloisDef_74 (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176)).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 v).prodMk
    ((((hasDerivAt_id' (0 : ℂ)).const_mul ε).smul_const (Pi.single j 1 : MatrixLinearNs774 g)).const_add t)) (by simp)).congr_deriv ?_
  rw [mul_one, deriv_eq_lem_468 core_arithmetic_iff_lem_726 h artinGaloisDef_74 core_arithmetic_eq_lem_15176, show (fun u => MatrixLinearNs1124 i none u * u j) = MatrixLinearNs1124 i (some j) from funext fun u => by simp [MatrixLinearNs1124, mvpolyPolySumDef_62]]

variable {G : Set (complexAnalyticDef_90 g × MatrixLinearNs774 g → ℂ)} {b : ℕ}

theorem core_arithmetic_eq_lem_23704 {ν : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ} (h : IsDerivSumMemPred ν) {F : MatrixLinearNs774 g → ℂ} (hF : ConvexMeasureDynNs F) (π : complexAnalyticDef_90 g × MatrixLinearNs774 g → complexAnalyticDef_90 g × MatrixLinearNs774 g)
    (hπ : ∀ p, (π p).1 = p.1) (η : complexAnalyticDef_90 g × MatrixLinearNs774 g) (h1 : ∀ k, Q (absDef_316 g M) G b fun p => val_iff_lem_8 M ν (fun u => F u * u k) (π p))
    (h2 : η.1 = 0 ∨ ∀ k l, Q (absDef_316 g M) G b fun p => val_iff_lem_8 M ν (fun u => F u * u k * u l) (π p)) :
    Q (absDef_316 g M) G b fun p => fderiv ℂ (core_arithmetic_le_lem_90 ν F) (π p) η / MatrixLinearNs2180 M p.1 := by
  refine ((Q.core_arithmetic_prop_lem_8 univ (F := fun (q : Fin g × Fin g) p => Real.pi * I * sym η.1 q.1 q.2 *
    val_iff_lem_8 M ν (fun u => F u * u q.1 * u q.2) (π p)) fun q _ => ?_).add
      (Q.core_arithmetic_prop_lem_8 univ fun k _ => (h1 k).matrix_det_eq_zero_lem_2 (η.2 k))).congr fun p hp => ?_
  · exact h2.elim (fun e => (Q.c b 0).congr fun _ _ => by rw [e, matrix_linear_eq_zero_lem_894, mul_zero, zero_mul]) fun h => (h _ _).matrix_det_eq_zero_lem_2 _
  · rw [(h F _ hF (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 (hπ p ▸ hp.1))).2]
    simp only [add_div, sum_div, mul_div_assoc, val_iff_lem_8, hπ]

variable (matrix_linear_mem_lem_244 : IsSumExistsPred40) (sum_eq_lem_1098 : IsDetNeZeroPred8) (hM : MatrixLinearNs1324 g M)
include hM

include sum_eq_lem_1098 in
theorem deriv_eq_lem_784 (exp_norm_eq_lem_26 : CoreArithmeticNs780) {ν : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ} (h : IsDerivSumMemPred ν) {F : MatrixLinearNs774 g → ℂ} (hF : ConvexMeasureDynNs F) (π : complexAnalyticDef_90 g × MatrixLinearNs774 g →L[ℂ] complexAnalyticDef_90 g × MatrixLinearNs774 g)
    (hπ : ∀ p, (π p).1 = p.1) {p : complexAnalyticDef_90 g × MatrixLinearNs774 g} (hp : p ∈ absDef_316 g M) :
    AnalyticAt ℂ (fun p => val_iff_lem_8 M ν F (π p)) p ∧ ∀ ξ, fderiv ℂ (fun p => val_iff_lem_8 M ν F (π p)) p ξ =
      fderiv ℂ (core_arithmetic_le_lem_90 ν F) (π p) (π ξ) / MatrixLinearNs2180 M p.1 -
        val_iff_lem_8 M ν F (π p) * (fderiv ℂ (core_arithmetic_le_lem_90 (CoreArithmeticNs1748 M 0 0) 1) (matrixLinearDef_10 g p) (matrixLinearDef_10 g ξ) / MatrixLinearNs2180 M p.1) := by
  have a1 := (h F (π p) hF (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 (hπ p ▸ hp.1))).1
  have a2 := (complex_analytic_eq_lem_202 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 hM 1 (matrixLinearDef_10 g p) (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 hp.1)).1
  have n : core_arithmetic_le_lem_90 (CoreArithmeticNs1748 M 0 0) 1 (matrixLinearDef_10 g p) ≠ 0 := complex_analytic_eq_zero_lem_24 (M := M) p ▸ absDef_12 sum_eq_lem_1098 hM hp.1
  simp only [val_iff_lem_8, hπ]
  simp only [complex_analytic_eq_zero_lem_24]
  refine ⟨(a1.comp (π.analyticAt p)).div (a2.comp ((matrixLinearDef_10 g).analyticAt p)) n, fun ξ => ?_⟩
  simp only [div_eq_mul_inv]
  rw [HasFDerivAt.fderiv (f := fun p => core_arithmetic_le_lem_90 ν F (π p) * (core_arithmetic_le_lem_90 (CoreArithmeticNs1748 M 0 0) 1 (matrixLinearDef_10 g p))⁻¹)
    ((a1.differentiableAt.hasFDerivAt.comp p π.hasFDerivAt).mul ((hasDerivAt_inv n).comp_hasFDerivAt p
      (a2.differentiableAt.hasFDerivAt.comp p (matrixLinearDef_10 g).hasFDerivAt)))]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp]
  ring

omit core_arithmetic_iff_lem_726 in
include sum_eq_lem_1098 in
theorem core_arithmetic_eq_lem_76 {p : complexAnalyticDef_90 g × MatrixLinearNs774 g} (core_arithmetic_eq_lem_15176 : p.1 ∈ ConvexMeasureNs1340 g) : (∀ i, val_iff_lem_8 M (CoreArithmeticNs1748 M (complexAnalyticDef_42 (some i)) 0) (MatrixLinearNs1124 none none) (matrixLinearDef_10 g p) ≠ 0) ∧
    den M (.inr false) p = (∏ i, val_iff_lem_8 M (CoreArithmeticNs1748 M (complexAnalyticDef_42 (some i)) 0) (MatrixLinearNs1124 none none) (matrixLinearDef_10 g p)) * (complexAnalyticDef_78 M p.1).det := by
  have n : ∀ i, CoreArithmeticNs1748 M (complexAnalyticDef_42 (some i)) 0 1 p.1 ≠ 0 := fun i => by simpa [complexAnalyticDef_42] using ((sum_eq_lem_1098 g M hM).2.2 _ core_arithmetic_eq_lem_15176).1 (some i) none 0
  simp only [den, complex_analytic_eq_lem_622, complex_analytic_eq_lem_176, complex_analytic_eq_lem_314]
  refine ⟨fun i => div_ne_zero (n i) (absDef_12 sum_eq_lem_1098 hM core_arithmetic_eq_lem_15176), ?_⟩
  rw [← det_diagonal, ← det_mul]
  refine congrArg det (Matrix.ext fun i j => ?_)
  rw [diagonal_mul, complexAnalyticDef_78, of_apply, of_apply, mul_comm, div_mul_div_cancel₀ (n i)]

omit core_arithmetic_iff_lem_726 in
include sum_eq_lem_1098 in
theorem artin_galois_ne_zero_of_matrix_det_lem (a) {p : complexAnalyticDef_90 g × MatrixLinearNs774 g} (hp : p ∈ absDef_316 g M) : den M a p ≠ 0 := by
  have k := (sum_eq_lem_1098 g M hM).2.2 _ hp.1
  rcases a with k' | _ | _
  · simp only [den, complex_analytic_eq_lem_622, complex_analytic_eq_lem_176]
    exact div_ne_zero (k.1 _ _ _) (absDef_12 sum_eq_lem_1098 hM hp.1)
  · rw [(core_arithmetic_eq_lem_76 sum_eq_lem_1098 hM hp.1).2]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ => (core_arithmetic_eq_lem_76 sum_eq_lem_1098 hM hp.1).1 i) k.2.1
  · simp only [den, val_iff_lem_8, complex_analytic_eq_lem_38]
    exact div_ne_zero hp.2 (absDef_12 sum_eq_lem_1098 hM hp.1)

theorem complex_analytic_exists_lem_76 (exp_norm_eq_lem_26 : CoreArithmeticNs780) : IsOpen (absDef_316 g M) :=
  isOpen_iff_mem_nhds.2 fun p hp => inter_mem (((core_arithmetic_iff_lem_726 g).2.2.2.2.1.preimage continuous_fst).mem_nhds hp.1)
    (((complex_analytic_eq_lem_202 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 hM _ p (matrix_linear_iff_of_mvpoly_poly_lem_2 core_arithmetic_iff_lem_726 none none) (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 hp.1)).1.continuousAt.eventually_ne
      ((complex_analytic_eq_lem_38 (CoreArithmeticNs1748 M 0 0) p).trans_ne hp.2)).mono fun q h => (complex_analytic_eq_lem_38 (CoreArithmeticNs1748 M 0 0) q).symm.trans_ne h)

include matrix_linear_mem_lem_244
theorem sum_mem_lem_1634 (k : Fin g → ℤ) (c : artinGaloisDef_1040 g → ℕ) : ∃ z : MatrixLinearNs1568 g M → ℂ, ∀ F, ConvexMeasureDynNs F → ∀ p : complexAnalyticDef_90 g × MatrixLinearNs774 g, p.1 ∈ ConvexMeasureNs1340 g →
    val_iff_lem_8 M (CoreArithmeticNs1748 M k c) F p = ∑ d, z d * val_iff_lem_8 M (sumDef_210 M d) F p := by
  obtain ⟨z, -, hz⟩ := matrix_linear_mem_lem_244 g M k c hM.nat_deg_exists_lem_2 hM.IsCoreArithmeticEqPred2
  refine ⟨z, fun F hF p hp => ?_⟩
  simp only [val_iff_lem_8, core_arithmetic_le_lem_90, hz _ (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 hF (combinatorics_graph_eq_lem_3748 core_arithmetic_iff_lem_726 p.2)) _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 hp), sum_div, mul_div_assoc]

theorem complex_analytic_eq_lem_618 (k : Fin g → ℤ) (c : artinGaloisDef_1040 g → ℕ) {F : MatrixLinearNs774 g → ℂ} (hF : ConvexMeasureDynNs F) (π : complexAnalyticDef_90 g × MatrixLinearNs774 g → complexAnalyticDef_90 g × MatrixLinearNs774 g)
    (hπ : ∀ p, (π p).1 = p.1) (h : ∀ d, Q (absDef_316 g M) G b fun p => val_iff_lem_8 M (sumDef_210 M d) F (π p)) :
    Q (absDef_316 g M) G b fun p => val_iff_lem_8 M (CoreArithmeticNs1748 M k c) F (π p) := by
  obtain ⟨z, hz⟩ := sum_mem_lem_1634 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM k c
  exact (Q.core_arithmetic_prop_lem_8 univ fun d _ => (h d).matrix_det_eq_zero_lem_2 (z d)).congr fun p hp => hz F hF _ (hπ p ▸ hp.1)

theorem complex_analytic_eq_lem_772 (k : Fin g → ℤ) (c : artinGaloisDef_1040 g → ℕ) (i j : Option (Fin g)) :
    Q (absDef_316 g M) (MatrixLinearNs1222 g M) 1 fun p => val_iff_lem_8 M (CoreArithmeticNs1748 M k c) (MatrixLinearNs1124 i j) (matrixLinearDef_10 g p) :=
  complex_analytic_eq_lem_618 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM k c (matrix_linear_iff_of_mvpoly_poly_lem_2 core_arithmetic_iff_lem_726 i j) (matrixLinearDef_10 g) (fun _ => rfl) fun d => .gen (.inl ⟨d, i, j, rfl⟩)

theorem complex_analytic_eq_lem_18 (i : Option (Fin g)) : Q (absDef_316 g M) (MatrixLinearNs1222 g M) 1 (val_iff_lem_8 M (CoreArithmeticNs1748 M 0 0) (MatrixLinearNs1124 i none)) :=
  complex_analytic_eq_lem_618 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM 0 0 (matrix_linear_iff_of_mvpoly_poly_lem_2 core_arithmetic_iff_lem_726 i none) (fun p => p) (fun _ => rfl) fun d => .gen (.inr ⟨d, i, rfl⟩)

attribute [local irreducible] val_iff_lem_8

theorem det_abs_eq_lem_14 (a) : Q (absDef_316 g M) (MatrixLinearNs1222 g M) (g + 1) (den M a) := by
  rcases a with k | _ | _
  · exact (complex_analytic_eq_lem_772 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM _ _ none none).mono (by omega)
  · exact (Q.det (d := 1) (A := fun p => of fun i j => val_iff_lem_8 M (CoreArithmeticNs1748 M (complexAnalyticDef_42 (some i)) 0) (MatrixLinearNs1124 (some j) none) (matrixLinearDef_10 g p)) fun i j =>
      complex_analytic_eq_lem_772 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM _ _ (some j) none).mono (by rw [Fintype.card_fin]; omega)
  · exact (complex_analytic_eq_lem_18 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM none).mono (by omega)

include sum_eq_lem_1098
theorem complex_analytic_eq_lem_68 (a) : Q (absDef_316 g M) (CoreArithmeticNs3954 g M) (6 * g + 3) fun p => complexAnalyticDef_138 M a p.1 := by
  have up : ∀ {d f}, Q (absDef_316 g M) (MatrixLinearNs1222 g M) d f → Q (absDef_316 g M) (CoreArithmeticNs3954 g M) d f := Q.le Set.subset_union_left
  have core_arithmetic_iff_lem_206 : ∀ a, Q (absDef_316 g M) (CoreArithmeticNs3954 g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a0 : ∀ c i, Q (absDef_316 g M) (CoreArithmeticNs3954 g M) 1 fun p => val_iff_lem_8 M (sumDef_210 M c) (MatrixLinearNs1124 i none) (matrixLinearDef_10 g p) := fun c i => up (.gen (.inl ⟨c, i, _, rfl⟩))
  have B : ∀ i j, Q (absDef_316 g M) (CoreArithmeticNs3954 g M) 2 fun p => complexAnalyticDef_78 M p.1 i j := fun i j =>
    ((up (complex_analytic_eq_lem_772 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM (complexAnalyticDef_42 (some i)) 0 (some j) none)).mul
      (core_arithmetic_iff_lem_206 (.inl ((some i, none), fun _ => ⟨0, hM.nat_deg_exists_lem_2⟩)))).congr fun p hp => by
        show _ = _ * (val_iff_lem_8 M (CoreArithmeticNs1748 M (complexAnalyticDef_42 (some i) + 0) 0) _ _)⁻¹
        rw [add_zero, complex_analytic_eq_lem_622, complex_analytic_eq_lem_622, complex_analytic_eq_lem_176, complex_analytic_eq_lem_314, ← div_eq_mul_inv, div_div_div_cancel_right₀ (absDef_12 sum_eq_lem_1098 hM hp.1), complexAnalyticDef_78, of_apply]
  have D : ∀ i j, Q (absDef_316 g M) (CoreArithmeticNs3954 g M) (Fintype.card (Fin g) * 2) fun p => ((complexAnalyticDef_78 M p.1).updateRow j (Pi.single i 1)).det :=
    fun i j => Q.det fun k l => by
      simp only [updateRow_apply]; split_ifs
      exacts [Q.c _ _, B k l]
  have A : ∀ i j, Q (absDef_316 g M) (CoreArithmeticNs3954 g M) (3 * g + 1) fun p => (complexAnalyticDef_78 M p.1)⁻¹ i j := fun i j =>
    ((((core_arithmetic_iff_lem_206 (.inr false)).mul (Q.sum_prod_mem_of_mvpoly_poly_lem univ (k := fun _ => 1) fun i => up (complex_analytic_eq_lem_772 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM (complexAnalyticDef_42 (some i)) 0 none none))).mul
      (D i j)).mono (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega)).congr fun p hp => by
      rw [det_eq_of_matrix_lem_104, (core_arithmetic_eq_lem_76 sum_eq_lem_1098 hM hp.1).2, mul_inv, mul_right_comm _⁻¹,
        inv_mul_cancel₀ (prod_ne_zero_iff.2 fun i _ => (core_arithmetic_eq_lem_76 sum_eq_lem_1098 hM hp.1).1 i), one_mul]
  rcases a with (c | ⟨c, i⟩ | k) | k | k <;> simp only [complexAnalyticDef_138, absDef_232, Sum.elim_inl, Sum.elim_inr]
  · exact ((a0 c none).mono (by omega)).congr fun p _ => by rw [complex_analytic_eq_lem_622, complex_analytic_eq_lem_176]
  · refine ((Q.core_arithmetic_prop_lem_8 univ fun j _ => (A j i).mul (a0 c (some j))).mono (by omega)).congr fun p hp => ?_
    simp only [complex_analytic_eq_lem_622, complex_analytic_eq_lem_314, ← mul_div_assoc, ← sum_div]
    rw [← (combinatorics_graph_eq_lem_1808 core_arithmetic_iff_lem_726 M c).core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 hp.1) _ _ (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726)]
    exact congrArg (sumDef_210 M c · p.1 / _) (funext fun u => by simp [complexAnalyticDef_140, vecMul, dotProduct, mul_comm])
  · exact ((core_arithmetic_iff_lem_206 (.inl k)).mono (by omega)).congr fun p _ => by simp only [den, complex_analytic_eq_lem_622, complex_analytic_eq_lem_176, inv_div]
  · exact (B _ _).mono (by omega)
  · refine ((Q.core_arithmetic_prop_lem_8 univ fun l _ => (Q.core_arithmetic_prop_lem_8 univ fun m _ => (A m k.1).mul
      (up (complex_analytic_eq_lem_772 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM 0 0 (some m) (some l)))).mul (A l k.2)).mono (by omega)).congr fun p _ => ?_
    simp only [complexAnalyticDef_2, complexAnalyticDef_6, Matrix.mul_apply, transpose_apply, of_apply, complex_analytic_eq_lem_622]
    rfl

theorem complex_analytic_eq_lem_836 (core_arithmetic_ne_zero_lem_612 : IsSumExistsPred62) (exp_norm_eq_lem_26 : CoreArithmeticNs780) (c i j) : Q (absDef_316 g M) (CoreArithmeticNs3954 g M) 8 (val_iff_lem_8 M (sumDef_210 M c) (MatrixLinearNs1124 i j)) := by
  have up : ∀ {d f}, Q (absDef_316 g M) (MatrixLinearNs1222 g M) d f → Q (absDef_316 g M) (CoreArithmeticNs3954 g M) d f := Q.le Set.subset_union_left
  have core_arithmetic_iff_lem_206 : ∀ a, Q (absDef_316 g M) (CoreArithmeticNs3954 g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a1 : ∀ c i, Q (absDef_316 g M) (CoreArithmeticNs3954 g M) 1 (val_iff_lem_8 M (sumDef_210 M c) (MatrixLinearNs1124 i none)) := fun c i => up (.gen (.inr ⟨c, i, rfl⟩))
  have a0 : ∀ c i j, Q (absDef_316 g M) (CoreArithmeticNs3954 g M) 1 fun p => val_iff_lem_8 M (sumDef_210 M c) (MatrixLinearNs1124 i j) (matrixLinearDef_10 g p) :=
    fun c i j => up (.gen (.inl ⟨c, i, j, rfl⟩))
  rcases j with _ | j
  · exact (a1 c i).mono (by omega)
  rcases i with _ | i
  · exact ((a1 c j).mono (by omega)).congr fun p _ => val_norm_lt_lem_2 (fun _ => mul_comm _ _) p
  have mvpoly_poly_eq_lem_1986 := fun k => up (complex_analytic_eq_lem_18 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM k)
  have H : ∀ c, Q (absDef_316 g M) (CoreArithmeticNs3954 g M) 5 fun p => val_iff_lem_8 M (sumDef_210 M c) (MatrixLinearNs1124 i j) p * val_iff_lem_8 M (CoreArithmeticNs1748 M 0 0) (MatrixLinearNs1124 none none) p -
      val_iff_lem_8 M (sumDef_210 M c) (MatrixLinearNs1124 i none) p * val_iff_lem_8 M (CoreArithmeticNs1748 M 0 0) (MatrixLinearNs1124 j none) p - val_iff_lem_8 M (sumDef_210 M c) (MatrixLinearNs1124 j none) p * val_iff_lem_8 M (CoreArithmeticNs1748 M 0 0) (MatrixLinearNs1124 i none) p +
      val_iff_lem_8 M (sumDef_210 M c) (MatrixLinearNs1124 none none) p * val_iff_lem_8 M (CoreArithmeticNs1748 M 0 0) (MatrixLinearNs1124 i j) p := fun c => by
    obtain ⟨z, hz⟩ := card_prod_ne_zero_lem core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 core_arithmetic_ne_zero_lem_612 hM c
    refine ((core_arithmetic_iff_lem_206 (.inl ((none, none), c))).mul (Q.core_arithmetic_prop_lem_8 univ fun d _ => (((a1 (d.2 0) none).mul (a1 (d.2 1) none)).matrix_det_eq_zero_lem_2 (z d)).mul
      (((((a0 (d.2 2) i j).mul (a0 (d.2 3) none none)).add ((a0 (d.2 2) i none).mul (a0 (d.2 3) j none))).add
        ((a0 (d.2 2) j none).mul (a0 (d.2 3) i none))).add ((a0 (d.2 2) none none).mul (a0 (d.2 3) i j))))).congr fun p hp => ?_
    have := sum_eq_lem_1112 (mvpoly_poly_ideal_eq_zero_lem_10 core_arithmetic_iff_lem_726 (complex_analytic_eq_lem_436 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 c) hp.1) (mvpoly_poly_ideal_eq_zero_lem_10 core_arithmetic_iff_lem_726 (complex_analytic_eq_lem_202 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 hM) hp.1)
      (fun d : (MatrixLinearNs1568 g M × MatrixLinearNs1568 g M × MatrixLinearNs1568 g M) × (Fin 4 → MatrixLinearNs1568 g M) => mvpoly_poly_ideal_eq_zero_lem_10 core_arithmetic_iff_lem_726 (complex_analytic_eq_lem_436 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 (d.2 2)) hp.1)
      (fun d => mvpoly_poly_ideal_eq_zero_lem_10 core_arithmetic_iff_lem_726 (complex_analytic_eq_lem_436 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 (d.2 3)) hp.1)
      (z := fun d => z d * (core_arithmetic_le_lem_90 (sumDef_210 M (d.2 0)) (MatrixLinearNs1124 none none) p * core_arithmetic_le_lem_90 (sumDef_210 M (d.2 1)) (MatrixLinearNs1124 none none) p))
      (K := CoreArithmeticNs1748 M 0 (fun i => c i) 1 p.1 * MatrixLinearNs2180 M p.1) (s := p.2)
      (fun t => by
        have := hz _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 hp.1) (p.2 + t) (p.2 - t)
        rw [show (1 / 2 : ℂ) • (p.2 + t + (p.2 - t)) = p.2 by module,
          show (1 / 2 : ℂ) • (p.2 + t - (p.2 - t)) = t by module] at this
        simp only [complex_analytic_eq_lem_38, ← mul_assoc] at this ⊢
        exact this) i j
    have n1 := absDef_12 sum_eq_lem_1098 hM hp.1
    have e := congrArg (· / MatrixLinearNs2180 M p.1 ^ 4) this
    simp only [sum_div, Prod.mk.eta] at e
    rw [eq_inv_mul_iff_mul_eq₀ (artin_galois_ne_zero_of_matrix_det_lem sum_eq_lem_1098 hM _ hp)]
    refine Eq.trans ?_ (e.trans (sum_congr rfl fun d _ => ?_))
    · show val_iff_lem_8 M (CoreArithmeticNs1748 M (0 + 0) _) _ _ * _ = _
      rw [add_zero, complex_analytic_eq_lem_622, congrArg (CoreArithmeticNs1748 M 0 _ · p.1) complex_analytic_eq_lem_176]
      simp only [val_iff_lem_8]; field_simp
    · simp only [val_iff_lem_8, show matrixLinearDef_10 g p = (p.1, 0) from rfl]; ring
  obtain ⟨z, hz⟩ := sum_mem_lem_1634 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM 0 0
  have polynomial_rings_eq_lem_4406 : Q (absDef_316 g M) (CoreArithmeticNs3954 g M) 6 (val_iff_lem_8 M (CoreArithmeticNs1748 M 0 0) (MatrixLinearNs1124 i j)) := ((core_arithmetic_iff_lem_206 (.inr true)).mul
    (((Q.core_arithmetic_prop_lem_8 univ fun d _ => (H d).matrix_det_eq_zero_lem_2 (z d)).matrix_det_eq_zero_lem_2 (1 / 2)).add (((mvpoly_poly_eq_lem_1986 i).mul (mvpoly_poly_eq_lem_1986 j)).mono (by omega)))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (artin_galois_ne_zero_of_matrix_det_lem sum_eq_lem_1098 hM _ hp), den]
      simp only [mul_add (z _), mul_sub (z _), ← mul_assoc (z _), sum_add_distrib, sum_sub_distrib, ← sum_mul,
        ← hz _ (matrix_linear_iff_of_mvpoly_poly_lem_2 core_arithmetic_iff_lem_726 _ _) p hp.1]
      ring
  exact ((core_arithmetic_iff_lem_206 (.inr true)).mul (((((H c).mono (by omega)).add (((a1 c i).mul (mvpoly_poly_eq_lem_1986 j)).mono (by omega))).add
    (((a1 c j).mul (mvpoly_poly_eq_lem_1986 i)).mono (by omega))).core_arithmetic_prop_lem_12 ((a1 c none).mul polynomial_rings_eq_lem_4406))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (artin_galois_ne_zero_of_matrix_det_lem sum_eq_lem_1098 hM _ hp), den]; ring

theorem tac_step_34 (core_arithmetic_ne_zero_lem_612 : IsSumExistsPred62) (core_arithmetic_eq_lem_10912 : CoreArithmeticNs3114) (exp_norm_eq_lem_26 : CoreArithmeticNs780) (ξ : complexAnalyticDef_90 g × MatrixLinearNs774 g) (hb : 100 * (6 * g + 3) ≤ b)
    (h3 : ξ.1 = 0 ∨ ∀ c i k l, Q (absDef_316 g M) (CoreArithmeticNs3954 g M) b fun p => val_iff_lem_8 M (sumDef_210 M c) (fun u => MatrixLinearNs1124 i none u * u k * u l) p) :
    ∀ f ∈ CoreArithmeticNs3954 g M, AnalyticOnNhd ℂ f (absDef_316 g M) ∧ Q (absDef_316 g M) (CoreArithmeticNs3954 g M) (g + 4 + b) fun p => fderiv ℂ f p ξ := by
  have u4 : ∀ c i j k l F, (∀ u, F u = mvpolyPolySumDef_62 i u * mvpolyPolySumDef_62 j u * mvpolyPolySumDef_62 k u * mvpolyPolySumDef_62 l u) →
      Q (absDef_316 g M) (CoreArithmeticNs3954 g M) b fun p => val_iff_lem_8 M (sumDef_210 M c) F (matrixLinearDef_10 g p) := fun c i j k l F e => by
    obtain ⟨P, p1, p2⟩ := core_arithmetic_eq_lem_10912 g M hM c i j k l
    exact ((Q.eval (complex_analytic_eq_lem_68 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 hM) p1).mono hb).congr fun p hp => by rw [complex_analytic_eq_lem_622, funext e]; exact p2 _ hp.1
  have d0 : Q (absDef_316 g M) (CoreArithmeticNs3954 g M) b fun p => fderiv ℂ (core_arithmetic_le_lem_90 (CoreArithmeticNs1748 M 0 0) 1) (matrixLinearDef_10 g p) (matrixLinearDef_10 g ξ) / MatrixLinearNs2180 M p.1 :=
    core_arithmetic_eq_lem_23704 core_arithmetic_iff_lem_726 (complex_analytic_eq_lem_202 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 hM) (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) (matrixLinearDef_10 g) (fun _ => rfl) _
      (fun k => complex_analytic_eq_lem_618 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM 0 0 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 k)) (matrixLinearDef_10 g) (fun _ => rfl) fun d =>
        u4 d none k none none _ fun u => by simp [mvpolyPolySumDef_62])
      (.inr fun k l => complex_analytic_eq_lem_618 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM 0 0 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 k)) (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 l)) (matrixLinearDef_10 g) (fun _ => rfl)
        fun d => u4 d none k l none _ fun u => by simp [mvpolyPolySumDef_62])
  have matrixLinearDef_936 : ∀ f ∈ MatrixLinearNs1222 g M, AnalyticOnNhd ℂ f (absDef_316 g M) ∧ Q (absDef_316 g M) (CoreArithmeticNs3954 g M) (1 + b) fun p => fderiv ℂ f p ξ := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    · have d := fun p => deriv_eq_lem_784 core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM exp_norm_eq_lem_26 (complex_analytic_eq_lem_436 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 c) (matrix_linear_iff_of_mvpoly_poly_lem_2 core_arithmetic_iff_lem_726 i j) (matrixLinearDef_10 g) (fun _ => rfl) (p := p)
      exact ⟨fun p hp => (d p hp).1, (((core_arithmetic_eq_lem_23704 core_arithmetic_iff_lem_726 (complex_analytic_eq_lem_436 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 c) (matrix_linear_iff_of_mvpoly_poly_lem_2 core_arithmetic_iff_lem_726 i j) (matrixLinearDef_10 g) (fun _ => rfl) (matrixLinearDef_10 g ξ) (fun k =>
        u4 c i j k none _ fun u => (mul_one _).symm) (.inr fun k l => u4 c i j k l _ fun u => rfl)).mono
          (by omega)).core_arithmetic_prop_lem_12 ((Q.gen (.inl (.inl ⟨c, i, j, rfl⟩))).mul d0)).congr fun p hp => (d p hp).2 ξ⟩
    · have d := fun p => deriv_eq_lem_784 core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM exp_norm_eq_lem_26 (complex_analytic_eq_lem_436 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 c) (matrix_linear_iff_of_mvpoly_poly_lem_2 core_arithmetic_iff_lem_726 i none) (.id ℂ _) (fun _ => rfl) (p := p)
      simp only [ContinuousLinearMap.id_apply] at d
      exact ⟨fun p hp => (d p hp).1, (((core_arithmetic_eq_lem_23704 core_arithmetic_iff_lem_726 (complex_analytic_eq_lem_436 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 c) (matrix_linear_iff_of_mvpoly_poly_lem_2 core_arithmetic_iff_lem_726 i none) (fun p => p) (fun _ => rfl) ξ (fun k =>
        ((complex_analytic_eq_lem_836 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 hM core_arithmetic_ne_zero_lem_612 exp_norm_eq_lem_26 c i k).mono (by omega)).congr fun p _ => val_norm_lt_lem_2 (fun u => by simp [MatrixLinearNs1124, mvpolyPolySumDef_62]) p)
          (h3.imp id fun h => h c i)).mono (by omega)).core_arithmetic_prop_lem_12 ((Q.gen (.inl (.inr ⟨c, i, rfl⟩))).mul d0)).congr
            fun p hp => (d p hp).2 ξ⟩
  rintro f (h | ⟨a, rfl⟩)
  · exact (matrixLinearDef_936 f h).imp id fun h => h.mono (by omega)
  · exact (Q.core_arithmetic_eq_lem_90 (Q.deriv_sum_eq_of_coeff_lem (complex_analytic_exists_lem_76 core_arithmetic_iff_lem_726 hM exp_norm_eq_lem_26) Set.subset_union_left ξ matrixLinearDef_936 (det_abs_eq_lem_14 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM a)) (fun _ => artin_galois_ne_zero_of_matrix_det_lem sum_eq_lem_1098 hM a)
      (.inr ⟨a, rfl⟩)).imp id fun h => h.mono (by omega)

theorem analytic_deriv_mem_lem_2 (core_arithmetic_ne_zero_lem_612 : IsSumExistsPred62) (core_arithmetic_eq_lem_10912 : CoreArithmeticNs3114) (exp_norm_eq_lem_26 : CoreArithmeticNs780) (ξ : complexAnalyticDef_90 g × MatrixLinearNs774 g) : ∀ f ∈ CoreArithmeticNs3954 g M, AnalyticOnNhd ℂ f (absDef_316 g M) ∧
    Q (absDef_316 g M) (CoreArithmeticNs3954 g M) (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) fun p => fderiv ℂ f p ξ := by
  refine tac_step_34 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 hM core_arithmetic_ne_zero_lem_612 core_arithmetic_eq_lem_10912 exp_norm_eq_lem_26 ξ (by omega) (.inr fun c i k l => (Q.deriv_sum_eq_of_coeff_lem (complex_analytic_exists_lem_76 core_arithmetic_iff_lem_726 hM exp_norm_eq_lem_26) subset_rfl _
    (tac_step_34 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 hM core_arithmetic_ne_zero_lem_612 core_arithmetic_eq_lem_10912 exp_norm_eq_lem_26 (0, (1 : ℂ) • Pi.single l 1) le_rfl (.inl rfl))
      (complex_analytic_eq_lem_836 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 hM core_arithmetic_ne_zero_lem_612 exp_norm_eq_lem_26 c i k)).2.congr fun p hp => ?_)
  have d := (deriv_eq_lem_784 core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM exp_norm_eq_lem_26 (complex_analytic_eq_lem_436 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 c) (matrix_linear_iff_of_mvpoly_poly_lem_2 core_arithmetic_iff_lem_726 i k) (.id ℂ _) (fun _ => rfl) hp).2 (0, (1 : ℂ) • Pi.single l 1)
  simp only [ContinuousLinearMap.id_apply] at d
  rw [show matrixLinearDef_10 g (0, (1 : ℂ) • Pi.single l 1) = 0 from rfl, map_zero, zero_div, mul_zero, sub_zero,
    deriv_eq_lem_468 core_arithmetic_iff_lem_726 (complex_analytic_eq_lem_436 core_arithmetic_iff_lem_726 exp_norm_eq_lem_26 c) (matrix_linear_iff_of_mvpoly_poly_lem_2 core_arithmetic_iff_lem_726 i k) hp.1, one_mul, ← val_iff_lem_8] at d
  exact (val_norm_lt_lem_2 (fun u => by simp [MatrixLinearNs1124, mvpolyPolySumDef_62]) p).trans d.symm
end

theorem complex_analytic_subset_lem (core_arithmetic_iff_lem_726 : IsConvexLtPred) (matrix_linear_mem_lem_244 : IsSumExistsPred40) (core_arithmetic_ne_zero_lem_612 : IsSumExistsPred62) (sum_eq_lem_1098 : IsDetNeZeroPred8) (core_arithmetic_eq_lem_10912 : CoreArithmeticNs3114) (exp_norm_eq_lem_26 : CoreArithmeticNs780) : C.ComplexAnalyticNs182 := fun g M hM => by
  have s0 : MatrixLinearNs1222 g M ⊆ Set.range (log_sum_prod_exists_lem M) := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    exacts [⟨.inl (c, i, j), funext fun p => prod_lt_lem_4 (c, i, j) (matrixLinearDef_10 g p)⟩, ⟨.inr (c, i, none), funext (prod_lt_lem_4 (c, i, none))⟩]
  have hb : 4096 * (g + 1) ≤ M := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (12 + g) ≤ absDef_436 2 (g + 8) := Nat.pow_le_pow_right two_pos (by show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (core_arithmetic_le_lem_1846 (show 2 ≤ 3 by norm_num) (g + 8)).trans hM.1
    rw [pow_add] at h2
    omega
  have hb' : 8 + (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) ≤ M := by linarith
  refine ⟨_, inferInstance, den M, by simp [sq, two_mul], fun a => ⟨((det_abs_eq_lem_14 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM a).le s0).witt_subspace_eq_of_mvpoly_poly_lem, fun _ => artin_galois_ne_zero_of_matrix_det_lem sum_eq_lem_1098 hM a⟩,
    fun a => ?_⟩
  have q : Q (absDef_316 g M) (CoreArithmeticNs3954 g M) 8 (Sum.elim (log_sum_prod_exists_lem M) (fun a p => (den M a p)⁻¹) a) := by
    rcases a with (a | a) | a
    · exact ((Q.gen (.inl (.inl ⟨a.1, a.2.1, a.2.2, rfl⟩))).mono (by omega)).congr fun p _ => prod_lt_lem_4 a (matrixLinearDef_10 g p)
    · exact (complex_analytic_eq_lem_836 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 hM core_arithmetic_ne_zero_lem_612 exp_norm_eq_lem_26 _ _ _).congr fun p _ => prod_lt_lem_4 a p
    · exact (Q.gen (.inr ⟨a, rfl⟩)).mono (by omega)
  have k := fun ξ => Q.deriv_sum_eq_of_coeff_lem (complex_analytic_exists_lem_76 core_arithmetic_iff_lem_726 hM exp_norm_eq_lem_26) subset_rfl ξ (analytic_deriv_mem_lem_2 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 hM core_arithmetic_ne_zero_lem_612 core_arithmetic_eq_lem_10912 exp_norm_eq_lem_26 ξ) q
  refine ⟨(k 0).1, fun ξ => (((k ξ).2.mono hb').le ?_).witt_subspace_eq_of_mvpoly_poly_lem⟩
  rintro f (h | ⟨a, rfl⟩)
  · obtain ⟨a, rfl⟩ := s0 h
    exact ⟨.inl a, rfl⟩
  · exact ⟨.inr a, rfl⟩

end ArtinGaloisNs298.C.ComplexAnalyticNs182
