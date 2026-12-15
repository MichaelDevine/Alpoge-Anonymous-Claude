import Proofs.MatrixLinear.PolynomialRingsNs8MatrixLinearExists
import Proofs.LinearRecurrence.PolynomialRingsNs8LinearRecurrence108
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticExists

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.PolynomialRingsNs8
open Matrix Complex PureShimura PureShimura.L MixedShimura.S Set Filter Topology
open OptimalSubvarieties (complexAnalyticDef_42 matrixMatrixDef_14)
section
variable {ι κ κ' h_step_hyp_61990 : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {M M' : ι → Matrix κ κ' ℂ} {v v' : ι → κ → ℂ}
def MatrixLinearNs1060 (𝓡 : Subalgebra ℂ (ι → ℂ)) (M : ι → Matrix κ κ' ℂ) : Prop := ∀ i j, (fun x => M x i j) ∈ 𝓡
def MatrixLinearNs838 (𝓡 : Subalgebra ℂ (ι → ℂ)) (v : ι → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
theorem IsAbelianHeightsLePred24 (z : ℂ) : (fun _ => z) ∈ 𝓡 := 𝓡.algebraMap_mem z
theorem artin_galois_lt_of_sum_lem {s : Finset κ} {f : κ → ι → ℂ} (h : ∀ i, f i ∈ 𝓡) : (fun x => ∑ i ∈ s, f i x) ∈ 𝓡 := Finset.sum_fn s f ▸ sum_mem fun i _ => h i
theorem MatrixLinearNs1060.c (A : Matrix κ κ' ℂ) : MatrixLinearNs1060 𝓡 fun _ => A := fun _ _ => IsAbelianHeightsLePred24 _
theorem MatrixLinearNs838.c (A : κ → ℂ) : MatrixLinearNs838 𝓡 fun _ => A := fun _ => IsAbelianHeightsLePred24 _
theorem MatrixLinearNs1060.mvpoly_poly_eq_lem_4 (h : MatrixLinearNs1060 𝓡 M) : MatrixLinearNs1060 𝓡 fun x => (M x)ᵀ := fun i j => h j i
theorem MatrixLinearNs1060.add (h : MatrixLinearNs1060 𝓡 M) (h' : MatrixLinearNs1060 𝓡 M') : MatrixLinearNs1060 𝓡 fun x => M x + M' x := fun i j => add_mem (h i j) (h' i j)
theorem MatrixLinearNs1060.matrix_linear_le_lem_2338 (h : MatrixLinearNs1060 𝓡 M) (c : ℂ) : MatrixLinearNs1060 𝓡 fun x => c • M x := fun i j => mul_mem (IsAbelianHeightsLePred24 c) (h i j)
theorem MatrixLinearNs838.add (h : MatrixLinearNs838 𝓡 v) (h' : MatrixLinearNs838 𝓡 v') : MatrixLinearNs838 𝓡 fun x => v x + v' x := fun i => add_mem (h i) (h' i)
theorem MatrixLinearNs838.core_arithmetic_prop_lem_12 (h : MatrixLinearNs838 𝓡 v) (h' : MatrixLinearNs838 𝓡 v') : MatrixLinearNs838 𝓡 fun x => v x - v' x := fun i => sub_mem (h i) (h' i)
theorem MatrixLinearNs838.matrix_linear_le_lem_2338 (h : MatrixLinearNs838 𝓡 v) (c : ℂ) : MatrixLinearNs838 𝓡 fun x => c • v x := fun i => mul_mem (IsAbelianHeightsLePred24 c) (h i)
theorem MatrixLinearNs838.ad {n : ℕ} (L : MatrixMatrixSumStruct n) {v : ι → IsPolynomialRingsEqPred490 n ℂ} (h : MatrixLinearNs838 𝓡 v) : MatrixLinearNs1060 𝓡 fun x => ad L ℂ (v x) := fun i j => by
  simp only [PureShimura.ad, Matrix.sum_apply]; exact artin_galois_lt_of_sum_lem fun l => mul_mem (h l) (IsAbelianHeightsLePred24 _)
variable [Fintype κ']
theorem MatrixLinearNs1060.mul {N : ι → Matrix κ' h_step_hyp_61990 ℂ} (h : MatrixLinearNs1060 𝓡 M) (h' : MatrixLinearNs1060 𝓡 N) : MatrixLinearNs1060 𝓡 fun x => M x * N x := fun i j => artin_galois_lt_of_sum_lem fun l => mul_mem (h i l) (h' l j)
theorem MatrixLinearNs1060.matrix_linear_eq_lem_120 {u : ι → κ' → ℂ} (h : MatrixLinearNs1060 𝓡 M) (h' : MatrixLinearNs838 𝓡 u) : MatrixLinearNs838 𝓡 fun x => M x *ᵥ u x := fun i => artin_galois_lt_of_sum_lem fun l => mul_mem (h i l) (h' l)
variable [DecidableEq κ'] {N : ι → Matrix κ' κ' ℂ}
theorem MatrixLinearNs1060.det (h : MatrixLinearNs1060 𝓡 N) : (fun x => (N x).det) ∈ 𝓡 := by
  simp only [det_apply']
  exact artin_galois_lt_of_sum_lem fun σ => mul_mem (IsAbelianHeightsLePred24 _) (Finset.prod_fn Finset.univ (fun i x => N x (σ i) i) ▸ prod_mem fun i _ => h _ i)
theorem MatrixLinearNs1060.core_arithmetic_eq_lem_90 (h : MatrixLinearNs1060 𝓡 N) (d : (fun x => (N x).det⁻¹) ∈ 𝓡) : MatrixLinearNs1060 𝓡 fun x => (N x)⁻¹ := fun i j => by
  have : MatrixLinearNs1060 𝓡 fun x => (N x).updateRow j (Pi.single i 1) := fun p q => by
    simp only [updateRow_apply]
    split_ifs
    exacts [IsAbelianHeightsLePred24 _, h p q]
  rw [show (fun x => (N x)⁻¹ i j) = fun x => (N x).det⁻¹ * ((N x).updateRow j (Pi.single i 1)).det from funext fun x => by
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]]
  exact mul_mem d this.det
def matrix_linear_eq_lem_6810 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
def logSuppCoeffDef (S : Set ι) (t : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k}
  algebraMap_mem' z := ⟨‖z‖, 0, norm_nonneg _, fun _ _ => by simp⟩
  mul_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C * C', k + k', mul_nonneg p p', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C + C', k + k', add_nonneg p p', fun y u => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k.le_add_right k')) p))
      ((h' y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k'.le_add_left k)) p')))⟩
theorem prime_eq_zero_lem_12 {S : Set ι} {t : ι → ℝ} {f : ι → ℂ} (C : ℝ) (k : ℕ) (p : 0 ≤ C) (h : ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k) : f ∈ logSuppCoeffDef S t :=
  ⟨C, k, p, h⟩
theorem matrix_linear_mem_of_norm_lem {S : Set ι} {t : ι → ℝ} {f f' : ι → ℂ} (h : f' ∈ logSuppCoeffDef S t) (u : ∀ x ∈ S, ‖f x‖ ≤ ‖f' x‖) : f ∈ logSuppCoeffDef S t :=
  let ⟨C, k, p, q⟩ := h; ⟨C, k, p, fun x v => (u x v).trans (q x v)⟩
theorem norm_mem_lem_16 {S : Set ι} {t : ι → ℝ} {u : ι → κ' → ℂ} (h : MatrixLinearNs838 (logSuppCoeffDef S t) u) (C : ℝ) (N : ℕ) :
    (fun x => ((C * (1 + ‖u x‖) ^ N : ℝ) : ℂ)) ∈ logSuppCoeffDef S t := by
  push_cast
  refine mul_mem (IsAbelianHeightsLePred24 _) (pow_mem (add_mem (IsAbelianHeightsLePred24 _) (matrix_linear_mem_of_norm_lem (artin_galois_lt_of_sum_lem (s := Finset.univ) fun i => matrix_linear_mem_of_norm_lem (f := fun x => (‖u x i‖ : ℂ)) (h i)
    fun _ _ => by simp) fun x _ => ?_)) N)
  rw [← ofReal_sum, norm_real, norm_real, norm_norm]
  exact ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum (f := fun i => ‖u x i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_abs_self _)
end
variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ μ' x y s : IsPolynomialRingsEqPred490 n ℂ} {J : IsPolynomialRingsEqPred490 n ℝ} {a b : CoreArithmeticNs1920 n ℝ} {B B' B₁ : MatrixLinearNs718 D μ₀} {χ : IsPolynomialRingsEqPred490 n ℚ}
  {A : Matrix (Fin n) (Fin (matrixLinearDef_510 D μ₀)) ℂ}
theorem computable_abs_exists_lem {m : ℕ} {N : CoreArithmeticNs1920 n ℂ} {F : Matrix (Fin n) (Fin m) ℂ} (h : N * F = 0) (r : F.rank = n - N.rank) (u : N *ᵥ x = 0) : ∃ c, F *ᵥ c = x := by
  have := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact (Submodule.eq_of_le_of_finrank_eq (S₁ := F.mulVecLin.range) (S₂ := N.mulVecLin.ker) (by
    rintro _ ⟨c, rfl⟩; exact (mulVec_mulVec c N F).trans (by rw [h, zero_mulVec])) (r.trans (by rw [rank]; omega))).ge u
theorem artin_galois_eq_lem_9262 (h : IsFrame D μ₀ μ B) : (ad D.L ℂ μ + 1)ᵀ * of B = 0 := by
  rw [transpose_add, transpose_one, Matrix.add_mul, h.2.1, Matrix.one_mul, neg_add_cancel]
theorem abs_mem_of_submodule_matrix_lem_4 (matrix_linear_mem_lem_714 : IsSubmoduleExistsPred64) (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : matrix_linear_prop_of_mvpoly_poly_lem_2 D μ = matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ∧ matrixLinearDef_510 D μ = matrixLinearDef_510 D μ₀ := by
  have k : ∀ μ₀ μ, μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ → matrixLinearDef_510 D μ₀ ≤ matrixLinearDef_510 D μ := fun μ₀ μ u => by
    obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := matrix_linear_mem_lem_714 n D μ₀ (connectedComponentIn_nonempty_iff.1 ⟨μ, u⟩)
    obtain ⟨w, v, rfl⟩ := c.surjOn u
    have := rank_add_rank_le_card_of_mul_eq_zero (artin_galois_eq_lem_9262 (f w v))
    rw [(f w v).2.2, rank_transpose, Fintype.card_fin] at this
    exact Nat.le_sub_of_add_le' this
  have e : matrix_linear_prop_of_mvpoly_poly_lem_2 D μ = matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := (connectedComponentIn_eq h).symm
  exact ⟨e, le_antisymm (k _ _ (e ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨μ, h⟩))) (k _ _ h)⟩
theorem artinGaloisDef_132 (matrix_linear_mem_lem_714 : IsSubmoduleExistsPred64) (aut : IsArtinGaloisExistsPred448) (h : μ₀ ∈ matrix_linear_nonempty_lem_12 D) : CoreArithmeticNs2664 D μ₀ := by
  obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := matrix_linear_mem_lem_714 n D μ₀ h
  refine ⟨(aut n D μ₀ h).1, fun μ u => ((aut n D μ₀ h).2.1 μ u).1, fun μ u => (c.surjOn u).elim fun w v => ⟨_, v.2 ▸ f w v.1⟩,
    fun μ B B' u u' => ?_⟩
  choose g e using fun j => computable_abs_exists_lem (x := fun i => B' i j) (artin_galois_eq_lem_9262 u) (by rw [u.2.2, rank_transpose, ← (abs_mem_of_submodule_matrix_lem_4 matrix_linear_mem_lem_714 u.1).2, matrixLinearDef_510])
    (funext fun i => congrFun₂ (artin_galois_eq_lem_9262 u') i j)
  have e' : of B' = of B * of fun i j => g j i := Matrix.ext fun i j => (congrFun (e j) i).symm
  refine ⟨_, ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (S := (of fun i j => g j i).mulVecLin.range) (le_antisymm (Submodule.finrank_le _) ?_))))).ne_zero, e'⟩
  rw [Module.finrank_fin_fun]
  exact u'.2.2.ge.trans (e' ▸ rank_mul_le_right _ _)
theorem artin_galois_prop_of_prime_lem_46 (matrix_linear_mem_lem_714 : IsSubmoduleExistsPred64) (aut : IsArtinGaloisExistsPred448) : IsCoreArithmeticIffPred68 := fun _ _ _ h _ W A => (artinGaloisDef_132 matrix_linear_mem_lem_714 aut h).artin_galois_prop_of_prime_lem_46 A W
theorem abelian_heights_eq_lem_2914 (h : ConvexMeasureNs26 D J) (x) : ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x = ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x := by
  rw [← matrix_linear_exists_lem_22 (D := D) x]
  simp only [mulVec_add, linear_recurrence_mem_lem_90 h (matrix_abs_lt_lem_2 x), (linear_recurrence_mem_lem_14 h (prod_eq_lem_6 x)).1.2, linear_recurrence_mem_lem_152 h (log_sum_prod_exists_lem x), mulVec_neg, neg_neg]
theorem AbelianHeightsNs136 (h : ConvexMeasureNs26 D J) (u : ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x = -x) (v : ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ y = -y) : ad D.L ℂ x *ᵥ y = 0 := by
  have e : ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ ad D.L ℂ x *ᵥ y = (-2 : ℂ) • ad D.L ℂ x *ᵥ y := by rw [matrix_linear_eq_lem_128, u, v, matrix_linear_eq_lem_11984, neg_mulVec, mulVec_neg]; module
  have := abelian_heights_eq_lem_2914 h (ad D.L ℂ x *ᵥ y)
  simp only [e, mulVec_smul] at this
  linear_combination (norm := module) -(6 : ℂ)⁻¹ • this
theorem norm_exists_lem_22 (h : ConvexMeasureNs26 D J) (u : s ∈ G D ℂ 2) : nu_2 D s *ᵥ linearRecurrenceDef_108 D J = linearRecurrenceDef_108 D J + s := by rw [nu_2, add_mulVec, one_mulVec, matrix_eq_lem_1910, linear_recurrence_mem_lem_152 h u, neg_neg]
theorem convexMeasureDef_116 {χ : IsPolynomialRingsEqPred490 n ℝ} (P : MatrixLinearNs2040 D J χ) : ∃ c : ℝ, 0 < c ∧ ∀ x, LinearRecurrenceNs162 D J x → c * ‖x‖ ^ 2 ≤ -IsDiffOnDiffNormMemPred D χ x := by
  refine (((isCompact_sphere (0 : IsPolynomialRingsEqPred490 n ℂ) 1).inter_right (t := {x | LinearRecurrenceNs162 D J x}) ((G D ℂ 1).closed_of_finiteDimensional.inter
    (isClosed_eq (by fun_prop) (by fun_prop)))).exists_forall_le' (f := fun x => -IsDiffOnDiffNormMemPred D χ x) (Continuous.continuousOn (by
      unfold IsDiffOnDiffNormMemPred ad; fun_prop)) fun x u => neg_pos.2 (lt_of_not_ge fun v => by simpa [u.2.mvpoly_poly_eq_lem_14 P v] using u.1)).imp fun c q => ⟨q.1, fun x u => ?_⟩
  by_cases z : x = 0
  · simp [z, IsDiffOnDiffNormMemPred]
  have p := norm_pos_iff.2 z
  have := q.2 (((‖x‖ : ℂ))⁻¹ • x) ⟨by simp [norm_smul, p.ne'], Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rwa [norm_eq_zero_lem_14, norm_inv, norm_real, norm_norm, inv_pow, ← mul_neg, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at this
structure MatrixLinearNs1932 (J : IsPolynomialRingsEqPred490 n ℝ) (A : Matrix (Fin n) (Fin (matrixLinearDef_510 D μ₀)) ℂ) (B₁ : MatrixLinearNs718 D μ₀) : Prop extends CoreArithmeticNs2664 D μ₀ where
  pu : ConvexMeasureNs26 D J
  fr : IsFrame D μ₀ (linearRecurrenceDef_108 D J) B₁
  hA : ∀ c, ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ A *ᵥ c = -(A *ᵥ c)
  one : ∀ c, (of B₁)ᵀ *ᵥ A *ᵥ c = c
  artin_galois_eq_of_matrix_lem : ∀ x, ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x = -x → ∃ c, A *ᵥ c = x
  tr : ∀ B ∈ mvpolyPolyDef_48 D μ₀, ((of B)ᵀ * A).det ≠ 0
  pt : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∃ J' ∈ LinearRecurrenceNatNs8 D J, CoreArithmeticNs20 D ℂ *ᵥ μ = linearRecurrenceDef_108 D J'
  size : ∃ (C : ℝ) (N : ℕ), ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖matrixMatrixDef_14 a *ᵥ linearRecurrenceDef_108 D J‖) ^ N
def mvpolyPolyDef_574 (J : IsPolynomialRingsEqPred490 n ℝ) (A : Matrix (Fin n) (Fin (matrixLinearDef_510 D μ₀)) ℂ) (B : MatrixLinearNs718 D μ₀) : IsPolynomialRingsEqPred490 (matrixLinearDef_510 D μ₀) ℂ := ((of B)ᵀ * A)⁻¹ *ᵥ (of B)ᵀ *ᵥ linearRecurrenceDef_108 D J
def matrixDetMatrixDef_20 (A : Matrix (Fin n) (Fin (matrixLinearDef_510 D μ₀)) ℂ) (B : MatrixLinearNs718 D μ₀) : ℂ := ((of B)ᵀ * A).det⁻¹
def ex (J : IsPolynomialRingsEqPred490 n ℝ) (A : Matrix (Fin n) (Fin (matrixLinearDef_510 D μ₀)) ℂ) (χ : IsPolynomialRingsEqPred490 n ℚ) (B : MatrixLinearNs718 D μ₀) : ℂ := complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ BinaryPolynomial D ℂ *ᵥ A *ᵥ mvpolyPolyDef_574 J A B)
theorem matrix_linear_eq_lem_13316 (h : CoreArithmeticNs1920 n ℂ) : (of (matrix_linear_eq_lem_120 h B))ᵀ = (of B)ᵀ * h := (transpose_mul hᵀ (of B)).trans (by rw [transpose_transpose])
theorem matrix_linear_mem_lem_1648 (g) : (of (coreArithmeticDef_2634 B g))ᵀ = gᵀ * (of B)ᵀ := transpose_mul (of B) g
theorem matrix_linear_eq_lem_5268 {ι : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {β : ι → MatrixLinearNs718 D μ₀} (h : MatrixLinearNs1060 𝓡 fun x => of (β x)) (d : (fun x => matrixDetMatrixDef_20 A (β x)) ∈ 𝓡) :
    MatrixLinearNs838 𝓡 fun x => mvpolyPolyDef_574 J A (β x) := ((h.mvpoly_poly_eq_lem_4.mul (.c A)).core_arithmetic_eq_lem_90 d).matrix_linear_eq_lem_120 (h.mvpoly_poly_eq_lem_4.matrix_linear_eq_lem_120 (.c _))
variable (K : MatrixLinearNs1932 J A B₁)
include K
theorem MatrixLinearNs1932.matrix_linear_iff_lem_318 (m : B ∈ mvpolyPolyDef_48 D μ₀) {c} : mvpolyPolyDef_574 J A B = c ↔ (of B)ᵀ *ᵥ A *ᵥ c = (of B)ᵀ *ᵥ linearRecurrenceDef_108 D J :=
  ⟨fun e => by rw [← e, mvpolyPolyDef_574, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (K.tr B m).isUnit, one_mulVec], fun e => by
    rw [mvpolyPolyDef_574, ← e, mulVec_mulVec c, mulVec_mulVec, nonsing_inv_mul _ (K.tr B m).isUnit, one_mulVec]⟩
theorem MatrixLinearNs1932.coreArithmeticDef_394 (u : s ∈ G D ℂ 2) : nu_2 D s * A = A := matrix_eq_lem_776 fun c => by
  rw [← mulVec_mulVec, nu_2, add_mulVec, one_mulVec, matrix_eq_lem_1910, linear_recurrence_eq_zero_lem_36 K.pu (K.hA c) u, neg_zero, add_zero]
theorem MatrixLinearNs1932.matrix_linear_eq_of_det_lem_40 (m : B ∈ mvpolyPolyDef_48 D μ₀) {g} (d : g.det ≠ 0) : mvpolyPolyDef_574 J A (coreArithmeticDef_2634 B g) = mvpolyPolyDef_574 J A B := by
  obtain ⟨μ, u⟩ := m
  rw [K.matrix_linear_iff_lem_318 ⟨μ, matrix_det_exists_lem_30 d u⟩, matrix_linear_mem_lem_1648, ← mulVec_mulVec, ← mulVec_mulVec, (K.matrix_linear_iff_lem_318 ⟨μ, u⟩).1 rfl]
theorem MatrixLinearNs1932.matrix_linear_eq_lem_496 (m : B ∈ mvpolyPolyDef_48 D μ₀) (u : s ∈ G D ℂ 2) : A *ᵥ mvpolyPolyDef_574 J A (matrix_linear_eq_lem_120 (nu_2 D s) B) = A *ᵥ mvpolyPolyDef_574 J A B + s := by
  obtain ⟨σ, rfl⟩ := K.artin_galois_eq_of_matrix_lem s (linear_recurrence_mem_lem_152 K.pu u)
  rw [← mulVec_add, (K.matrix_linear_iff_lem_318 (m.elim fun _ v => ⟨_, K.matrix_linear_mem_lem_1902 u v⟩) (c := mvpolyPolyDef_574 J A B + σ)).2]
  rw [matrix_linear_eq_lem_13316, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ _ A, K.coreArithmeticDef_394 u, norm_exists_lem_22 K.pu u, mulVec_add, mulVec_add, mulVec_add, (K.matrix_linear_iff_lem_318 m).1 rfl]
theorem MatrixLinearNs1932.matrix_linear_eq_lem_6810 (m : B ∈ mvpolyPolyDef_48 D μ₀) : matrixDetMatrixDef_20 A ∈ matrix_linear_eq_lem_6810 B ∧ MatrixLinearNs838 (matrix_linear_eq_lem_6810 B) (mvpolyPolyDef_574 J A) :=
  have h : MatrixLinearNs1060 (PolynomialRingsNs8.matrix_linear_eq_lem_6810 B) fun x => of x := matrix_linear_eq_lem_4970 B
  have d : matrixDetMatrixDef_20 A ∈ PolynomialRingsNs8.matrix_linear_eq_lem_6810 B := AnalyticAt.inv (h.mvpoly_poly_eq_lem_4.mul (.c A)).det (K.tr B m)
  ⟨d, matrix_linear_eq_lem_5268 h d⟩
theorem MatrixLinearNs1932.matrix_det_eq_lem_302 : CoreArithmeticStepNs2 D μ₀ 1 0 (matrixDetMatrixDef_20 A) := ⟨fun _ m => AnalyticAt.analyticWithinAt (K.matrix_linear_eq_lem_6810 m).1, fun B _ g d => by
  rw [matrixDetMatrixDef_20, matrix_linear_mem_lem_1648, Matrix.mul_assoc, det_mul, det_transpose, pow_one, mul_inv, mul_right_comm, inv_mul_cancel₀ d, one_mul, matrixDetMatrixDef_20], fun s u B _ => by
  rw [matrixDetMatrixDef_20, matrix_linear_eq_lem_13316, Matrix.mul_assoc, K.coreArithmeticDef_394 u, matrixDetMatrixDef_20]; simp [complexAnalyticDef_42, matrix_det_eq_lem_2, dotProduct]⟩
theorem MatrixLinearNs1932.matrix_linear_mem_lem_1206 (χ) : CoreArithmeticStepNs2 D μ₀ 0 χ (ex J A χ) := ⟨fun _ m => (AnalyticAt.cexp' (analyticAt_const.mul (show _ ∈ PolynomialRingsNs8.matrix_linear_eq_lem_6810 _ from
  artin_galois_lt_of_sum_lem fun i => mul_mem (IsAbelianHeightsLePred24 _) ((MatrixLinearNs1060.c _).matrix_linear_eq_lem_120 ((MatrixLinearNs1060.c A).matrix_linear_eq_lem_120 (K.matrix_linear_eq_lem_6810 m).2) i)))).analyticWithinAt, fun B m g d => by
  rw [ex, K.matrix_linear_eq_of_det_lem_40 m d, pow_zero, mul_one, ex], fun s u B m => by
  rw [ex, K.matrix_linear_eq_lem_496 m u, mulVec_add, (polynomial_rings_exists_lem_626 u).2.2, dotProduct_add, tensor_liouville_eq_lem_242, mul_comm, ex]⟩
theorem MatrixLinearNs1932.artinGaloisDef_260 (u : IsMatrixLinearEqPred634 D μ₀ a) : LinearRecurrenceNs94 D a := ⟨u.2.1, fun _ => matrix_linear_mem_lem_2210 u, by
  obtain ⟨J', -, e⟩ := K.pt _ (matrix_linear_mem_lem_2130 u K.fr.1)
  have := congrArg star e
  rw [← linear_recurrence_eq_lem_1000.1, linear_recurrence_eq_of_matrix_lem_10, linear_recurrence_eq_of_matrix_lem_10, linear_recurrence_eq_lem_174, linear_recurrence_eq_lem_174, linear_recurrence_eq_lem_1000.1, mulVec_sub, mulVec_sub, e, mulVec_neg, mulVec_neg] at this
  exact neg_injective (sub_left_injective this)⟩
theorem MatrixLinearNs1932.polynomialRingsDef_1072 (x) : A *ᵥ (of B₁)ᵀ *ᵥ x = (2 : ℂ)⁻¹ • (ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x - ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x) := by
  obtain ⟨c, e⟩ := K.artin_galois_eq_of_matrix_lem ((2 : ℂ)⁻¹ • (ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x - ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x))
    (by rw [mulVec_smul, mulVec_sub, abelian_heights_eq_lem_2914 K.pu]; module)
  have z : ∀ y, (of B₁)ᵀ *ᵥ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ y = -((of B₁)ᵀ *ᵥ y) := fun y => by
    rw [mulVec_mulVec, ← transpose_transpose (ad _ _ _), ← transpose_mul, K.fr.2.1, transpose_neg, neg_mulVec]
  rw [← e, ← K.one c, e, mulVec_smul, mulVec_sub, z, z]
  congr 1; module
theorem MatrixLinearNs1932.norm_le_lem_740 (cone : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) : ∃ C : ℝ, ∀ a b, IsMatrixLinearEqPred634 D μ₀ a → IsMatrixLinearEqPred634 D μ₀ b → a * b = 1 → ∃ J' η, ConvexMeasureNs26 D J' ∧
    CoreArithmeticNs20 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ linearRecurrenceDef_108 D J = linearRecurrenceDef_108 D J' ∧ ‖matrixDetMatrixDef_20 A (matrix_linear_eq_lem_120 (matrixMatrixDef_14 b) B₁)‖ ≤ 1 ∧ ‖J'‖ ≤ C * ‖matrixDetMatrixDef_20 A (matrix_linear_eq_lem_120 (matrixMatrixDef_14 b) B₁)‖⁻¹ ^ 2 ∧ LinearRecurrenceNs162 D J η ∧
    (∀ χ, MatrixLinearNs2040 D J (matrix_det_eq_lem_2 ℝ (-χ)) → ‖ex J A χ (matrix_linear_eq_lem_120 (matrixMatrixDef_14 b) B₁)‖ ≤ Real.exp (IsDiffOnDiffNormMemPred D (matrix_det_eq_lem_2 ℝ (-χ)) η)) ∧
    ad D.L ℂ (linearRecurrenceDef_108 D J') *ᵥ (PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ matrix_det_eq_lem_2 ℂ D.w + η) = 0 := by
  obtain ⟨C, c⟩ := matrix_det_ne_zero_of_sum_lem_6 K.pu cone
  refine ⟨|C|, fun a b u v e => ?_⟩
  obtain ⟨J', p, q⟩ := K.pt _ (matrix_linear_mem_lem_2130 u K.fr.1)
  obtain ⟨c1, c2⟩ := c a b J' (K.artinGaloisDef_260 u) (K.artinGaloisDef_260 v) e p q
  have matrix_linear_eq_lem_12938 := matrix_det_eq_lem_276 K.pu (K.artinGaloisDef_260 v)
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := matrix_linear_dvd_of_ideal_prime_lem K.pu (K.artinGaloisDef_260 u) (K.artinGaloisDef_260 v) e (η := -(A *ᵥ mvpolyPolyDef_574 J A (matrix_linear_eq_lem_120 (matrixMatrixDef_14 b) B₁))) (by rw [mulVec_neg, K.hA]) (by
    have := K.polynomialRingsDef_1072 (matrixMatrixDef_14 b *ᵥ (linearRecurrenceDef_108 D J + -(A *ᵥ mvpolyPolyDef_574 J A (matrix_linear_eq_lem_120 (matrixMatrixDef_14 b) B₁))))
    rw [mulVec_mulVec _ _ (matrixMatrixDef_14 b), ← matrix_linear_eq_lem_13316, mulVec_add (of _)ᵀ, mulVec_neg, (K.matrix_linear_iff_lem_318 (matrix_linear_mem_lem_1334 v ⟨_, K.fr⟩)).1 rfl, add_neg_cancel, mulVec_zero] at this
    linear_combination (norm := module) -(2 : ℂ) • this)
  have d : ‖matrixDetMatrixDef_20 A (matrix_linear_eq_lem_120 (matrixMatrixDef_14 b) B₁)‖⁻¹ = ‖(1 + matrix_eq_zero_lem_4 D J * (matrixMatrixDef_14 b - 1)).det‖ * ‖(1 + witt_subspace_eq_lem_336 D J * (matrixMatrixDef_14 b - 1)).det‖ := by
    rw [matrixDetMatrixDef_20, norm_inv, inv_inv, ← norm_mul, ← matrixLinearDef_926 K.pu (K.artinGaloisDef_260 v), show matrix_eq_zero_lem_4 D J + witt_subspace_eq_lem_336 D J + BinaryPolynomial D ℂ = A * (of B₁)ᵀ from matrix_eq_lem_776 fun x => by
      rw [← mulVec_mulVec, K.polynomialRingsDef_1072]
      conv_rhs => rw [← matrix_linear_exists_lem_22 (D := D) x]
      simp only [matrix_eq_zero_lem_4, witt_subspace_eq_lem_336, add_mulVec, ← mulVec_mulVec, smul_mulVec, sub_mulVec, neg_mulVec, one_mulVec, mulVec_add, (linear_recurrence_mem_lem_14 K.pu (prod_eq_lem_6 x)).1.2,
        linear_recurrence_mem_lem_152 K.pu (log_sum_prod_exists_lem x), mulVec_neg]
      module, Matrix.mul_assoc, det_one_add_mul_comm, matrix_linear_eq_lem_13316, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      show (of B₁)ᵀ * A = 1 from matrix_eq_lem_776 fun c => by rw [← mulVec_mulVec, K.one, one_mulVec], add_sub_cancel]
  refine ⟨J', _, LinearRecurrenceNatNs8.convex_measure_le_lem_18 p, q, by rw [← inv_inv ‖_‖, d]; exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le c1 matrix_linear_eq_lem_12938), c2.trans ?_, g1,
    fun χ P => ?_, q ▸ coreArithmeticDef_2204⟩
  · rw [d]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_right (norm_nonneg _) matrix_linear_eq_lem_12938) 2) (by positivity)
      (abs_nonneg C)
  · have := g2 _ P
    rw [show mvpoly_poly_eq_lem_10 (matrix_det_eq_lem_2 ℝ (-χ)) = -matrix_det_eq_lem_2 ℂ χ from funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_det_eq_lem_2], mulVec_neg _ (BinaryPolynomial D ℂ), neg_dotProduct_neg] at this
    rw [ex, exp_norm_eq_lem_12, Real.exp_le_exp]
    nlinarith [g1.le P, Real.pi_gt_three]
theorem MatrixLinearNs1932.matrix_linear_eq_lem_2786 (cone : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (P : MatrixLinearNs2040 D J (matrix_det_eq_lem_2 ℝ (-χ))) : MatrixLinearNs1644 B₁ 0 χ (ex J A χ) := ⟨K.matrix_linear_mem_lem_1206 χ, 1, 0, fun b v => by
  obtain ⟨_, c⟩ := K.norm_le_lem_740 cone
  obtain ⟨_, η, -, -, -, -, e1, e2, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  simpa using (e2 χ P).trans (Real.exp_le_one_iff.2 (e1.le P))⟩
theorem MatrixLinearNs1932.matrix_linear_eq_lem_11736 (cone : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (i) : MatrixLinearNs1644 B₁ 0 0 fun B => ((1 - BinaryPolynomial D ℂ) *ᵥ A *ᵥ mvpolyPolyDef_574 J A B) i := by
  refine ⟨⟨fun _ m => AnalyticAt.analyticWithinAt ((MatrixLinearNs1060.c _).matrix_linear_eq_lem_120 ((MatrixLinearNs1060.c A).matrix_linear_eq_lem_120 (K.matrix_linear_eq_lem_6810 m).2) i), fun B m g d => by
    rw [K.matrix_linear_eq_of_det_lem_40 m d, pow_zero, mul_one], fun s u B m => by
    rw [K.matrix_linear_eq_lem_496 m u, mulVec_add, sub_mulVec _ _ s, (polynomial_rings_exists_lem_626 u).2.2]; simp [complexAnalyticDef_42, matrix_det_eq_lem_2, dotProduct]⟩, ?_⟩
  obtain ⟨_, c⟩ := K.norm_le_lem_740 cone
  obtain ⟨C, N, -, q⟩ := (MatrixLinearNs1060.c (1 - BinaryPolynomial D ℂ)).matrix_linear_eq_lem_120 ((MatrixLinearNs1060.c A).matrix_linear_eq_lem_120 (matrix_linear_eq_lem_5268 (J := J) (A := A) (𝓡 := logSuppCoeffDef {a | IsMatrixLinearEqPred634 D μ₀ a} matrix_linear_le_lem_4) (β := fun a => matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B₁)
    (MatrixLinearNs1060.mul (MatrixLinearNs1060.mvpoly_poly_eq_lem_4 (M := matrixMatrixDef_14) fun i j => prime_eq_zero_lem_12 1 1 zero_le_one fun a _ => by simpa [matrixMatrixDef_14] using .inr (core_arithmetic_le_lem_4752 a i j)) (.c (of B₁)))
    ⟨1, 0, zero_le_one, fun b v => by
      obtain ⟨_, _, -, -, e, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
      simpa using e⟩)) i
  exact ⟨C, N, fun a v => max_eq_right (abs_le_lem_1016 a) ▸ q a v⟩
theorem MatrixLinearNs1932.matrix_linear_exists_lem_22 (cone : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (P : MatrixLinearNs2040 D J (matrix_det_eq_lem_2 ℝ (-χ))) : ∃ (C : ℝ) (N : ℕ), ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ∃ s ∈ G D ℝ 2,
    matrix_linear_le_lem_4 (a * nu_2 D s) * ‖(matrixDetMatrixDef_20 A * ex J A χ) (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B₁)‖ ^ (N + 1) ≤ C ∧ matrix_linear_le_lem_4 (a * nu_2 D s)⁻¹ * ‖(matrixDetMatrixDef_20 A * ex J A χ) (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B₁)‖ ^ (N + 1) ≤ C := by
  obtain ⟨C, c⟩ := K.norm_le_lem_740 cone
  obtain ⟨κ, h_ne_zero_hyp_520, q⟩ := convexMeasureDef_116 P
  obtain ⟨Z, N, z⟩ := K.size
  choose! Y η c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 matrix_linear_prop_lem_1382 using fun b (v : IsMatrixLinearEqPred634 D μ₀ b) => c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  obtain ⟨ε, e⟩ : ∃ ε : CoreArithmeticNs1920 n ℝ → ℝ, ∀ a, ‖(matrixDetMatrixDef_20 A * ex J A χ) (matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B₁)‖ = ε a := ⟨_, fun _ => rfl⟩
  have t : ∀ b, IsMatrixLinearEqPred634 D μ₀ b → 0 < ε b ∧ ε b ≤ 1 ∧ ‖Y b‖ ≤ |C| * max 1 (ε b)⁻¹ ^ 2 ∧ ‖η b‖ ≤ (1 + κ⁻¹) * max 1 (ε b)⁻¹ ^ 1 := fun b v => by
    have d0 : 0 < ‖matrixDetMatrixDef_20 A (matrix_linear_eq_lem_120 (matrixMatrixDef_14 b) B₁)‖ := norm_pos_iff.2 (inv_ne_zero (K.tr _ (matrix_linear_mem_lem_1334 v ⟨_, K.fr⟩)))
    have x0 : 0 < ‖ex J A χ (matrix_linear_eq_lem_120 (matrixMatrixDef_14 b) B₁)‖ := norm_pos_iff.2 (tensor_liouville_ne_zero_lem_10 _)
    have x1 := polynomial_rings_prop_lem_1164 b v χ P
    have core_arithmetic_le_lem_5742 := x1.trans (Real.exp_le_one_iff.2 ((combinatoricsGraphDef_290 b v).le P))
    have core_arithmetic_le_lem_5916 := matrix_linear_eq_lem_12938 b v
    have core_arithmetic_le_lem_306 := (le_inv_mul_iff₀ h_ne_zero_hyp_520).2 ((q _ (combinatoricsGraphDef_290 b v)).trans (((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans
      ((Real.exp_neg _).trans_le ((inv_anti₀ (mul_pos d0 x0) ((mul_le_of_le_one_left x0.le core_arithmetic_le_lem_5916).trans x1)).trans (le_max_right 1 _)))))
    rw [← e, Pi.mul_apply, norm_mul]
    exact ⟨mul_pos d0 x0, mul_le_one₀ core_arithmetic_le_lem_5916 x0.le core_arithmetic_le_lem_5742, (combinatoricsGraphDef_634 b v).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (inv_pos.2 d0).le
      (le_max_of_le_right (inv_anti₀ (mul_pos d0 x0) (mul_le_of_le_one_right d0.le core_arithmetic_le_lem_5742))) 2) (sq_nonneg _) (abs_nonneg C)), by
      nlinarith [le_max_left 1 (‖matrixDetMatrixDef_20 A (matrix_linear_eq_lem_120 (matrixMatrixDef_14 b) B₁)‖ * ‖ex J A χ (matrix_linear_eq_lem_120 (matrixMatrixDef_14 b) B₁)‖)⁻¹, sq_nonneg (‖η b‖ - 1), norm_nonneg (η b)]⟩
  simp only [e]
  have v1 : MatrixLinearNs838 (logSuppCoeffDef {a | IsMatrixLinearEqPred634 D μ₀ a} fun a => (ε a)⁻¹) fun b => linearRecurrenceDef_108 D (Y b) := (MatrixLinearNs838.matrix_linear_le_lem_2338 (v := fun b => mvpoly_poly_eq_lem_10 (Y b)) (fun i => prime_eq_zero_lem_12 _ 2 (abs_nonneg C)
    fun b v => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (t b v).2.2.1)) _).core_arithmetic_prop_lem_12 (.c _)
  have v2 := (v1.ad D.L).matrix_linear_eq_lem_120 (u := η) fun i => ⟨_, 1, by positivity, fun b v => (norm_le_pi_norm _ i).trans (t b v).2.2.2⟩
  have v3 : MatrixLinearNs838 (logSuppCoeffDef {a | IsMatrixLinearEqPred634 D μ₀ a} fun a => (ε a)⁻¹) fun b => PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 b⁻¹ *ᵥ matrix_det_eq_lem_2 ℂ D.w := fun i => matrix_linear_mem_of_norm_lem (add_mem (v2 i)
    (matrix_linear_mem_of_norm_lem (f := fun b => star (ad D.L ℂ (linearRecurrenceDef_108 D (Y b)) *ᵥ η b) i) (v2 i) fun _ _ => (norm_star _).le)) fun b v => le_of_eq (by
      have k := matrix_linear_prop_lem_1382 b v
      rw [mulVec_add] at k
      have k' := congrArg star k
      rw [star_add, matrix_eq_lem_1814, ← linear_recurrence_eq_lem_1000.2.1, linear_recurrence_eq_of_matrix_lem_10, linear_recurrence_eq_of_matrix_lem_10, ← linear_recurrence_eq_lem_130, linear_recurrence_mem_lem_28, linear_recurrence_eq_lem_130, linear_recurrence_eq_lem_1000.2.1, linear_recurrence_eq_lem_174, matrix_linear_eq_lem_7996, matrix_linear_eq_lem_11984, sub_mulVec, neg_mulVec, ← W,
        submodule_iff_lem_66.1 (prod_eq_lem_6 _), star_zero] at k'
      exact congrArg (‖· i‖) (show PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 b⁻¹ *ᵥ matrix_det_eq_lem_2 ℂ D.w = ad D.L ℂ (linearRecurrenceDef_108 D (Y b)) *ᵥ η b + star (ad D.L ℂ (linearRecurrenceDef_108 D (Y b)) *ᵥ η b) by
        linear_combination (norm := module) -k - k'))
  obtain ⟨X, r, MatrixLinearNs766, x⟩ := norm_mem_lem_16 ((v1.add ((v1.ad D.L).matrix_linear_eq_lem_120 v3)).core_arithmetic_prop_lem_12 (((v3.ad D.L).matrix_linear_eq_lem_120 ((v1.ad D.L).matrix_linear_eq_lem_120 v3)).matrix_linear_le_lem_2338 2⁻¹)) Z N
  refine ⟨1 + n * (n * X), r, fun b v => ?_⟩
  have u := (K.grp b b v v).2
  have m := (G D ℝ 2).smul_mem 2⁻¹ (log_sum_prod_exists_lem (b⁻¹ *ᵥ matrix_det_eq_lem_2 ℝ D.w))
  have u' := (K.grp _ _ u (K.polynomial_rings_eq_lem_90 m)).1
  have k := (K.artinGaloisDef_260 u).matrix_linear_le_of_matrix_lem_2 (matrix_det_eq_lem_2 ℂ D.w) (linearRecurrenceDef_108 D J)
  rw [← W, submodule_iff_lem_66.1 (submodule_mem_lem_344 K.pu), Nat.cast_zero, zero_smul, mulVec_zero] at k
  have linear_recurrence_eq_lem_486 := congrArg (PolynomialRingsNs244 D ℂ *ᵥ ·) k
  have linear_recurrence_eq_lem_500 := congrArg (BinaryPolynomial D ℂ *ᵥ ·) k
  simp only [(matrix_linear_exists_lem_284 (matrixMatrixDef_14 b⁻¹ *ᵥ _) _).2, (K.artinGaloisDef_260 u).w, ← W.eq_1, c2 b v, submodule_iff_lem_66.1 (prod_eq_lem_6 _), submodule_iff_lem_66.1 (log_sum_prod_exists_lem _), mulVec_zero, matrix_eq_lem_1910 _ (linearRecurrenceDef_108 D (Y b)),
    linear_recurrence_mem_lem_152 (c1 b v) (log_sum_prod_exists_lem _), Nat.cast_one, one_smul] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have matrix_linear_mem_lem_1776 := z _ u'
  rw [matrix_eq_lem_156, matrix_eq_lem_2578, ← mulVec_mulVec, norm_exists_lem_22 K.pu (matrix_linear_mem_lem_418 m), mulVec_add, matrix_linear_mem_lem_2210 u (matrix_linear_mem_lem_418 m), ← S.matrix_linear_exists_lem_22 (D := D) (matrixMatrixDef_14 b⁻¹ *ᵥ _), c2 b v, add_assoc,
    show BinaryPolynomial D ℂ *ᵥ _ + mvpoly_poly_eq_lem_10 _ = -((2 : ℂ)⁻¹ • ad D.L ℂ (PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 b⁻¹ *ᵥ matrix_det_eq_lem_2 ℂ D.w) *ᵥ PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 b⁻¹ *ᵥ linearRecurrenceDef_108 D J) by
      rw [show mvpoly_poly_eq_lem_10 _ = (2 : ℂ)⁻¹ • BinaryPolynomial D ℂ *ᵥ matrixMatrixDef_14 b⁻¹ *ᵥ matrix_det_eq_lem_2 ℂ D.w by
        rw [← linear_recurrence_eq_lem_130, ← linear_recurrence_eq_lem_1000.2.2, matrixMatrixDef_14, matrixMatrixDef_14, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158]; exact funext fun i => by simp [mvpoly_poly_eq_lem_10, -mulVec_mulVec]]
      linear_combination (norm := module) -(2 : ℂ)⁻¹ • linear_recurrence_eq_lem_500, add_neg_eq_zero.1 linear_recurrence_eq_lem_486.symm, ← sub_eq_add_neg] at matrix_linear_mem_lem_1776
  obtain ⟨t1, t2, -⟩ := t b v
  have x1 := ((le_abs_self _).trans (norm_real _).ge).trans (x b v)
  rw [max_eq_right ((one_le_inv₀ t1).2 t2), inv_pow, ← div_eq_mul_inv] at x1
  have f : ∀ a : CoreArithmeticNs1920 n ℝ, (∀ i j, |a i j| ≤ X / ε b ^ r) → matrix_linear_le_lem_4 a * ε b ^ (r + 1) ≤ 1 + n * (n * X) := fun a w => by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => w i j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (pow_pos t1 r)] at this
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one t1.le t2 r.le_succ) (zero_le_one.trans (abs_le_lem_1016 a))).trans ?_
    rw [matrix_linear_le_lem_4, add_mul, one_mul]
    exact add_le_add (pow_le_one₀ t1.le t2) this
  refine ⟨_, neg_mem m, ?_⟩
  generalize (2 : ℝ)⁻¹ • BinaryPolynomial D ℝ *ᵥ b⁻¹ *ᵥ matrix_det_eq_lem_2 ℝ D.w = σ at m u' matrix_linear_mem_lem_1776
  rw [show b * nu_2 D (-σ) = (b⁻¹ * nu_2 D σ)⁻¹ from (inv_eq_right_inv (by
    rw [show b * nu_2 D (-σ) = nu_2 D (-σ) * b by rw [nu_2, mul_add, add_mul, v.2.1, v.2.2.1 _ (neg_mem m), mul_one, one_mul], mul_assoc,
      ← mul_assoc (nu_2 D σ), core_arithmetic_eq_lem_12408 m, one_mul, nonsing_inv_mul _ v.1.isUnit])).symm, nonsing_inv_nonsing_inv _ u'.1.isUnit]
  exact ⟨f _ fun i j => ((le_add_of_nonneg_left (abs_nonneg _)).trans (matrix_linear_mem_lem_1776 i j)).trans x1,
    f _ fun i j => ((le_add_of_nonneg_right (abs_nonneg _)).trans (matrix_linear_mem_lem_1776 i j)).trans x1⟩
omit K
theorem deriv_eq_lem_40 {ψ : IsPolynomialRingsEqPred490 n ℚ} (P : MatrixLinearNs2040 D J (matrix_det_eq_lem_2 ℝ (-ψ))) (χ : IsPolynomialRingsEqPred490 n ℚ) : ∀ᶠ m : ℕ in atTop, MatrixLinearNs2040 D J (matrix_det_eq_lem_2 ℝ (-(χ + m • ψ))) := by
  have := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (matrix_det_eq_lem_2 ℝ χ)).const_sub (matrix_det_eq_lem_2 ℝ (-ψ))
  rw [zero_smul, sub_zero] at this
  filter_upwards [this.eventually (matrix_linear_eventually_lem_74 P), eventually_gt_atTop 0] with m u m0 v w z
  have p : (0 : ℝ) < m := Nat.cast_pos.2 m0
  rw [show matrix_det_eq_lem_2 ℝ (-(χ + m • ψ)) = (m : ℝ) • (matrix_det_eq_lem_2 ℝ (-ψ) - (m : ℝ)⁻¹ • matrix_det_eq_lem_2 ℝ χ) from funext fun i => by
    simp [matrix_det_eq_lem_2, p.ne', sub_eq_add_neg, mul_add], smul_dotProduct]
  exact mul_pos p (u v w z)
def CoreArithmeticNs812 (D : SchemesCurvesNs262 n) (μ : IsPolynomialRingsEqPred490 n ℂ) (X : Set (IsPolynomialRingsEqPred490 n ℂ)) (m : ℕ) : Prop := ∃ (B₀ A : Matrix (Fin n) (Fin m) ℂ) (Ω : Set (IsPolynomialRingsEqPred490 m ℂ)) (Φ : _ → IsPolynomialRingsEqPred490 n ℂ),
  IsOpen Ω ∧ BijOn Φ Ω X ∧ ad D.L ℂ μ * A = -A ∧ Aᵀ * B₀ = 1 ∧ ∀ w ∈ Ω, ContinuousAt Φ w ∧
    (ad D.L ℂ (Φ w))ᵀ * ((e2 D (-(A *ᵥ w)))ᵀ * B₀) = -((e2 D (-(A *ᵥ w)))ᵀ * B₀) ∧ ((e2 D (-(A *ᵥ w)))ᵀ * B₀).rank = m
theorem sum_eq_lem_20 (cone : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_mem_lem_714 : IsSubmoduleExistsPred64) (aut : IsArtinGaloisExistsPred448) (h : μ₀ ∈ matrix_linear_nonempty_lem_12 D) : ∃ B₀ : MatrixLinearNs718 D μ₀, ∃ k χ E, SchemesCurvesNs38 B₀ k χ E := by
  have c := artinGaloisDef_132 matrix_linear_mem_lem_714 aut h
  obtain ⟨J, v₀, s₀, pu, core_arithmetic_eq_lem_15176, hs, e0⟩ := id h
  have dq := fun μ => matrix_linear_iff_lem_266 (μ := μ) pu core_arithmetic_eq_lem_15176 hs
  rw [← show μ₀ = mvpolyPolyMvpolyDef_246 D J v₀ s₀ from e0] at dq
  have m : linearRecurrenceDef_108 D J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := (dq _).2 ⟨J, mem_connectedComponentIn pu, 0, zero_mem _, 0, zero_mem _, by
    obtain ⟨a, b, c⟩ := matrix_linear_eq_lem_2600 pu (zero_mem (G D ℝ 1)) (zero_mem (G D ℂ 2))
    rw [← S.matrix_linear_exists_lem_22 (D := D) (mvpolyPolyMvpolyDef_246 D J 0 0), a, b, c, show mvpoly_poly_eq_lem_10 (0 : IsPolynomialRingsEqPred490 n ℝ) = 0 from funext fun _ => ofReal_zero, linearRecurrenceDef_108]; simp⟩
  obtain ⟨de, mvpoly_poly_det_exists_lem_2⟩ := abs_mem_of_submodule_matrix_lem_4 matrix_linear_mem_lem_714 m
  obtain ⟨B₀, A, Ω, Φ, op, norm_exists_lem_166, hA, matrixLinearDef_184, f⟩ : CoreArithmeticNs812 D (linearRecurrenceDef_108 D J) (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (matrixLinearDef_510 D μ₀) := by
    rw [← de, ← mvpoly_poly_det_exists_lem_2]
    obtain ⟨B₀, A, Ω, Φ, a1, -, a2, a3, -, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, -⟩ := matrix_linear_mem_lem_714 n D _ (connectedComponentIn_subset _ _ m)
    exact ⟨B₀, A, Ω, Φ, a1, a2, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, fun w v => ⟨(a3 w v).continuousAt, (polynomial_rings_exists_lem_148 w v).2⟩⟩
  have tr := fun μ u => ((aut n D _ (connectedComponentIn_subset _ _ m)).2.1 μ u).2.1
  simp only [show ∀ a, IsMatrixLinearEqPred634 D (linearRecurrenceDef_108 D J) a ↔ IsMatrixLinearEqPred634 D μ₀ a from fun a => by simp only [IsMatrixLinearEqPred634, de], de] at tr
  have hA' : ∀ c, ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => by rw [mulVec_mulVec, hA, neg_mulVec]
  have poly_prop_of_coeff_lem_4 : ∀ c, B₀ᵀ *ᵥ A *ᵥ c = c := fun c => by rw [mulVec_mulVec, ← transpose_transpose A, ← transpose_mul, matrixLinearDef_184, transpose_one, one_mulVec]
  obtain ⟨fb, artinGaloisDef_1592, artin_galois_prop_of_ideal_lem_22, f1, f2⟩ : ∃ fb : _ → MatrixLinearNs718 D μ₀, (∀ x, AnalyticAt ℂ fb x) ∧ (∀ w ∈ Ω, IsFrame D μ₀ (Φ w) (fb w)) ∧
      (∀ w c, (of (fb w))ᵀ *ᵥ A *ᵥ c = c) ∧ ∀ w, (of (fb w))ᵀ *ᵥ linearRecurrenceDef_108 D J = B₀ᵀ *ᵥ linearRecurrenceDef_108 D J - w := by
    refine ⟨fun w => matrix_linear_eq_lem_120 (e2 D (-(A *ᵥ w))) (of.symm B₀), fun x => AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_,
      fun w v => ⟨norm_exists_lem_166.mapsTo v, (f w v).2⟩, fun w c => ?_, fun w => ?_⟩
    · have a : MatrixLinearNs1060 (matrix_linear_eq_lem_6810 x) fun w => ad D.L ℂ (-(A *ᵥ w)) := MatrixLinearNs838.ad _ fun i => neg_mem
        ((MatrixLinearNs1060.c A).matrix_linear_eq_lem_120 (u := id) (fun i => analyticAt_pi_iff.1 analyticAt_id i) i)
      simp only [e2, pow_two]
      exact ((((MatrixLinearNs1060.c 1).add a).add ((a.mul a).matrix_linear_le_lem_2338 _)).mvpoly_poly_eq_lem_4.mul (.c B₀)) i j
    all_goals simp only [matrix_linear_eq_lem_13316, Equiv.apply_symm_apply, poly_prop_of_coeff_lem_4, sub_eq_add_neg, e2, pow_two, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, matrix_linear_eq_lem_11984, neg_mulVec, mulVec_neg,
      AbelianHeightsNs136 pu (hA' _) (hA' _), matrix_eq_lem_1910 _ (linearRecurrenceDef_108 D J), hA', neg_neg, neg_zero, mulVec_zero, smul_zero, add_zero, mulVec_add]
  have linear_recurrence_eq_lem_228 : ∀ w, (of (fb w))ᵀ * A = 1 := fun w => matrix_eq_lem_776 fun c => by rw [← mulVec_mulVec, f1, one_mulVec]
  have st : ∀ μ B, IsFrame D μ₀ μ B → ∃ w ∈ Ω, Φ w = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧ B = coreArithmeticDef_2634 (fb w) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v, rfl⟩ := norm_exists_lem_166.surjOn u.1
    obtain ⟨g, d, rfl⟩ := c.two _ _ _ (artin_galois_prop_of_ideal_lem_22 w v) u
    rw [matrix_linear_mem_lem_1648, Matrix.mul_assoc, linear_recurrence_eq_lem_228, Matrix.mul_one, transpose_transpose]
    exact ⟨w, v, rfl, d, rfl⟩
  obtain ⟨w₀, o, e1⟩ := norm_exists_lem_166.surjOn m
  have K : MatrixLinearNs1932 J A (fb w₀) := ⟨c, pu, e1 ▸ artin_galois_prop_of_ideal_lem_22 w₀ o, hA', f1 w₀, fun x u => computable_abs_exists_lem (N := ad D.L ℂ (linearRecurrenceDef_108 D J) + 1)
    (by rw [Matrix.add_mul, hA, Matrix.one_mul, neg_add_cancel]) ((le_antisymm (rank_le_width A) (by
      simpa [linear_recurrence_eq_lem_228] using rank_mul_le_right (of (fb w₀))ᵀ A)).trans mvpoly_poly_det_exists_lem_2.symm) (by rw [add_mulVec, u, one_mulVec, neg_add_cancel]),
    fun B ⟨μ, u⟩ => (st μ B u).elim fun _ v => det_transpose ((of B)ᵀ * A) ▸ v.2.2.1,
    fun μ u => let ⟨y, a, _, b, _, d, e⟩ := (dq μ).1 u; ⟨y, a, e ▸ (matrix_linear_eq_lem_2600 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 a) b d).1⟩, ((aut n D μ₀ h).2.1 _ m).2.2⟩
  replace st : ∀ μ B, IsFrame D μ₀ μ B → B₀ᵀ *ᵥ linearRecurrenceDef_108 D J - mvpolyPolyDef_574 J A B ∈ Ω ∧ Φ (B₀ᵀ *ᵥ linearRecurrenceDef_108 D J - mvpolyPolyDef_574 J A B) = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧
      B = coreArithmeticDef_2634 (fb (B₀ᵀ *ᵥ linearRecurrenceDef_108 D J - mvpolyPolyDef_574 J A B)) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v⟩ := st μ B u
    rwa [show mvpolyPolyDef_574 J A B = B₀ᵀ *ᵥ linearRecurrenceDef_108 D J - w by
      rw [v.2.2.2, K.matrix_linear_eq_of_det_lem_40 ⟨_, artin_galois_prop_of_ideal_lem_22 w v.1⟩ v.2.2.1, K.matrix_linear_iff_lem_318 ⟨_, artin_galois_prop_of_ideal_lem_22 w v.1⟩, f1, f2], sub_sub_cancel]
  obtain ⟨ψ, P⟩ := (DenseRange.piMap fun _ : Fin n => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (matrix_linear_eventually_lem_74 (show MatrixLinearNs2040 D J _ from fun v m => (pu.2.2.1.choose_spec v m).2))
  replace P : MatrixLinearNs2040 D J (matrix_det_eq_lem_2 ℝ (- -ψ)) := (neg_neg ψ).symm ▸ P
  refine ⟨fb w₀, 1, -ψ, matrixDetMatrixDef_20 A * ex J A (-ψ), c, ⟨_, K.fr⟩, ⟨Ω, fb, fun B => B₀ᵀ *ᵥ linearRecurrenceDef_108 D J - mvpolyPolyDef_574 J A B, fun B => ((of B)ᵀ * A)ᵀ, op, artinGaloisDef_1592,
    fun w v => ⟨_, artin_galois_prop_of_ideal_lem_22 w v⟩, fun B ⟨μ, u⟩ => ⟨AnalyticAt.pi ((MatrixLinearNs838.c _).core_arithmetic_prop_lem_12 (K.matrix_linear_eq_lem_6810 ⟨μ, u⟩).2), ((MatrixLinearNs1060.mvpoly_poly_eq_lem_4 (𝓡 := matrix_linear_eq_lem_6810 B) (M := fun x => of x)
      (matrix_linear_eq_lem_4970 B)).mul (.c A)).mvpoly_poly_eq_lem_4.det, (st μ B u).1, (st μ B u).2.2⟩, fun x u => ?_⟩, by simpa using K.matrix_det_eq_lem_302.mul (K.matrix_linear_mem_lem_1206 (-ψ)),
    fun B u => mul_ne_zero (inv_ne_zero (K.tr B u)) (tensor_liouville_ne_zero_lem_10 _), K.matrix_linear_exists_lem_22 cone P, fun μ μ' B B' u u' ne => by_contra fun z => ?_, fun χ => ?_⟩
  · obtain ⟨Z, N, z⟩ := K.size
    obtain ⟨X, r, MatrixLinearNs766, q⟩ := (((MatrixLinearNs1060.c (of (fb w₀))ᵀ).mul (N := fun a => matrixMatrixDef_14 a⁻¹) (𝓡 := logSuppCoeffDef {a | IsMatrixLinearEqPred634 D μ₀ a} fun a => 1 + ‖matrixMatrixDef_14 a *ᵥ linearRecurrenceDef_108 D J‖)
      fun i j => ⟨|Z|, N, abs_nonneg Z, fun a v => (norm_real _).trans_le (((le_add_of_nonneg_left (abs_nonneg _)).trans (z a v i j)).trans
        (mul_le_mul (le_abs_self Z) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) N) (by positivity) (abs_nonneg Z)))⟩).mul (.c A)).det
    obtain ⟨R, -, w⟩ := norm_exists_of_cont_lem_2 (φ := fun μ : IsPolynomialRingsEqPred490 n ℂ => max ‖-((2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ)‖
      (X * max 1 (1 + ‖μ - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ‖) ^ r)) (by unfold ad; fun_prop) (‖Φ x‖ + 1)
    refine ⟨R, ((f x u).1.norm.eventually_lt_const (lt_add_one _)).mp (mem_of_superset (op.mem_nhds u) fun y v t => ?_)⟩
    obtain ⟨a, s, a1, s1, e⟩ := tr _ (norm_exists_lem_166.mapsTo v)
    obtain ⟨p, p1, t', t1, rfl⟩ := linear_recurrence_exists_lem_120 s1
    have a2 := (c.grp _ _ a1 (c.polynomial_rings_eq_lem_90 p1)).1
    have s2 := (G D ℂ 2).smul_mem I (matrix_linear_mem_lem_418 t1)
    have matrixLinearDef_1370 : star (I • mvpoly_poly_eq_lem_10 t') = -(I • mvpoly_poly_eq_lem_10 t') := by rw [star_smul, linear_recurrence_mem_lem_28, star_def, conj_I, neg_smul]
    rw [← nu_2, ← val_mem_lem_20 (matrix_linear_mem_lem_418 p1) s2, ← matrix_eq_lem_2578, ← mul_assoc, ← matrixMatrixDef_14, ← matrix_eq_lem_156] at e
    generalize a * nu_2 D p = a' at a2 e
    generalize I • mvpoly_poly_eq_lem_10 t' = σ at s2 matrixLinearDef_1370 e
    have e' : (2 : ℂ)⁻¹ • ad D.L ℂ (Φ y) *ᵥ star (Φ y) = σ := by
      rw [e, ← mulVec_mulVec, linear_recurrence_eq_of_matrix_lem_10, ← (K.artinGaloisDef_260 a2).matrix_linear_le_of_matrix_lem_2, norm_exists_lem_22 pu s2, star_add, matrixLinearDef_1370, linear_recurrence_eq_lem_174, ← mulVec_smul]
      refine Eq.trans (congrArg _ ?_) (matrix_linear_mem_lem_2210 a2 s2)
      simp only [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_sub, mulVec_neg, matrix_linear_eq_zero_lem_986, matrix_linear_mem_lem_626 (submodule_mem_lem_344 pu), matrix_linear_mem_lem_626 s2, linear_recurrence_mem_lem_152 pu s2, matrix_eq_lem_1910 σ (linearRecurrenceDef_108 D J)]
      module
    have core_arithmetic_le_lem_1694 := c.matrix_linear_mem_lem_1902 (neg_mem s2) (matrix_det_ne_zero_lem_24 (core_arithmetic_eq_of_matrix_lem_304 (c.grp _ _ a2 a2).2.2.1) (det_ne_zero_lem_180 (c.grp _ _ a2 a2).2) (matrix_linear_mem_lem_2130 a2 m)
      (by rw [mulVec_mulVec, ← matrix_eq_lem_156, nonsing_inv_mul _ a2.1.isUnit, matrix_eq_lem_608, one_mulVec]; exact K.fr))
    rw [neg_neg, mulVec_mulVec, ← det_ne_zero_lem_128 a2 s2, ← e] at core_arithmetic_le_lem_1694
    obtain ⟨g, d, y2⟩ := c.two _ _ _ core_arithmetic_le_lem_1694 (artin_galois_prop_of_ideal_lem_22 y v)
    have h_val_hyp_172 := congrArg det (linear_recurrence_eq_lem_228 y)
    rw [y2, matrix_linear_mem_lem_1648, matrix_linear_eq_lem_13316, matrix_linear_eq_lem_13316, Matrix.mul_assoc, Matrix.mul_assoc, K.coreArithmeticDef_394 (neg_mem s2), det_mul, det_transpose, det_one] at h_val_hyp_172
    have IsWittSubspaceLtPred50 := w _ t.le
    rw [e', max_le_iff, e, ← mulVec_mulVec, norm_exists_lem_22 pu s2, mulVec_add, matrix_linear_mem_lem_2210 a2 s2, add_sub_cancel_right] at IsWittSubspaceLtPred50
    exact ⟨_, _, g, ⟨(c.grp _ _ a2 a2).2, neg_mem s2, d, y2⟩, IsWittSubspaceLtPred50.1, (inv_eq_of_mul_eq_one_right h_val_hyp_172).symm ▸ (q _ a2).trans IsWittSubspaceLtPred50.2⟩
  · have s : A *ᵥ mvpolyPolyDef_574 J A B' - A *ᵥ mvpolyPolyDef_574 J A B ∈ G D ℂ 2 := by
      have : (1 - BinaryPolynomial D ℂ) *ᵥ A *ᵥ mvpolyPolyDef_574 J A B = (1 - BinaryPolynomial D ℂ) *ᵥ A *ᵥ mvpolyPolyDef_574 J A B' := funext fun i => not_not.1 fun v => z ⟨_, K.matrix_linear_eq_lem_11736 cone i, v⟩
      rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec] at this
      rw [show _ - _ = BinaryPolynomial D ℂ *ᵥ (A *ᵥ mvpolyPolyDef_574 J A B' - A *ᵥ mvpolyPolyDef_574 J A B) by rw [mulVec_sub]; linear_combination (norm := module) -this]
      exact log_sum_prod_exists_lem _
    have := (st _ _ (c.matrix_linear_mem_lem_1902 s u)).2.1
    rw [← poly_prop_of_coeff_lem_4 (mvpolyPolyDef_574 _ _ _), K.matrix_linear_eq_lem_496 ⟨_, u⟩ s, add_sub_cancel, poly_prop_of_coeff_lem_4, (st _ _ u').2.1] at this
    exact ne _ s (by rw [this, mulVec_mulVec, core_arithmetic_eq_lem_12408 s, one_mulVec])
  · obtain ⟨j, u, v⟩ := ((deriv_eq_lem_40 P χ).and (deriv_eq_lem_40 P 0)).exists
    rw [zero_add] at v
    exact ⟨j, _, _, K.matrix_linear_eq_lem_2786 cone u, K.matrix_linear_eq_lem_2786 cone v, fun _ _ => tensor_liouville_ne_zero_lem_10 _, fun _ _ => tensor_liouville_ne_zero_lem_10 _⟩
theorem matrix_linear_eq_lem_7258 (cone : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_mem_lem_714 : IsSubmoduleExistsPred64) (aut : IsArtinGaloisExistsPred448) : IsComplexAnalyticIffPred12 := fun _ _ _ h _ A => let ⟨_, _, _, _, K⟩ := sum_eq_lem_20 cone matrix_linear_mem_lem_714 aut h; K.matrix_linear_eq_lem_5780 A
end MixedShimura.PolynomialRingsNs8
