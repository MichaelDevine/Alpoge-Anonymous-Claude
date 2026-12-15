import Proofs.MatrixLinear.CoreArithmeticNs2332MatrixLinearNs442

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
open Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A Filter Topology
open NormedSpace (exp)
open W (CoreArithmeticNs4008)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (computable_eq_lem_48 E mvpoly_poly_coeff_le_lem_62)
open N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open Z.PolynomialRingsNs1000 (det_eq_lem_268 combinatorics_graph_eq_lem_684 det_eq_lem_216)

section
variable {n : ℕ} {P A B : CoreArithmeticNs1920 n ℂ}
theorem matrix_det_eq_lem_154 (p : P * P = P) (b : P * B * P = B * P) : (computable_eq_lem_48 P (A * B)).det = (computable_eq_lem_48 P A).det * (computable_eq_lem_48 P B).det := by
  rw [← det_mul, ← CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_13306 p]
  exact congrArg det (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_5366 (by simp only [mul_assoc] at b ⊢; rw [b]))
theorem matrix_linear_exists_of_poly_lem {μ : ℂ} : μ ∈ A.charpoly.roots ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm (b := A *ᵥ _)]
theorem linear_recurrence_exists_lem_74 (p : P * P = P) (a : P * A * P = A * P) {μ : ℂ} (m : μ ∈ (computable_eq_lem_48 P A).charpoly.roots) :
    μ = 1 ∨ ∃ v ≠ 0, P *ᵥ v = v ∧ A *ᵥ v = μ • v := by
  obtain ⟨v, v0, e⟩ := matrix_linear_exists_of_poly_lem.1 m
  have k := congrArg (P *ᵥ ·) e
  simp only [computable_eq_lem_48, a, mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, p, mul_one, sub_self, add_zero, mulVec_smul] at k
  rw [computable_eq_lem_48, a, add_mulVec, k, sub_mulVec, one_mulVec] at e
  refine (smul_eq_zero.1 (show (μ - 1) • (P *ᵥ v - v) = 0 by linear_combination (norm := module) e)).imp sub_eq_zero.1 fun f => ?_
  rw [← mulVec_mulVec, sub_eq_zero.1 f] at k
  exact ⟨v, v0, sub_eq_zero.1 f, k⟩
theorem zmod_eq_lem_932 (S : Submonoid ℂ) (p : P * P = P) (a : P * A * P = A * P) (h : ∀ μ v, v ≠ 0 → A *ᵥ v = μ • v → μ ∈ S) :
    (computable_eq_lem_48 P A).det ∈ S := by
  rw [det_eq_prod_roots_charpoly]
  exact multiset_prod_mem _ fun μ m => (linear_recurrence_exists_lem_74 p a m).elim (· ▸ one_mem S) fun ⟨v, v0, _, e⟩ => h μ v v0 e
end
theorem linear_recurrence_le_lem_38 {H : PolynomialRingsNs280} {P : CoreArithmeticNs1920 H.n ℝ → Prop} (o : P 1) (m : ∀ g x, P g → P (g * exp (ad H.L ℝ x))) {g : CoreArithmeticNs1920 H.n ℝ} (hg : g ∈ CoreArithmeticNs4008 H) :
    P g := by
  refine (isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a ha => ?_) (fun _ _ _ _ _ _ p r => r ∘ p)
    matrix_linear_mem_lem_1212 hg) o
  have u := (closed_abs_eq_lem_4 ha).1.1
  have c : Tendsto (a⁻¹ * ·) (𝓝[CoreArithmeticNs4008 H] a) (𝓝 1) :=
    ((continuous_const.matrix_mul continuous_id).tendsto' a 1 (nonsing_inv_mul a u)).mono_left nhdsWithin_le_nhds
  filter_upwards [c.eventually (sum_ne_zero_of_abs_lem univ_mem), self_mem_nhdsWithin] with b k hb
  obtain ⟨x, -, e⟩ := k (closed_abs_eq_lem_4 (matrix_linear_mem_lem_2124 (matrix_eventually_lem ha) hb)).1
  obtain rfl : a * exp (ad H.L ℝ x) = b := by rw [e, mul_nonsing_inv_cancel_left _ _ u]
  exact ⟨m a x, fun p => by simpa only [mul_assoc, matrix_linear_eq_lem_11984, core_arithmetic_eq_lem_19690, mul_one] using m _ (-x) p⟩

variable {H D : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℝ} {x y : IsPolynomialRingsEqPred490 H.n ℝ} {a b : ℕ} {g k : CoreArithmeticNs1920 D.n ℝ}
  {g' k' : CoreArithmeticNs1920 H.n ℝ}
def MatrixLinearNs1204 (D : PolynomialRingsNs280) {m : ℕ} (φ : Matrix (Fin D.n) (Fin m) ℂ) (P : CoreArithmeticNs1920 D.n ℂ) : Prop :=
  P * P = P ∧ ∀ Z, P * ad D.L ℂ (φ *ᵥ Z) * P = ad D.L ℂ (φ *ᵥ Z) * P
structure Lift (H D : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : IsPolynomialRingsEqPred490 D.n ℝ) (a b : ℕ) (g : CoreArithmeticNs1920 D.n ℝ) (g' : CoreArithmeticNs1920 H.n ℝ) : Prop where
  mvpoly_poly_tot_deg_exists_lem_18 : CoreArithmeticNs1730 D g ∧ CoreArithmeticNs1730 H g'
  IsSumEqZeroPred24 : g * φ = φ * g' ∧ g *ᵥ z = z
  j : ∀ y ∈ H.X, IsCardProdExistsPred12 D g (φ *ᵥ y + z) ^ b = IsCardProdExistsPred12 H g' y ^ a
  st : ∀ P, MatrixLinearNs1204 D (φ.map ofReal) P → P * g.map ofReal * P = g.map ofReal * P ∧ (computable_eq_lem_48 P (g.map ofReal)).det = 1
  cm : ∀ T, MatrixLinearNs826.MatrixLinearNs1796.LinearRecurrenceNs142 D T → g * T = T * g
theorem complexAnalyticDef_112 (i : g * φ = φ * g' ∧ g *ᵥ z = z) (y : IsPolynomialRingsEqPred490 H.n ℝ) : g *ᵥ (φ *ᵥ y + z) = φ *ᵥ g' *ᵥ y + z := by
  rw [mulVec_add, matrix_linear_eq_zero_lem_964 i.1, i.2]
namespace MatrixLinearNs2500
variable (h : MatrixLinearNs2500 H D φ z q)
include h
theorem mul (l : Lift H D φ z a b g g') (m : Lift H D φ z a b k k') : Lift H D φ z a b (g * k) (g' * k') where
  mvpoly_poly_tot_deg_exists_lem_18 := ⟨det_eq_lem_216 l.mvpoly_poly_tot_deg_exists_lem_18.1 m.mvpoly_poly_tot_deg_exists_lem_18.1, det_eq_lem_216 l.mvpoly_poly_tot_deg_exists_lem_18.2 m.mvpoly_poly_tot_deg_exists_lem_18.2⟩
  IsSumEqZeroPred24 := ⟨linear_recurrence_eq_lem_226 l.IsSumEqZeroPred24.1 m.IsSumEqZeroPred24.1, by rw [← mulVec_mulVec, m.IsSumEqZeroPred24.2, l.IsSumEqZeroPred24.2]⟩
  j y hy := by
    rw [IsCardProdExistsPred12, IsCardProdExistsPred12, matrix_eq_lem_2202, matrix_eq_lem_2202, core_arithmetic_mem_lem_210 m.mvpoly_poly_tot_deg_exists_lem_18.1 (h.mem y hy), core_arithmetic_mem_lem_210 m.mvpoly_poly_tot_deg_exists_lem_18.2 hy, mul_pow, mul_pow, m.j y hy, complexAnalyticDef_112 m.IsSumEqZeroPred24]
    exact congrArg (· * _) (l.j _ (m.mvpoly_poly_tot_deg_exists_lem_18.2.2 y hy))
  st P p := by
    rw [matrix_eq_lem_2202, matrix_det_eq_lem_154 p.1 (m.st P p).1, (m.st P p).2, (l.st P p).2, mul_assoc, mul_assoc, ← (m.st P p).1]
    exact ⟨by simp only [← mul_assoc, (l.st P p).1], mul_one _⟩
  cm T t := by rw [mul_assoc, m.cm T t, ← mul_assoc, l.cm T t, mul_assoc]
theorem ex (x : IsPolynomialRingsEqPred490 H.n ℝ) : exp (ad D.L ℝ (φ *ᵥ x)) * φ = φ * exp (ad H.L ℝ x) ∧ exp (ad D.L ℝ (φ *ᵥ x)) *ᵥ z = z :=
  ⟨submodule_mem_lem (MatrixLinearNs442 φ) (h.hom x), funext fun i => by
    have : _ * _ = _ * _ := submodule_mem_lem (MatrixLinearNs442 (replicateCol (Fin 1) z)) (A := ad D.L ℝ (φ *ᵥ x)) (B := 0)
      (show _ * _ = _ * _ from Matrix.ext fun i j => (congrFun (h.IsAbsPropPred2 x) i).trans (by simp))
    rw [NormedSpace.exp_zero, Matrix.mul_one] at this
    exact congrFun (congrFun this i) 0⟩
variable (cn : IsDiffAbsExistsPred) (bs : D.y₀ = φ *ᵥ H.y₀ + z) (matrixLinearDef_184 : b * q = a)
include cn bs matrixLinearDef_184
theorem linear_recurrence_eq_lem_590 (x : IsPolynomialRingsEqPred490 H.n ℝ) : Lift H D φ z a b (exp (ad D.L ℝ (φ *ᵥ x))) (exp (ad H.L ℝ x)) := by
  have d := matrix_eq_lem_2758 (ad D.L ℝ (φ *ᵥ x))
  have d' := matrix_eq_lem_2758 (ad H.L ℝ x)
  rw [← matrix_eq_lem_400] at d d'
  rw [matrix_linear_eq_of_matrix_lem_1158] at d
  refine ⟨⟨det_mem_lem_16 D _, det_mem_lem_16 H _⟩, h.ex x, fun y hy => ?_, fun P p => ?_, fun T t => submodule_mem_lem (MatrixLinearNs442 T) (t _)⟩
  · simpa only [one_smul, IsCardProdExistsPred12] using h.cont_has_deriv_mem_of_compact_lem cn bs matrixLinearDef_184 d d' hy fun t _ => by
      rw [← matrix_linear_eq_zero_lem_1314, ← matrix_linear_eq_zero_lem_1314, ← mulVec_smul]
      exact ⟨det_eq_lem_268 (det_mem_lem_16 D _).1, det_eq_lem_268 (det_mem_lem_16 H _).1, _, combinatorics_graph_eq_lem_684 (det_mem_lem_16 H _) hy,
        complexAnalyticDef_112 (h.ex (t • x)) y ▸ combinatorics_graph_eq_lem_684 (det_mem_lem_16 D _) (h.mem y hy)⟩
  let S : Subalgebra ℝ (CoreArithmeticNs1920 D.n ℝ × CoreArithmeticNs1920 D.n ℝ) :=
    { carrier := {M | P * M.1.map ofReal * P = M.1.map ofReal * P}
      mul_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 * N.1).map _ * P = (M.1 * N.1).map _ * P by
        rw [matrix_eq_lem_2202, mul_assoc, mul_assoc, ← v]; simp only [← mul_assoc, u]
      add_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 + N.1).map _ * P = (M.1 + N.1).map _ * P by
        rw [Matrix.map_add _ ofReal_add, mul_add, add_mul, add_mul, u, v]
      algebraMap_mem' := fun c => show P * (diagonal fun _ => c).map _ * P = (diagonal fun _ => c).map _ * P by
        rw [diagonal_map ofReal_zero, ← smul_one_eq_diagonal]; simp [p.1] }
  have s : ∀ t : ℝ, _ * _ = _ * _ := fun t => submodule_mem_lem S (A := t • ad D.L ℝ (φ *ᵥ x)) (B := t • 0) (S.smul_mem (x := (ad D.L ℝ (φ *ᵥ x), 0))
    (show _ * _ = _ * _ by rw [← matrix_eq_lem_400, matrix_linear_eq_of_matrix_lem_1158]; exact p.2 _) t)
  have t := det_has_deriv_eq_lem_2 d (show P * 1 * P = P by rw [mul_one, p.1])
  replace t := t.congr_deriv (abs_eq_lem_542 (((traceLinearMap _ ℂ ℂ).comp ((LinearMap.mulRight ℂ P).comp ((LinearMap.mulLeft ℂ P).comp
    (LinearMap.mulRight ℂ 1)))).comp ((matrixDef_478 D.L ℂ).comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change trace (P * (ad D.L ℂ (_ *ᵥ _) * 1) * P) = 0
      rw [← matrix_linear_eq_zero_lem_964 (h.matrix_linear_eq_zero_lem_692 u).1, matrix_linear_eq_lem_4996, mul_one, mul_sub, sub_mul, trace_sub, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← p.2,
        ← p.2 u, sub_eq_zero]
      simp only [← mul_assoc]
      rw [trace_mul_comm _ P, trace_mul_comm _ P]
      simp only [← mul_assoc, p.1]
      rw [mul_assoc, trace_mul_comm, ← mul_assoc]) (mvpoly_poly_eq_lem_10 x))
  simp only [mul_one] at t
  have := IsAbelianHeightsLePred24 (ψ := fun t => (computable_eq_lem_48 P ((exp (t • ad D.L ℝ (φ *ᵥ x))).map ofReal)).det) fun u _ => ⟨_, t, fun v =>
    (congrArg (fun M => (computable_eq_lem_48 P M).det) (d.2.1 v u)).trans (matrix_det_eq_lem_154 p.1 (s u))⟩
  exact ⟨by simpa only [one_smul] using s 1, by simpa [computable_eq_lem_48, p.1] using this⟩
theorem lift (m : g' ∈ CoreArithmeticNs4008 H) : ∃ g, Lift H D φ z a b g g' :=
  linear_recurrence_le_lem_38 (P := fun g' => ∃ g, Lift H D φ z a b g g') ⟨_, by simpa only [sum_eq_zero_lem_176, NormedSpace.exp_zero] using h.linear_recurrence_eq_lem_590 cn bs matrixLinearDef_184 0⟩
    (fun _ x ⟨_, l⟩ => ⟨_, h.mul l (h.linear_recurrence_eq_lem_590 cn bs matrixLinearDef_184 x)⟩) m
theorem matrixMatrixDef_4 (hy : y ∈ H.X) : matrixMatrixDef_4 D (φ *ᵥ y + z) ^ b = matrixMatrixDef_4 H y ^ a := by
  obtain ⟨v, -, rfl, -⟩ := combinatorics_graph_exists_lem_98 mvpoly_poly_coeff_le_lem_62 hy
  have l := h.linear_recurrence_eq_lem_590 cn bs matrixLinearDef_184 v
  have p := matrix_norm_eq_lem_10 l.mvpoly_poly_tot_deg_exists_lem_18.1 (h.mem _ mvpoly_poly_coeff_le_lem_62)
  have r := matrix_norm_eq_lem_10 l.mvpoly_poly_tot_deg_exists_lem_18.2 mvpoly_poly_coeff_le_lem_62
  rw [complexAnalyticDef_112 l.IsSumEqZeroPred24, CombinatoricsGraphNs1064.matrixMatrixDef_4.eq_1 D (φ *ᵥ H.y₀ + z), ← bs, norm_mem_lem_10 cn mvpoly_poly_coeff_le_lem_62, bs, norm_one] at p
  rw [CombinatoricsGraphNs1064.matrixMatrixDef_4.eq_1 H H.y₀, norm_mem_lem_10 cn mvpoly_poly_coeff_le_lem_62, norm_one] at r
  rw [eq_inv_of_mul_eq_one_right p, eq_inv_of_mul_eq_one_right r, inv_pow, inv_pow, pow_right_comm, ← norm_pow, l.j _ mvpoly_poly_coeff_le_lem_62,
    norm_pow, pow_right_comm]
end MatrixLinearNs2500
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
