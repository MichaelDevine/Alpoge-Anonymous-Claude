import Proofs.ComplexAnalytic.ScCoreArithmeticEq
import Proofs.MatrixLinear.PolynomialRingsNs8TendstoSumEq
import Proofs.MatrixLinear.SMatrixLinearEqPart2

set_option autoImplicit false
noncomputable section
namespace MixedShimura.Sc
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.PolynomialRingsNs8 Set Filter Topology
open OptimalSubvarieties (complexAnalyticDef_42 matrixMatrixDef_14)
variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ : IsPolynomialRingsEqPred490 n ℂ} {k k' : ℕ} {χ χ' : IsPolynomialRingsEqPred490 n ℚ} {f f' : MatrixLinearNs718 D μ₀ → ℂ} {F : IsPolynomialRingsEqPred490 n ℂ → ℂ} {b : CoreArithmeticNs1920 n ℝ}
variable (D μ₀) in
def convexMeasureDef_860 : Subalgebra ℂ (CoreArithmeticNs1920 n ℝ → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (N : ℕ), ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ‖φ a‖ ≤ C * matrix_linear_le_lem_4 a ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun a u => ((norm_mul_le _ _).trans
    (mul_le_mul (h a u) (h' a u) (norm_nonneg _) ((norm_nonneg _).trans (h a u)))).trans_eq (by ring)⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun a u => by
    have k : ∀ (C : ℝ) (j : ℕ), j ≤ N + N' → C * matrix_linear_le_lem_4 a ^ j ≤ |C| * matrix_linear_le_lem_4 a ^ (N + N') := fun C j l =>
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (abs_le_lem_1016 a) l) (pow_nonneg (zero_le_one.trans (abs_le_lem_1016 a)) _) (abs_nonneg C)
    exact (norm_add_le _ _).trans ((add_le_add ((h a u).trans (k C N (by omega))) ((h' a u).trans (k C' N' (by omega)))).trans_eq
      (add_mul _ _ _).symm)⟩
  algebraMap_mem' := fun c => ⟨‖c‖, 0, fun _ _ => by simp⟩
theorem mk (h : CoreArithmeticStepNs2 D μ₀ k χ f) (g : ∀ μ B, IsFrame D μ₀ μ B → (fun a => f (PolynomialRingsNs8.matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B)) ∈ convexMeasureDef_860 D μ₀) : NormMatrixDetStruct D μ₀ k χ f :=
  ⟨h.holo, fun μ B u => h.wt B ⟨μ, u⟩, fun s v μ B u => h.index s v B ⟨μ, u⟩, g⟩
theorem complex_analytic_eq_lem_10 (h : NormMatrixDetStruct D μ₀ k χ f) (h' : NormMatrixDetStruct D μ₀ k' χ' f') : NormMatrixDetStruct D μ₀ (k + k') (χ + χ') (f * f') :=
  mk ((matrix_linear_eq_lem_4790 h).mul (matrix_linear_eq_lem_4790 h')) fun μ B u => (convexMeasureDef_860 D μ₀).mul_mem (h.submodule_mem_lem_284 μ B u) (h'.submodule_mem_lem_284 μ B u)
theorem complex_analytic_eq_lem_100 (z : ℂ) : NormMatrixDetStruct D μ₀ 0 0 fun _ => z := mk (CoreArithmeticStepNs2.c z) fun _ _ _ => (convexMeasureDef_860 D μ₀).algebraMap_mem z
theorem convex_measure_prop_lem_1346 (h : NormMatrixDetStruct D μ₀ k χ f) (h' : NormMatrixDetStruct D μ₀ k χ f') : NormMatrixDetStruct D μ₀ k χ (f + f') :=
  ⟨h.holo.add h'.holo, fun μ B u g v => (add_mul _ _ _).trans (congrArg₂ (· + ·) (h.wt μ B u g v) (h'.wt μ B u g v)),
    fun s v μ B u => (congrArg₂ (· + ·) (h.index s v μ B u) (h'.index s v μ B u)).trans (mul_add _ _ _).symm,
    fun μ B u => (convexMeasureDef_860 D μ₀).add_mem (h.submodule_mem_lem_284 μ B u) (h'.submodule_mem_lem_284 μ B u)⟩
variable (D μ₀) in
def IsSubmoduleAbsExistsPred44 (k : ℕ) : Submodule ℂ (MatrixLinearNs718 D μ₀ → ℂ) := Submodule.span ℂ {f | ∃ χ, NormMatrixDetStruct D μ₀ k χ f}
theorem submodule_mem_lem_178 (h : NormMatrixDetStruct D μ₀ k χ f) : f ∈ IsSubmoduleAbsExistsPred44 D μ₀ k := Submodule.subset_span ⟨χ, h⟩
theorem matrix_linear_eq_lem_3138 (T : (MatrixLinearNs718 D μ₀ → ℂ) →ₗ[ℂ] MatrixLinearNs718 D μ₀ → ℂ) (t : ∀ χ f, NormMatrixDetStruct D μ₀ k χ f → T f ∈ IsSubmoduleAbsExistsPred44 D μ₀ k') (h : f ∈ IsSubmoduleAbsExistsPred44 D μ₀ k) :
    T f ∈ IsSubmoduleAbsExistsPred44 D μ₀ k' := (Submodule.span_le (p := (IsSubmoduleAbsExistsPred44 D μ₀ k').comap T)).2 (fun f u => u.elim fun χ => t χ f) h
theorem matrix_linear_eq_zero_lem_722 (h : f ∈ IsSubmoduleAbsExistsPred44 D μ₀ k) (h' : f' ∈ IsSubmoduleAbsExistsPred44 D μ₀ k') : f * f' ∈ IsSubmoduleAbsExistsPred44 D μ₀ (k + k') :=
  matrix_linear_eq_lem_3138 (LinearMap.mulRight ℂ f') (fun _ f u => matrix_linear_eq_lem_3138 (LinearMap.mulLeft ℂ f) (fun _ _ v => submodule_mem_lem_178 (complex_analytic_eq_lem_10 u v)) h') h
theorem abs_sum_exists_lem_14 (h : f ∈ IsSubmoduleAbsExistsPred44 D μ₀ k) (q : ℕ) : f ^ q ∈ IsSubmoduleAbsExistsPred44 D μ₀ (k * q) := by
  induction q with
  | zero => exact submodule_mem_lem_178 (complex_analytic_eq_lem_100 1)
  | succ q ih => rw [pow_succ]; exact matrix_linear_eq_zero_lem_722 ih h
theorem sum_exists_lem_50 (h : f ∈ IsSubmoduleAbsExistsPred44 D μ₀ k) : ∃ (s : Finset (IsPolynomialRingsEqPred490 n ℚ)) (g : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ),
    (∀ χ ∈ s, NormMatrixDetStruct D μ₀ k χ (g χ)) ∧ f = ∑ χ ∈ s, g χ := by
  classical
  induction h using Submodule.span_induction with
  | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
  | zero => exact ⟨∅, 0, by simp, by simp⟩
  | smul z F _ h =>
    obtain ⟨s, f, p, rfl⟩ := h
    exact ⟨s, fun χ => z • f χ, fun χ u => by
      have := complex_analytic_eq_lem_10 (complex_analytic_eq_lem_100 z) (p χ u)
      rw [zero_add, zero_add] at this
      exact this, Finset.smul_sum⟩
  | add F F' _ _ h h' =>
    obtain ⟨s, f, p, rfl⟩ := h
    obtain ⟨s', f', p', rfl⟩ := h'
    refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
      simp [Finset.sum_add_distrib]⟩
    by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
    exacts [convex_measure_prop_lem_1346 (p χ v) (p' χ v'), p χ v, p' χ v', ((Finset.mem_union.1 u).elim v v').elim]
variable (D μ₀) in
def PolynomialRingsNs1248 : Subalgebra ℂ (IsPolynomialRingsEqPred490 n ℂ → ℂ) where
  carrier := {F | ∃ f ∈ IsSubmoduleAbsExistsPred44 D μ₀ 0, ∀ μ B, IsFrame D μ₀ μ B → f B = F μ}
  mul_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, (matrix_linear_eq_zero_lem_722 a a' :), fun μ B u => congrArg₂ (· * ·) (h μ B u) (h' μ B u)⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, add_mem a a', fun μ B u => congrArg₂ (· + ·) (h μ B u) (h' μ B u)⟩
  algebraMap_mem' := fun c => ⟨_, submodule_mem_lem_178 (complex_analytic_eq_lem_100 c), fun _ _ _ => rfl⟩
theorem complex_analytic_mem_lem_150 (h : NormMatrixDetStruct D μ₀ k χ f) : NormMatrixDetStruct D.IsWittSubspaceLePred2 μ₀ k χ f := ⟨h.1, h.2, h.3, h.4⟩
theorem complex_analytic_mem_lem_54 (h : F ∈ PolynomialRingsNs1248 D μ₀) : F ∈ IsNormAbsExistsPred8 D.IsWittSubspaceLePred2 μ₀ := by
  obtain ⟨f, a, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := sum_exists_lem_50 a
  exact ⟨0, s, g, fun χ o => ⟨complex_analytic_mem_lem_150 (p χ o), fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, fun μ B u => Eq.congr_left ((h μ B u).symm.trans (Finset.sum_apply _ _ _))⟩
theorem complex_analytic_eq_lem_704 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : E → IsPolynomialRingsEqPred490 n ℂ} {L : E → MatrixLinearNs718 D μ₀} {v : E} (h : F ∈ PolynomialRingsNs1248 D μ₀)
    (a : AnalyticAt ℂ L v) (e : ∀ᶠ w in 𝓝 v, IsFrame D μ₀ (ν w) (L w)) : AnalyticAt ℂ (fun w => F (ν w)) v := by
  obtain ⟨f, m, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := sum_exists_lem_50 m
  refine AnalyticAt.congr (f := fun w => ∑ χ ∈ s, g χ (L w)) (Finset.analyticAt_fun_sum s fun χ t => analyticWithinAt_univ.1 ?_)
    (e.mono fun w t => (Finset.sum_apply _ _ _).symm.trans (h _ _ t))
  exact (((p χ t).holo _ ⟨_, e.self_of_nhds⟩).comp (s := {w | IsFrame D μ₀ (ν w) (L w)}) a.analyticWithinAt
    fun w t => ⟨_, t⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds e)
variable (c : CoreArithmeticNs2664 D μ₀)
include c
theorem complex_analytic_exists_lem_34 (h : f ∈ IsSubmoduleAbsExistsPred44 D μ₀ 0) : ∃ F ∈ PolynomialRingsNs1248 D μ₀, ∀ μ B, IsFrame D μ₀ μ B → f B = F μ := by
  choose! B₁ h₁ using c.ex
  have k : ∀ μ B, IsFrame D μ₀ μ B → f B = f (B₁ μ) := fun μ B u => by
    obtain ⟨s, g, p, rfl⟩ := sum_exists_lem_50 h
    obtain ⟨t, d, rfl⟩ := c.two μ _ _ (h₁ μ u.1) u
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun χ v => (mul_one _).symm.trans ((p χ v).wt μ _ (h₁ μ u.1) t d)
  exact ⟨_, ⟨f, h, k⟩, k⟩
theorem complex_analytic_eq_lem_254 (u : IsMatrixLinearEqPred634 D μ₀ b) (h : NormMatrixDetStruct D μ₀ k χ f) : NormMatrixDetStruct D μ₀ k χ (f ∘ PolynomialRingsNs8.matrix_linear_eq_lem_120 (matrixMatrixDef_14 b)) :=
  mk ⟨(matrix_linear_eq_lem_4790 h).holo.comp (fun B _ => (matrix_linear_eq_of_matrix_lem_658 _ B).analyticWithinAt) fun _ => matrix_linear_mem_lem_1334 u,
    fun B m g d => (congrArg (f · * _) (matrix_det_ne_zero_lem_82 _)).trans ((matrix_linear_eq_lem_4790 h).wt _ (matrix_linear_mem_lem_1334 u m) g d), fun s v B m =>
      (congrArg f (by rw [PolynomialRingsNs8.submodule_eq_lem_418, PolynomialRingsNs8.submodule_eq_lem_418, det_ne_zero_lem_128 u v])).trans ((matrix_linear_eq_lem_4790 h).index s v _ (matrix_linear_mem_lem_1334 u m))⟩ fun μ B m => by
    obtain ⟨C, N, g⟩ := h.submodule_mem_lem_284 μ B m
    refine ⟨|C| * matrix_linear_le_lem_4 b ^ N, N, fun a w => ?_⟩
    show ‖f (PolynomialRingsNs8.matrix_linear_eq_lem_120 (matrixMatrixDef_14 b) (PolynomialRingsNs8.matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B))‖ ≤ _
    rw [PolynomialRingsNs8.submodule_eq_lem_418, ← matrix_eq_lem_156, mul_assoc, ← mul_pow, mul_comm (matrix_linear_le_lem_4 b)]
    have p := zero_le_one.trans (abs_le_lem_1016 (a * b))
    exact (g _ (c.grp a b w u).1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ p (core_arithmetic_le_lem_6694 a b) N) (pow_nonneg p N) (abs_nonneg C))
theorem complex_analytic_mem_lem_68 {Γ : Subgroup (matrixLinearDef_768 n)} (A : SchemesCurvesGaloisNs D μ₀ Γ) {γ} (u : γ ∈ Γ) (h : F ∈ PolynomialRingsNs1248 D μ₀) :
    (fun μ => F (artinGaloisDef_1108 ℂ γ *ᵥ μ)) ∈ PolynomialRingsNs1248 D μ₀ := by
  obtain ⟨f, m, h⟩ := h
  have a : IsMatrixLinearEqPred634 D μ₀ (artinGaloisDef_1108 ℝ γ⁻¹) := A.1 _ (inv_mem u)
  refine ⟨_, matrix_linear_eq_lem_3138 (LinearMap.funLeft ℂ ℂ (PolynomialRingsNs8.matrix_linear_eq_lem_120 (matrixMatrixDef_14 (artinGaloisDef_1108 ℝ γ⁻¹)))) (fun _ _ v => submodule_mem_lem_178 (complex_analytic_eq_lem_254 c a v)) m, fun μ B v => h (artinGaloisDef_1108 ℂ γ *ᵥ μ)
    (PolynomialRingsNs8.matrix_linear_eq_lem_120 (matrixMatrixDef_14 (artinGaloisDef_1108 ℝ γ⁻¹)) B) (matrix_det_ne_zero_lem_24 (core_arithmetic_eq_of_matrix_lem_304 a.2.1) (det_ne_zero_lem_180 a) (matrix_eq_lem_1366 γ ▸ matrix_linear_mem_lem_2130 (A.1 γ u) v.1) ?_)⟩
  rwa [matrix_eq_lem_1366, mulVec_mulVec, (matrix_linear_eq_lem_8980 (R := ℂ) γ).2, one_mulVec]
variable {σ : MvPolynomial (Fin n × Fin (matrixLinearDef_510 D μ₀)) ℂ} {q : ℕ}
omit c in
def coreArithmeticDef_584 (σ : MvPolynomial (Fin n × Fin (matrixLinearDef_510 D μ₀)) ℂ) (B : MatrixLinearNs718 D μ₀) : ℂ := MvPolynomial.eval (fun p => B p.1 p.2) σ
theorem complex_analytic_eq_lem_236 (d : ∀ μ B, IsFrame D μ₀ μ B → coreArithmeticDef_584 σ B ≠ 0) {s} (u : s ∈ G D ℂ 2) {B} (m : IsFrame D μ₀ μ B) :
    coreArithmeticDef_584 σ (PolynomialRingsNs8.matrix_linear_eq_lem_120 (nu_2 D s) B) = coreArithmeticDef_584 σ B := by
  obtain ⟨p, e⟩ : ∃ p : Polynomial ℂ, ∀ t, p.eval t = coreArithmeticDef_584 σ (PolynomialRingsNs8.matrix_linear_eq_lem_120 (nu_2 D (t • s)) B) :=
    ⟨σ.eval₂ Polynomial.C fun i => .C (B i.1 i.2) + .X * .C (PolynomialRingsNs8.matrix_linear_eq_lem_120 (ad D.L ℂ s) B i.1 i.2), fun t => by
      rw [MvPolynomial.polynomial_eval_eval₂, show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ from
        RingHom.ext fun _ => Polynomial.eval_C]
      refine congrArg (fun x => MvPolynomial.eval x σ) (funext fun i => ?_)
      simp [PolynomialRingsNs8.matrix_linear_eq_lem_120, nu_2, matrix_linear_eq_zero_lem_1314, transpose_add, Matrix.add_mul, mul_comm t]⟩
  have := Polynomial.eq_C_of_degree_le_zero (p := p) (not_lt.1 fun l => (exists_root l).elim fun t r =>
    d _ _ (c.matrix_linear_mem_lem_1902 ((G D ℂ 2).smul_mem t u) m) ((e t).symm.trans r))
  have e1 := e 1
  have e0 := e 0
  rw [this, Polynomial.eval_C] at e1 e0
  rw [one_smul] at e1
  rw [← e1, e0, zero_smul, matrix_linear_mem_lem_1738, PolynomialRingsNs8.submodule_eq_lem_66]
theorem complex_analytic_mem_of_det_lem (d1 : ∀ B g, coreArithmeticDef_584 σ (coreArithmeticDef_2634 B g) = g.det ^ q * coreArithmeticDef_584 σ B) (d : ∀ μ B, IsFrame D μ₀ μ B → coreArithmeticDef_584 σ B ≠ 0) (h : f ∈ IsSubmoduleAbsExistsPred44 D μ₀ k) :
    f ^ q * coreArithmeticDef_584 σ ^ k ∈ IsSubmoduleAbsExistsPred44 D μ₀ 0 := by
  refine matrix_linear_eq_lem_3138 (LinearMap.mulRight ℂ (coreArithmeticDef_584 σ ^ k)) (fun χ f h => submodule_mem_lem_178 (χ := χ) (mk ⟨h.holo.mul fun B _ => (AnalyticAt.pow ?_ k).analyticWithinAt,
    fun B m g z => ?_, fun s v B ⟨μ, m⟩ => ?_⟩ fun μ B m => (convexMeasureDef_860 D μ₀).mul_mem (h.submodule_mem_lem_284 μ B m) (pow_mem (matrix_linear_mem_of_coeff_lem (R := convexMeasureDef_860 D μ₀)
      (a := fun a (p : Fin n × Fin (matrixLinearDef_510 D μ₀)) => PolynomialRingsNs8.matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B p.1 p.2) (fun i => ?_) σ) k))) (abs_sum_exists_lem_14 h q)
  · exact AnalyticAt.comp (g := fun x => MvPolynomial.eval x σ) (f := fun (B : MatrixLinearNs718 D μ₀) p => B p.1 p.2)
      (AnalyticOnNhd.eval_mvPolynomial σ _ (mem_univ _)) (AnalyticAt.pi fun i => matrix_linear_eq_lem_4970 B i.1 i.2)
  · show f _ * coreArithmeticDef_584 σ _ ^ k * _ = f B * coreArithmeticDef_584 σ B ^ k
    rw [d1, ← (matrix_linear_eq_lem_4790 h).wt B m g z]; ring
  · show f _ * coreArithmeticDef_584 σ _ ^ k = _ * (f B * coreArithmeticDef_584 σ B ^ k)
    rw [complex_analytic_eq_lem_236 c d v m, (matrix_linear_eq_lem_4790 h).index s v B ⟨μ, m⟩, mul_assoc]
  · have : (fun a : CoreArithmeticNs1920 n ℝ => PolynomialRingsNs8.matrix_linear_eq_lem_120 (matrixMatrixDef_14 a) B i.1 i.2) = ∑ j, fun a : CoreArithmeticNs1920 n ℝ => (a j i.1 : ℂ) * B j i.2 := funext fun a => by
      rw [Finset.sum_apply]; rfl
    refine this ▸ sum_mem fun j _ => (convexMeasureDef_860 D μ₀).mul_mem (x := fun a => (a j i.1 : ℂ)) (y := algebraMap ℂ _ (B j i.2))
      ⟨1, 1, fun a _ => ?_⟩ ((convexMeasureDef_860 D μ₀).algebraMap_mem _)
    simpa using core_arithmetic_le_lem_4752 a j i.1
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94)
variable {Γ Λ : Subgroup (matrixLinearDef_768 n)} {A W : Set (IsPolynomialRingsEqPred490 n ℂ)}
omit c in
theorem complex_analytic_mem_lem_74 (a : SchemesCurvesGaloisNs D μ₀ Γ) (h : IsComplexAnalyticMemPred2 D W) : IsComplexAnalyticMemPred2 D (IsNormAbsLtPred Γ W) := fun s u _ ⟨γ, v, p, w, e⟩ => ⟨γ, v, _, h s u p w, by
  rw [e, mulVec_mulVec, mulVec_mulVec, ← matrix_eq_lem_1366]
  exact congrArg (· *ᵥ p) (det_ne_zero_lem_128 (a.1 γ v) (submodule_mem_lem_122 u)).symm⟩
omit c in
theorem combinatorics_graph_le_lem_2460 (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) {s} (u : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  obtain ⟨J, v, t, a, b, c, (rfl : μ = mvpolyPolyMvpolyDef_246 D J v t)⟩ := connectedComponentIn_subset _ _ m
  rw [matrix_linear_mem_lem_1754 c u, matrix_linear_eq_lem_13404 a b c, matrix_linear_eq_lem_13404 a b (add_mem u c)]
  abel
theorem IsSuppAbsLePred (d1 : ∀ B g, coreArithmeticDef_584 σ (coreArithmeticDef_2634 B g) = g.det ^ q * coreArithmeticDef_584 σ B)
    (d : ∀ μ B, IsFrame D μ₀ μ B → coreArithmeticDef_584 σ B ≠ 0) {s : Finset (IsPolynomialRingsEqPred490 n ℚ)} {f : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ} (h : ∀ χ ∈ s, IsForm D μ₀ Γ k χ (f χ)) :
    ∃ ψ ∈ PolynomialRingsNs1248 D μ₀, ∀ μ B, IsFrame D μ₀ μ B → ψ μ = (∑ χ ∈ s, f χ B) ^ q * coreArithmeticDef_584 σ B ^ k :=
  (complex_analytic_exists_lem_34 c (complex_analytic_mem_of_det_lem c d1 d (sum_mem fun χ u => submodule_mem_lem_178 (matrix_linear_eq_lem_13388 (h χ u))))).imp fun _ u =>
    ⟨u.1, fun μ B v => by rw [← u.2 μ B v, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply]⟩
theorem gen (convexMeasureDef_320 : IsMatrixExistsPred116) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) {G : ComplexAnalyticNs6.CoreArithmeticNs1034} {ν : ComplexAnalyticNs6.complexAnalyticDef_90 G → IsPolynomialRingsEqPred490 n ℂ} (k : MatrixLinearSpanNs2 D μ₀ Γ A (PolynomialRingsNs1248 D μ₀) ν) (artinGaloisDef_260 : IsArtinGaloisExistsPred448)
    (q0 : 0 < q) (d1 : ∀ B g, coreArithmeticDef_584 σ (coreArithmeticDef_2634 B g) = g.det ^ q * coreArithmeticDef_584 σ B)
    (d : ∀ μ B, IsFrame D μ₀ μ B → coreArithmeticDef_584 σ B ≠ 0) (ne : A.Nonempty) (us : IsComplexAnalyticMemPred2 D A) (a : SchemesCurvesGaloisNs D μ₀ Λ) :
    MatrixLinearNs2372.F.Subvariety (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Λ) (OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Λ) A) := by
  obtain ⟨Λ', le, a', -⟩ := (artinGaloisDef_260 n D μ₀ h₀).2.2 Λ Γ a k.ar
  have matrix_linear_le_lem_368 := up (fun _ u _ => complex_analytic_mem_lem_68 c a u) a a' (le.trans inf_le_left) 
    (ideal_prime_eq_zero_lem (fun _ u _ => complex_analytic_mem_lem_68 c k.ar u) convexMeasureDef_320 mvpolyPolyIdealDef_138 h₀ k a' (le.trans inf_le_right))
  have z : ∀ Y, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Λ) Y → ¬ OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Λ) A ⊆ Y →
      ∃ ψ ∈ PolynomialRingsNs1248 D μ₀, (∃ v ∈ G.X, ψ (ν v) ≠ 0) ∧ ∀ p ∈ Y, ψ p = 0 := fun Y y u => by
    obtain ⟨_, ⟨p, w, r⟩, u⟩ := not_subset.1 u
    obtain ⟨F, ⟨j, s, f, f1, linear_recurrence_eq_lem_96⟩, f2, linear_recurrence_eq_lem_228⟩ := (linear_recurrence_iff_lem_94.1 y).2 p (k.im.2.2 w) fun i => u ((c.IsAbsExistsPred14 a y).le ⟨p, i, r⟩)
    obtain ⟨ψ, p1, p2⟩ := IsSuppAbsLePred c d1 d fun χ i => (f1 χ i).1
    replace p2 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ψ μ = 0 ↔ F μ = 0 := fun μ m => by
      obtain ⟨B, b⟩ := c.ex μ m
      simp [p2 μ B b, linear_recurrence_eq_lem_96 μ B b, d μ B b, q0.ne']
    obtain ⟨v, i, rfl⟩ := k.im.2.1.ge w
    exact ⟨ψ, p1, ⟨v, i, mt (p2 _ (k.im.2.2 w)).1 f2⟩, fun p i => (p2 p ((linear_recurrence_iff_lem_94.1 y).1 i)).2 (linear_recurrence_eq_lem_228 p i)⟩
  rw [complex_analytic_eq_lem_6 us] at z ⊢
  refine ⟨(c.artin_galois_prop_of_prime_lem_46 a _).2 ⟨((mvpolyPolyIdealDef_138 n D.IsWittSubspaceLePred2 μ₀ h₀ Λ a).1 _).2 ⟨linear_recurrence_iff_lem_94.2 ⟨fun _ ⟨γ, u, p, w, e⟩ => e ▸ matrix_exists_lem_68 a u (k.im.2.2 w), fun q m y =>
    (matrix_linear_le_lem_368 q m y).imp fun F u => ⟨complex_analytic_mem_lem_54 u.1, u.2⟩⟩, (complex_analytic_eq_lem_6 submodule_eq_zero_lem_26).trans complex_analytic_eq_lem_380⟩, (complex_analytic_eq_lem_6 (complex_analytic_mem_lem_74 a us)).trans complex_analytic_eq_lem_380⟩, ne.mono complex_analytic_subset_lem_8,
      fun Y Z y y' u => by_contra fun t => ?_⟩
  obtain ⟨ψ, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := z Y y fun i => t (.inl i)
  obtain ⟨ψ', p1', p2', h_step_hyp_10954⟩ := z Z y' fun i => t (.inr i)
  obtain ⟨v, i, j⟩ := IsCoreArithmeticEqPred2 G.op k.im.1.isPreconnected (k.matrix_linear_eq_lem_6810 ψ p1) (k.matrix_linear_eq_lem_6810 ψ' p1') p2 p2'
  exact j (mul_eq_zero.2 ((u (complex_analytic_subset_lem_8 (k.im.2.1.le ⟨v, i, rfl⟩))).imp (core_arithmetic_ne_zero_lem_70 _) (h_step_hyp_10954 _)))
end MixedShimura.Sc
