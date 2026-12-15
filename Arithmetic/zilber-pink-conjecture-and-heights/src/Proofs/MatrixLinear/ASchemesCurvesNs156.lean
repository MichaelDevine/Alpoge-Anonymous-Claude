import Proofs.MatrixLinear.ASubmoduleMatrixMem

set_option autoImplicit false

noncomputable section
namespace PureShimura.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure SchemesCurvesNs156 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : Prop where
  tr : ∀ x y, κ x y = LinearMap.trace ℝ G (ad x * ad y)
  sq : ∀ x, θ (θ x) = x
  lie : ∀ x y, θ ⁅x, y⁆ = ⁅θ x, θ y⁆
  iso : ∀ x y, κ (θ x) y = κ x (θ y)
  pos : ∀ x, x ≠ 0 → κ x (θ x) < 0
def CoreArithmeticNs2378 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : G →ₗ[ℝ] G →ₗ[ℝ] ℝ := -κ.compl₂ θ

namespace SchemesCurvesNs156
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G}
theorem ideal_eq_lem_78 (x y : G) : CoreArithmeticNs2378 κ θ x y = -κ x (θ y) := rfl
variable (C : SchemesCurvesNs156 κ θ)
include C
theorem symm (x y : G) : κ x y = κ y x := by rw [C.tr, C.tr, LinearMap.trace_mul_comm]
theorem core_arithmetic_eq_lem_90 (a x y : G) : κ ⁅a, x⁆ y = -κ x ⁅a, y⁆ := by
  rw [C.tr, C.tr]
  exact LieModule.traceForm_apply_lie_apply' ℝ G G a x y
theorem matrix_linear_eq_lem_10102 (x y : G) : CoreArithmeticNs2378 κ θ x y = CoreArithmeticNs2378 κ θ y x := by rw [ideal_eq_lem_78, ideal_eq_lem_78, C.symm, C.iso]
theorem matrix_linear_eq_lem_3416 (x y : G) : CoreArithmeticNs2378 κ θ (θ x) (θ y) = CoreArithmeticNs2378 κ θ x y := by rw [ideal_eq_lem_78, ideal_eq_lem_78, C.iso, C.sq]
theorem ideal_eq_zero_lem_16 (a x y : G) : CoreArithmeticNs2378 κ θ ⁅a, x⁆ y = -CoreArithmeticNs2378 κ θ x ⁅θ a, y⁆ := by rw [ideal_eq_lem_78, ideal_eq_lem_78, C.core_arithmetic_eq_lem_90, C.lie, C.sq]
theorem combinatorics_graph_lt_lem {x : G} (h : x ≠ 0) : 0 < CoreArithmeticNs2378 κ θ x x := neg_pos.2 (C.pos x h)
theorem complex_analytic_le_lem_20 (x : G) : 0 ≤ CoreArithmeticNs2378 κ θ x x := (eq_or_ne x 0).elim (fun e => by simp [e]) fun h => (C.combinatorics_graph_lt_lem h).le
theorem core_arithmetic_eq_zero_lem_608 {x : G} (h : CoreArithmeticNs2378 κ θ x x = 0) : x = 0 := by_contra fun n => (C.combinatorics_graph_lt_lem n).ne' h
theorem core_arithmetic_le_lem (x y : G) : CoreArithmeticNs2378 κ θ x y ^ 2 ≤ CoreArithmeticNs2378 κ θ x x * CoreArithmeticNs2378 κ θ y y := by
  have := discrim_le_zero (a := CoreArithmeticNs2378 κ θ x x) (b := 2 * CoreArithmeticNs2378 κ θ x y) (c := CoreArithmeticNs2378 κ θ y y) fun t => by
    have := C.complex_analytic_le_lem_20 (t • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, C.matrix_linear_eq_lem_10102 y x] at this
    linarith
  rw [discrim] at this
  linarith
theorem matrix_linear_eq_lem_7938 {h x : G} {c : ℝ} (p : θ h = -h) (e : ⁅h, x⁆ = c • x) : ⁅h, θ x⁆ = -c • θ x := by
  have := congrArg θ e
  rw [C.lie, p, neg_lie, map_smul] at this
  rw [neg_smul, ← this, neg_neg]
theorem matrix_linear_eq_zero_lem_1342 {h x y : G} {a b : ℝ} (p : θ h = -h) (hx : ⁅h, x⁆ = a • x) (hy : ⁅h, y⁆ = b • y) (n : a ≠ b) :
    CoreArithmeticNs2378 κ θ x y = 0 := by
  have := C.ideal_eq_zero_lem_16 h x y
  simp only [p, hx, hy, neg_lie, map_neg, map_smul, LinearMap.smul_apply, smul_eq_mul, neg_neg] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left n
theorem matrix_linear_le_lem_48 {e u : G} (h : ⁅e, u⁆ = 0) : 0 ≤ CoreArithmeticNs2378 κ θ ⁅(-4 : ℝ) • ⁅e, θ e⁆, u⁆ u := by
  rw [smul_lie, lie_lie, h, lie_zero, sub_zero, map_smul, LinearMap.smul_apply, C.ideal_eq_zero_lem_16, smul_eq_mul]
  linarith [C.complex_analytic_le_lem_20 ⁅θ e, u⁆]

@[reducible] def matrix_linear_prop_of_matrix_lem : InnerProductSpace.Core ℝ G where
  inner x y := CoreArithmeticNs2378 κ θ x y
  conj_inner_symm x y := C.matrix_linear_eq_lem_10102 y x
  re_inner_nonneg := C.complex_analytic_le_lem_20
  add_left x y z := by simp
  smul_left x y r := by simp
  definite _ := C.core_arithmetic_eq_zero_lem_608

variable [FiniteDimensional ℝ G]
theorem matrix_eq_lem_1490 {h : G} (p : θ h = -h) : IsSubmoduleEqPred26 h := by
  letI := C.matrix_linear_prop_of_matrix_lem.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.matrix_linear_prop_of_matrix_lem.toCore
  exact orthogonal_eq_bot_iff.1 (LinearMap.IsSymmetric.orthogonalComplement_iSup_eigenspaces_eq_bot (T := ad h)
    fun x y => (C.ideal_eq_zero_lem_16 h x y).trans (by rw [p, neg_lie, map_neg, neg_neg]; rfl))

theorem proj (S : Submodule ℝ G) (x : G) : ∃ r ∈ S, ∀ u ∈ S, CoreArithmeticNs2378 κ θ u (x - r) = 0 := by
  letI := C.matrix_linear_prop_of_matrix_lem.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.matrix_linear_prop_of_matrix_lem.toCore
  obtain ⟨r, a, z, b, rfl⟩ := S.exists_add_mem_mem_orthogonal x
  exact ⟨r, a, fun u h => by rw [add_sub_cancel_left]; exact b u h⟩

theorem mvpoly_poly_lin_indep_le_lem (x y : G) : CoreArithmeticNs2378 κ θ ⁅x, y⁆ ⁅x, y⁆ ≤ CoreArithmeticNs2378 κ θ x x * CoreArithmeticNs2378 κ θ y y := by
  letI := C.matrix_linear_prop_of_matrix_lem.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.matrix_linear_prop_of_matrix_lem.toCore
  let b := stdOrthonormalBasis ℝ G
  have e : CoreArithmeticNs2378 κ θ x x = ∑ i, inner ℝ ⁅θ x, b i⁆ ⁅θ x, b i⁆ := by
    rw [ideal_eq_lem_78, C.tr, LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => neg_eq_iff_eq_neg.2 ((C.matrix_linear_eq_lem_10102 _ _).trans (C.ideal_eq_zero_lem_16 _ _ _))
  rw [e, Finset.sum_mul]
  refine (b.sum_inner_mul_inner ⁅x, y⁆ ⁅x, y⁆).ge.trans (Finset.sum_le_sum fun i _ => ?_)
  have := C.core_arithmetic_le_lem y ⁅θ x, b i⁆
  show CoreArithmeticNs2378 κ θ _ _ * CoreArithmeticNs2378 κ θ _ _ ≤ CoreArithmeticNs2378 κ θ _ _ * _
  rw [C.matrix_linear_eq_lem_10102 (b i), C.ideal_eq_zero_lem_16]
  linarith
end SchemesCurvesNs156

theorem polynomial_rings_frequently_of_mvpoly_poly_lem [FiniteDimensional ℝ G] {h : G} {S P : Submodule ℝ G} (d : IsSubmoduleEqPred26 h) (s : MatrixLinearNs1204 h S)
    (H : ∀ (c : ℝ), ∀ x ∈ S, x ≠ 0 → ⁅h, x⁆ = c • x → x ∈ P) : S ≤ P := wittSubspaceDef_564 d s fun c x a b => by
  by_cases n : x = 0
  exacts [n ▸ P.zero_mem, H c x a n b]

theorem primeCardDef {w a b c : G} (ha : ⁅w, a⁆ = (2 : ℝ) • a) (hb : ⁅w, b⁆ = (-2 : ℝ) • b) (hc : ⁅w, c⁆ = 0)
    (h : a + b + c = 0) : a = 0 ∧ c = 0 := by
  have h1 := congrArg (⁅w, ·⁆) h
  have h2 := congrArg (⁅w, ·⁆) h1
  simp only [lie_add, ha, hb, hc, lie_zero, lie_smul] at h1 h2
  exact ⟨by linear_combination (norm := module) (1 / 4 : ℝ) • h1 + (1 / 8 : ℝ) • h2,
    by linear_combination (norm := module) h - (1 / 4 : ℝ) • h2⟩

structure Or (θ : G →ₗ[ℝ] G) (y : G) {r : ℕ} (e : Fin r → G) : Prop where
  complexAnalyticDef_42 : ∀ i j, ⁅e i, e j⁆ = 0
  coreArithmeticDef_570 : ∀ i j, i ≠ j → ⁅e i, θ (e j)⁆ = 0
  IsCombinatoricsGraphLtPred14 : ∀ i, ⁅y - ∑ j, (e j + θ (e j)), e i⁆ = 0
  he : ∀ i, ⁅complexAnalyticDef_2 e (θ ∘ e) i, e i⁆ = (2 : ℝ) • e i
structure MatrixLinearNs2362 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y : G) (p : ∀ r, (Fin r → G) → Prop) : Prop extends SchemesCurvesNs156 κ θ where
  fix : θ y = y
  cen : ∀ v, θ v = v → ⁅y, v⁆ = 0
  spec : ∀ H, θ H = -H → ∃ (r : ℕ) (e : Fin r → G) (l : Fin r → ℝ), StrictAnti l ∧ (∀ i, 0 < l i ∧ e i ≠ 0) ∧ p r e ∧
    Or θ y e ∧ H = MatrixLinearNs718.mvpoly_poly_lin_indep_le_lem e (θ ∘ e) l
structure CoreArithmeticNs1322 (θ : G →ₗ[ℝ] G) (y E w : G) : Prop where
  eq : w = (-4 : ℝ) • ⁅E, θ E⁆
  top : ⁅w, E⁆ = (2 : ℝ) • E
  mid : ⁅w, y - (E + θ E)⁆ = 0
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ (c : ℝ) (x : G), 2 < |c| → ⁅w, x⁆ = c • x → x = 0

section
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y E w N : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ} {e : Fin r → G}

theorem Or.matrix_linear_ne_zero_lem_6 (O : Or θ y e) (i j : Fin r) : ⁅complexAnalyticDef_2 e (θ ∘ e) i, e j⁆ = (if i = j then (2 : ℝ) else 0) • e j := by
  split_ifs with n
  · exact n ▸ O.he i
  · rw [zero_smul]
    exact matrix_linear_eq_zero_lem_696 (O.complexAnalyticDef_42 i j) (by rw [← lie_skew, Function.comp_apply, O.coreArithmeticDef_570 j i (Ne.symm n), neg_zero])
theorem Or.artin_galois_eq_lem_7136 (O : Or θ y e) (l : Fin r → ℝ) (j : Fin r) : ⁅MatrixLinearNs718.mvpoly_poly_lin_indep_le_lem e (θ ∘ e) l, e j⁆ = (2 * l j) • e j := by
  simpa [mul_comm] using MatrixLinearNs718.sum_eq_lem_1654 (fun i => O.matrix_linear_ne_zero_lem_6 i j) l
theorem Or.tensorLiouvilleDef_8 (O : Or θ y e) (s : Finset (Fin r)) (a b : Fin r → ℝ) :
    (-4 : ℝ) • ⁅∑ i ∈ s, a i • e i, θ (∑ i ∈ s, b i • e i)⁆ = ∑ i ∈ s, (a i * b i) • complexAnalyticDef_2 e (θ ∘ e) i := by
  rw [sum_lie, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum, lie_sum, Finset.sum_eq_single_of_mem i hi fun j _ n => by simp [O.coreArithmeticDef_570 i j n.symm]]
  simp only [map_smul, smul_lie, lie_smul, complexAnalyticDef_2, Function.comp_apply]
  module
theorem Or.tensorLiouvilleDef_12 (P : MatrixLinearNs2362 κ θ y p) (O : Or θ y e) (i : Fin r) : ⁅complexAnalyticDef_2 e (θ ∘ e) i, y - ∑ j, (e j + θ (e j))⁆ = 0 := by
  have := congrArg θ (O.IsCombinatoricsGraphLtPred14 i)
  simp only [P.lie, map_sub, map_sum, map_add, P.fix, P.sq, map_zero, add_comm (θ _)] at this
  exact matrix_linear_eq_zero_lem_696 (by rw [← lie_skew, O.IsCombinatoricsGraphLtPred14, neg_zero]) (by rw [← lie_skew, Function.comp_apply, this, neg_zero])

def matrixDef_200 (y N : G) : G := (2 : ℝ) • ⁅N, y⁆
def CoreArithmeticNs100 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y w : G) (c : ℝ) : Set G :=
  {N | N ∈ ev w 2 ∧ ∀ u ∈ ev w 2, c * CoreArithmeticNs2378 κ θ u u ≤ CoreArithmeticNs2378 κ θ ⁅matrixDef_200 y N, u⁆ u}
def CombinatoricsGraphNs80 (U : Submodule ℝ G) : Set G := {N | ∀ u ∈ U, ∃ v, u = ⁅N, ⁅N, v⁆⁆}

theorem CoreArithmeticNs1322.matrixLinearDef_184 (T : CoreArithmeticNs1322 θ y E w) {u v : G} (a : u ∈ ev w 2) (b : v ∈ ev w 2) : ⁅u, v⁆ = 0 :=
  T.matrix_linear_mem_of_mvpoly_poly_lem_134 _ _ (by norm_num) (matrix_linear_eq_zero_lem_378 (submodule_matrix_mem_lem_30.1 a) (submodule_matrix_mem_lem_30.1 b))

variable (P : MatrixLinearNs2362 κ θ y p) (T : CoreArithmeticNs1322 θ y E w)
include P T
theorem CoreArithmeticNs1322.mvpoly_poly_eq_lem_14 : θ w = -w := by rw [T.eq, map_smul, P.lie, P.sq, ← lie_skew, smul_neg]

theorem CoreArithmeticNs1322.convexMeasureDef_642 (h : N ∈ ev w 2) : ⁅N, y - (E + θ E)⁆ = 0 ∧ ⁅N, y⁆ = ⁅N, θ E⁆ := by
  have n := T.mvpoly_poly_eq_lem_14 P
  have a := P.cen (N + θ N) (by rw [map_add, P.sq, add_comm])
  have b := T.matrixLinearDef_184 (submodule_matrix_mem_lem_30.2 T.top) h
  have b' := congrArg θ b
  rw [P.lie, map_zero] at b'
  have m := T.mid.trans (zero_smul ℝ (y - (E + θ E))).symm
  have k := (primeCardDef (w := w) (a := ⁅y - (E + θ E), N⁆) (b := ⁅y - (E + θ E), θ N⁆) (c := ⁅E, θ N⁆ + ⁅θ E, N⁆)
    (by simpa only [zero_add] using matrix_linear_eq_zero_lem_378 m (submodule_matrix_mem_lem_30.1 h))
    (by simpa only [zero_add] using matrix_linear_eq_zero_lem_378 m (P.matrix_linear_eq_lem_7938 n (submodule_matrix_mem_lem_30.1 h)))
    (by rw [lie_add, matrix_linear_eq_zero_lem_378 T.top (P.matrix_linear_eq_lem_7938 n (submodule_matrix_mem_lem_30.1 h)), matrix_linear_eq_zero_lem_378 (P.matrix_linear_eq_lem_7938 n T.top) (submodule_matrix_mem_lem_30.1 h)]; simp) (by
      simp only [sub_lie, add_lie, lie_add, b, b'] at a ⊢
      linear_combination (norm := module) a)).1
  rw [← lie_skew, neg_eq_zero] at k
  refine ⟨k, ?_⟩
  rwa [lie_sub, lie_add, T.matrixLinearDef_184 h (submodule_matrix_mem_lem_30.2 T.top), zero_add, sub_eq_zero] at k

theorem CoreArithmeticNs1322.sum_le_lem_8 (h : N ∈ ev w 2) : θ (matrixDef_200 y N) = -matrixDef_200 y N ∧ ⁅matrixDef_200 y N, E⁆ = -N ∧ ⁅matrixDef_200 y N, y - (E + θ E)⁆ = 0 ∧
    ⁅w, matrixDef_200 y N⁆ = 0 := by
  obtain ⟨a, b⟩ := T.convexMeasureDef_642 P h
  have c := congrArg θ (T.convexMeasureDef_642 P (submodule_matrix_mem_lem_30.2 T.top)).1
  rw [P.lie, map_sub, map_add, P.fix, P.sq, add_comm, map_zero] at c
  have d := P.cen (N + θ N) (by rw [map_add, P.sq, add_comm])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← lie_skew, neg_eq_zero, add_lie] at d
    rw [matrixDef_200, map_smul, P.lie, P.fix, eq_neg_of_add_eq_zero_right d, smul_neg]
  · have := submodule_matrix_mem_lem_30.1 h
    rw [T.eq, smul_lie, ← lie_skew, ← lie_skew E, lie_neg] at this
    rw [matrixDef_200, b, smul_lie, lie_lie, T.matrixLinearDef_184 h (submodule_matrix_mem_lem_30.2 T.top), lie_zero]
    linear_combination (norm := module) (-1 / 2 : ℝ) • this
  · rw [matrixDef_200, b, smul_lie, lie_lie, a, c]
    simp
  · rw [matrixDef_200, b, lie_smul, matrix_linear_eq_zero_lem_378 (submodule_matrix_mem_lem_30.1 h) (P.matrix_linear_eq_lem_7938 (T.mvpoly_poly_eq_lem_14 P) T.top)]
    simp

theorem CoreArithmeticNs1322.tensor_liouville_prop_lem_2 : (-2 : ℝ) • E ∈ CoreArithmeticNs100 κ θ y w 2 := ⟨smul_mem _ _ (submodule_matrix_mem_lem_30.2 T.top), fun u hu => by
  have : matrixDef_200 y ((-2 : ℝ) • E) = w := by
    rw [matrixDef_200, smul_lie, (T.convexMeasureDef_642 P (submodule_matrix_mem_lem_30.2 T.top)).2, T.eq]
    module
  rw [this]
  simp [submodule_matrix_mem_lem_30.1 hu]⟩

variable [FiniteDimensional ℝ G]
theorem CoreArithmeticNs1322.split {c : ℝ} (c0 : 0 ≤ c) (h : N ∈ CoreArithmeticNs100 κ θ y w c) : ∃ (r : ℕ) (e : Fin r → G) (t : Fin r → ℝ), p r e ∧ Or θ y e ∧
    (∀ k, c ≤ 2 * (t k - 1) ∧ e k ≠ 0 ∧ e k ∈ ev w 2) ∧ E = ∑ k, e k ∧ N = ∑ k, (-2 * (t k - 1)) • e k ∧
    w = ∑ k, complexAnalyticDef_2 e (θ ∘ e) k ∧ matrixDef_200 y N = ∑ k, (t k - 1) • complexAnalyticDef_2 e (θ ∘ e) k ∧
    CoreArithmeticNs2378 κ θ (∑ k, (t k)⁻¹ • e k) (∑ k, (t k)⁻¹ • e k) ≤ CoreArithmeticNs2378 κ θ E E := by
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := T.sum_le_lem_8 P h.1
  have n : θ (w + matrixDef_200 y N) = -(w + matrixDef_200 y N) := by rw [map_add, T.mvpoly_poly_eq_lem_14 P, a1, neg_add]
  obtain ⟨r, e, t, -, t0, combinatorics_graph_eq_lem_5482, O, hH⟩ := P.spec _ n
  have lo : ∀ u ∈ ev w 2, (2 + c) * CoreArithmeticNs2378 κ θ u u ≤ CoreArithmeticNs2378 κ θ ⁅w + matrixDef_200 y N, u⁆ u := fun u hu => by
    simpa [submodule_matrix_mem_lem_30.1 hu, add_mul] using h.2 u hu
  have lo' : ∀ u ∈ ev w 2, u ≠ 0 → ∀ s : ℝ, ⁅w + matrixDef_200 y N, u⁆ = s • u → 2 + c ≤ s := fun u hu u0 s b =>
    le_of_mul_le_mul_right (by simpa [b, -add_lie] using lo u hu) (P.combinatorics_graph_lt_lem u0)
  have mvpolyPolyDef_862 : ∀ k, ⁅w + matrixDef_200 y N, e k⁆ = (2 * t k) • e k := fun k => hH ▸ O.artin_galois_eq_lem_7136 t k
  have e1 : E = ∑ k, e k := by
    let S := ⨆ s : {s : ℝ // 0 < s}, ev (w + matrixDef_200 y N) s
    have d1 : E - ∑ k, e k ∈ S := sub_mem (polynomial_rings_frequently_of_mvpoly_poly_lem (S := ev w 2) (P := S) (P.matrix_eq_lem_1490 n)
      (submodule_eq_lem_92 (by rw [lie_add, lie_self, polynomial_rings_le_lem_1128, add_zero]) 2) (fun s x a x0 b => mem_iSup_of_mem
        ⟨s, by linarith [lo' x a x0 s b]⟩ (submodule_matrix_mem_lem_30.2 b)) (submodule_matrix_mem_lem_30.2 T.top))
      (sum_mem fun k _ => mem_iSup_of_mem ⟨2 * t k, by linarith [(t0 k).1]⟩ (submodule_matrix_mem_lem_30.2 (mvpolyPolyDef_862 k)))
    have matrix_linear_le_lem_2040 : ∀ (x : G) (s : ℝ), s ≤ 0 → ⁅w + matrixDef_200 y N, x⁆ = s • x → S ≤ LinearMap.ker (CoreArithmeticNs2378 κ θ x) := fun x s a b =>
      iSup_le fun s' z hz => P.matrix_linear_eq_zero_lem_1342 n b (submodule_matrix_mem_lem_30.1 hz) (a.trans_lt s'.2).ne
    have polynomial_rings_le_lem_1078 : S ≤ LinearMap.ker ((CoreArithmeticNs2378 κ θ (E - ∑ k, e k)).comp θ) := iSup_le fun s z hz =>
      (P.matrix_linear_eq_lem_10102 _ _).trans (matrix_linear_le_lem_2040 _ _ (neg_nonpos.2 s.2.le) (P.matrix_linear_eq_lem_7938 n (submodule_matrix_mem_lem_30.1 hz)) d1)
    have core_arithmetic_le_lem_1400 : CoreArithmeticNs2378 κ θ _ _ = 0 := matrix_linear_le_lem_2040 ((y - ∑ j, (e j + θ (e j))) - (y - (E + θ E))) 0 le_rfl (by
      rw [lie_sub, add_lie _ _ (y - (E + θ E)), T.mid, a3, hH, MatrixLinearNs718.sum_eq_lem_1654 (m := 0) (by simpa [-lie_sub] using O.tensorLiouvilleDef_12 P)]
      simp) d1
    have core_arithmetic_le_lem_2942 : CoreArithmeticNs2378 κ θ _ (θ _) = 0 := polynomial_rings_le_lem_1078 d1
    rw [show y - ∑ j, (e j + θ (e j)) - (y - (E + θ E)) = (E - ∑ k, e k) + θ (E - ∑ k, e k) by
      rw [Finset.sum_add_distrib, map_sub, map_sum]; abel, map_add, LinearMap.add_apply, P.matrix_linear_eq_lem_10102 (θ _), core_arithmetic_le_lem_2942,
      add_zero] at core_arithmetic_le_lem_1400
    exact sub_eq_zero.1 (P.core_arithmetic_eq_zero_lem_608 core_arithmetic_le_lem_1400)
  have e2 : w = ∑ k, complexAnalyticDef_2 e (θ ∘ e) k := by simpa [-map_sum, ← e1, T.eq] using O.tensorLiouvilleDef_8 Finset.univ 1 1
  have matrix_linear_eq_lem_9940 : ∀ k, e k ∈ ev w 2 := fun k => submodule_matrix_mem_lem_30.2 (by simpa [e2, MatrixLinearNs718.mvpoly_poly_lin_indep_le_lem] using O.artin_galois_eq_lem_7136 1 k)
  have matrix_linear_eq_lem_662 : ∀ a : Fin r → ℝ, ⁅w + matrixDef_200 y N, ∑ k, a k • e k⁆ = ∑ k, (a k * (2 * t k)) • e k := fun a => by
    simp only [lie_sum, lie_smul, mvpolyPolyDef_862, smul_smul]
  refine ⟨r, e, t, combinatorics_graph_eq_lem_5482, O, fun k => ⟨by linarith [lo' _ (matrix_linear_eq_lem_9940 k) (t0 k).2 _ (mvpolyPolyDef_862 k)], (t0 k).2, matrix_linear_eq_lem_9940 k⟩, e1, ?_, e2, ?_, ?_⟩
  · have := matrix_linear_eq_lem_662 1
    simp only [Pi.one_apply, one_smul, one_mul, ← e1, add_lie, T.top, a2] at this
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, neg_mul, neg_smul, Finset.sum_neg_distrib, ← this, mul_one,
      ← Finset.smul_sum, ← e1]
    module
  · simp only [sub_smul, Finset.sum_sub_distrib, one_smul, ← e2]
    exact eq_sub_of_add_eq' hH
  · have k := lo (∑ k, (t k)⁻¹ • e k) (sum_mem fun k _ => smul_mem _ _ (matrix_linear_eq_lem_9940 k))
    rw [matrix_linear_eq_lem_662] at k
    simp only [mul_left_comm _ (2 : ℝ), fun k => inv_mul_cancel₀ (t0 k).1.ne', mul_one] at k
    rw [← Finset.smul_sum, ← e1, map_smul, LinearMap.smul_apply, smul_eq_mul] at k
    generalize ∑ k, (t k)⁻¹ • e k = v at k ⊢
    have := P.complex_analytic_le_lem_20 (E - v)
    simp only [map_sub, LinearMap.sub_apply, P.matrix_linear_eq_lem_10102 v E] at this
    nlinarith [P.complex_analytic_le_lem_20 v, P.core_arithmetic_le_lem E v, P.complex_analytic_le_lem_20 E]

theorem CoreArithmeticNs1322.combinatoricsGraphDef_306 {c : ℝ} (c0 : 0 < c) (h : N ∈ CoreArithmeticNs100 κ θ y w c) : N ∈ CombinatoricsGraphNs80 (ev w 2) := fun u hu => by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, -⟩ := T.split P c0.le h
  have k := O.tensorLiouvilleDef_8 Finset.univ (fun k => -2 * (t k - 1)) fun k => (-2 * (t k - 1))⁻¹
  rw [← a2] at k
  simp only [fun k => mul_inv_cancel₀ (by linarith [(a1 k).1] : -2 * (t k - 1) < 0).ne, one_smul, ← a3] at k
  have m := P.matrix_linear_eq_lem_7938 (T.mvpoly_poly_eq_lem_14 P) (x := ∑ k, (-2 * (t k - 1))⁻¹ • e k) (submodule_matrix_mem_lem_30.1 (sum_mem fun k _ =>
    smul_mem _ _ (a1 k).2.2))
  generalize θ (∑ k, (-2 * (t k - 1))⁻¹ • e k) = F at k m
  have linear_recurrence_eq_lem_486 := submodule_matrix_mem_lem_30.1 hu
  have linear_recurrence_eq_lem_500 := matrix_linear_eq_zero_lem_378 m linear_recurrence_eq_lem_486
  rw [← k, smul_lie, lie_lie] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  rw [T.matrixLinearDef_184 h.1 hu, lie_zero, sub_zero] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_320 : ⁅N, ⁅F, u⁆⁆ = (-1 / 2 : ℝ) • u := by linear_combination (norm := module) (-1 / 4 : ℝ) • linear_recurrence_eq_lem_486
  rw [linear_recurrence_eq_lem_320, lie_smul] at linear_recurrence_eq_lem_500
  have linear_recurrence_eq_lem_844 : ⁅N, ⁅F, ⁅F, u⁆⁆⁆ = (-1 / 2 : ℝ) • ⁅F, u⁆ := by linear_combination (norm := module) (-1 / 4 : ℝ) • linear_recurrence_eq_lem_500
  refine ⟨(4 : ℝ) • ⁅F, ⁅F, u⁆⁆, ?_⟩
  rw [lie_smul, linear_recurrence_eq_lem_844, lie_smul, lie_smul, linear_recurrence_eq_lem_320]
  module

theorem CoreArithmeticNs1322.tot_deg_ne_zero_lem_2 (h : N ∈ CoreArithmeticNs100 κ θ y w 0) (j : N ∈ CombinatoricsGraphNs80 (ev w 2)) : ∃ c, 0 < c ∧ N ∈ CoreArithmeticNs100 κ θ y w c := by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, polynomial_rings_le_lem_1128, -⟩ := T.split P le_rfl h
  obtain ⟨c, c0, hc⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (1 : ℝ)) (y := t) fun k =>
    lt_of_le_of_ne (by linarith [(a1 k).1]) fun q => (a1 k).2.1 (P.core_arithmetic_eq_zero_lem_608 (by
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := j _ (a1 k).2.2
      have : ⁅N, θ (e k)⁆ = 0 := by
        rw [a2, sum_lie]
        exact Finset.sum_eq_zero fun i _ => (eq_or_ne i k).elim (fun z => by simp [z, ← q]) fun z => by simp [O.coreArithmeticDef_570 i k z]
      rw [SchemesCurvesNs156.ideal_eq_lem_78]
      nth_rw 1 [core_arithmetic_eq_lem_15176]
      rw [P.core_arithmetic_eq_lem_90, this, map_zero, neg_neg]))
  refine ⟨2 * c, by positivity, h.1, fun u hu => ?_⟩
  have k : 2 * CoreArithmeticNs2378 κ θ u u = CoreArithmeticNs2378 κ θ ⁅w, u⁆ u := by simp [submodule_matrix_mem_lem_30.1 hu]
  have linear_recurrence_eq_lem_500 := fun i => P.matrix_linear_le_lem_48 (T.matrixLinearDef_184 (a1 i).2.2 hu)
  rw [mul_right_comm, k, polynomial_rings_le_lem_1128, a3]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, Finset.sum_mul, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun i _ => (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (by linarith [hc i]) (linear_recurrence_eq_lem_500 i))

theorem CoreArithmeticNs1322.up {E' w' : G} (T' : CoreArithmeticNs1322 θ y E' w') (le : ev w 2 ≤ ev w' 2) (h : N ∈ CoreArithmeticNs100 κ θ y w 0) : N ∈ CoreArithmeticNs100 κ θ y w' 0 := by
  obtain ⟨r, e, t, -, O, a1, -, -, -, polynomial_rings_le_lem_1128, -⟩ := T.split P le_rfl h
  refine ⟨le h.1, fun u hu => ?_⟩
  rw [zero_mul, polynomial_rings_le_lem_1128]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(a1 i).1]) (P.matrix_linear_le_lem_48 (T'.matrixLinearDef_184 (le (a1 i).2.2) hu))

omit T in
theorem matrix_linear_mem_lem_2368 {c : ℝ} (c0 : 0 < c) (h : N ∈ CoreArithmeticNs100 κ θ y w c) {N' : G} (m : N' ∈ ev w 2)
    (d : 16 * (CoreArithmeticNs2378 κ θ (N' - N) (N' - N) * CoreArithmeticNs2378 κ θ y y) < c ^ 2) : N' ∈ CoreArithmeticNs100 κ θ y w (c / 2) := ⟨m, fun u hu => by
  have a := h.2 u hu
  have e : CoreArithmeticNs2378 κ θ ⁅matrixDef_200 y N', u⁆ u = CoreArithmeticNs2378 κ θ ⁅matrixDef_200 y N, u⁆ u + 2 * CoreArithmeticNs2378 κ θ ⁅⁅N' - N, y⁆, u⁆ u := by
    simp only [matrixDef_200, smul_lie, sub_lie, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    ring
  have u0 := P.complex_analytic_le_lem_20 u
  have b := (P.core_arithmetic_le_lem ⁅⁅N' - N, y⁆, u⁆ u).trans (mul_le_mul_of_nonneg_right ((P.mvpoly_poly_lin_indep_le_lem _ _).trans
    (mul_le_mul_of_nonneg_right (P.mvpoly_poly_lin_indep_le_lem _ _) u0)) u0)
  have := abs_le_of_sq_le_sq' (b.trans (show _ ≤ (c / 4 * CoreArithmeticNs2378 κ θ u u) ^ 2 by nlinarith [mul_nonneg u0 u0])) (by positivity)
  linarith [this.1]⟩
end

end PureShimura.N.A
