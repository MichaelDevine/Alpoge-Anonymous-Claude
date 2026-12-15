import Proofs.MatrixLinear.TMatrixLinearEqPart3

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open MvPolynomial PureShimura PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610
open Finsupp (mapDomain)
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122)
open MatrixLinearNs2372.F (Closed2 polynomial_rings_iff_lem_218)
open OptimalSubvarieties.C (mvpolyPolyDef_182 supp_iff_lem_56)
variable {A κ κ' ι : Type} {X W : Set A} {φ : A → κ → ℂ} {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ}

theorem lift (c : Closed2 X (polynomial_rings_iff_lem_218 φ) W) (h : ∀ p ∈ X, ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial κ' ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) : Closed2 X (polynomial_rings_iff_lem_218 φ') W := linear_recurrence_iff_lem_94.2 ⟨(linear_recurrence_iff_lem_94.1 c).1, fun p a b => by
  obtain ⟨n, P, hP, z, z0⟩ := (linear_recurrence_iff_lem_94.1 c).2 p a b
  obtain ⟨m, μ, m0, k⟩ := h p a
  choose Q hQ coreArithmeticDef_482 using k
  have e : ∀ q ∈ X, eval (φ' q) (bind₁ Q P) = μ q ^ n * eval (φ q) P := fun q u => by
    rw [OptimalSubvarieties.matrix_linear_eq_lem_13820, ← MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP]
    exact congrArg (eval · P) (funext fun i => coreArithmeticDef_482 i q u)
  exact ⟨_, bind₁ Q P, hP.aeval _ hQ, fun q w => by rw [e q ((linear_recurrence_iff_lem_94.1 c).1 w), z q w, mul_zero],
    (e p a).trans_ne (mul_ne_zero (pow_ne_zero _ m0) z0)⟩⟩
theorem finrank_det_le_of_submodule_matrix_lem (c : Closed2 X (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (φ p) (ψ p)) W) (h : ∀ p ∈ X, φ' p ≠ 0 ∧ ψ p ≠ 0 ∧ ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧
    ∀ i, ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) :
    Closed2 X (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (φ' p) (ψ p)) W := lift c fun p a => by
  obtain ⟨u, v, m, μ, m0, k⟩ := h p a
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  refine ⟨m + 1, fun q => ψ q j ^ m * φ' q i ^ 1 * μ q, mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) m0, fun t => ?_⟩
  obtain ⟨Q, hQ, coreArithmeticDef_482⟩ := k t.1
  obtain ⟨G, hG, e⟩ := IsWittSubspaceLtPred2 {()} (fun _ => Q) (fun _ => MvPolynomial.X t.2) (fun _ _ => ⟨hQ, isHomogeneous_X _ _⟩) i j
  exact ⟨G, hG, fun q w => by rw [e, Finset.sum_singleton, coreArithmeticDef_482 q w, eval_X, submoduleDef_184]; ring⟩
theorem polynomial_rings_eq_lem_2618 (c : Closed2 X (polynomial_rings_iff_lem_218 φ) W) (h : ∀ p ∈ X, ψ p ≠ 0) : Closed2 X (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (φ p) (ψ p)) W := lift c fun p a =>
  let ⟨j, v⟩ := Function.ne_iff.1 (h p a)
  ⟨1, fun q => ψ q j, v, fun i => ⟨MvPolynomial.X (i, j), isHomogeneous_X _ _, fun _ _ => (eval_X _).trans (mul_comm _ _)⟩⟩
theorem polynomial_rings_prop_of_mvpoly_poly_lem_548 {v : κ → ℂ} (c : Closed2 X (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 v (ψ p)) W) : Closed2 X (polynomial_rings_iff_lem_218 ψ) W := lift c fun _ _ =>
  ⟨1, 1, one_ne_zero, fun i => ⟨C (v i.1) * MvPolynomial.X i.2, isHomogeneous_C_mul_X _ _, fun _ _ => by simp⟩⟩
theorem IsSubmoduleIffPred {v : κ → ℂ} (v0 : v ≠ 0) (h : ∀ p ∈ X, φ p ≠ 0) : Closed2 X (polynomial_rings_iff_lem_218 φ) {p ∈ X | ConvexMeasureNs1122 v (φ p)} :=
  linear_recurrence_iff_lem_94.2 ⟨fun _ h => h.1, fun p a b => by_contra fun c => by
    obtain ⟨i, u⟩ := Function.ne_iff.1 v0
    have e : φ p = (φ p i / v i) • v := _root_.funext fun j => by_contra fun n => c ⟨1, C (v i) * MvPolynomial.X j - C (v j) * MvPolynomial.X i,
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), fun q ⟨_, s, _, w⟩ => by
        simp only [w, map_sub, map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul]; ring, fun z => n (by
        simp only [map_sub, map_mul, eval_C, eval_X] at z
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff u]
        linear_combination z)⟩
    exact b ⟨a, _, fun z => h p a (by rw [e, z, zero_smul]), e⟩⟩
theorem polynomial_rings_mem_lem_384 (c : Closed2 X (polynomial_rings_iff_lem_218 φ) W) {p q : A} (m : p ∈ W) (a : q ∈ X) (h : ConvexMeasureNs1122 (φ p) (φ q)) : q ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  exact ⟨a, fun f u => (OptimalSubvarieties.convex_measure_eq_zero_lem_1000 (s u) h).2 (m.2 f u)⟩
theorem matrix_linear_prop_of_sum_lem_110 {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (t : A → ArtinGaloisNs1088 (g + r)) (h : ∀ p ∈ X, OptimalSubvarieties.co M (t p) ≠ 0 ∧ ψ p ≠ 0)
    (c : Closed2 X (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (D.θ (t p)) (ψ p)) W) : Closed2 X (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (OptimalSubvarieties.co M (t p)) (ψ p)) W :=
  let ⟨N, hN⟩ := OptimalSubvarieties.C.deg_abs_exists_lem D
  finrank_det_le_of_submodule_matrix_lem c fun p a => ⟨(h p a).1, (h p a).2, N, 1, one_ne_zero, fun i =>
    ⟨monomial (D.α i) 1, isHomogeneous_monomial _ (hN i), fun _ _ => supp_iff_lem_56 _ _ _⟩⟩
variable (x : CoreArithmeticStruct38) {D E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : MatrixLinearStruct24 e) {M : ℕ} (abelian_heights_eq_lem_2914 : 3 ∣ M)
include x h abelian_heights_eq_lem_2914
theorem sum_prod_mem_lem_230 {w : ℕ} {f f' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (u : D.ArtinGaloisNs1316 M w f) (u' : D.ArtinGaloisNs1316 M w f') :
    E.ArtinGaloisNs1316 M w fun z => f (fun i => z (e (.inl i))) * f' fun i => z (e (.inr i)) :=
  ⟨CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 ((CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 E).mul_mem (x := fun z => f fun i => z (e (.inl i))) (y := fun z => f' fun i => z (e (.inr i)))
    (polynomial_rings_mem_lem_274 h x.ch u.1) (polynomial_rings_mem_lem_628 h x.ch u'.1)) fun _ _ => rfl, fun γ g z b => by
    obtain ⟨α, a, β, a', rfl⟩ := (core_arithmetic_iff_lem_34 h x.lv abelian_heights_eq_lem_2914 γ).1 g
    obtain ⟨y, y', rfl⟩ := core_arithmetic_iff_lem_196 e z
    obtain ⟨c, c'⟩ := (core_arithmetic_iff_lem_788 h y y').1 b
    dsimp only
    rw [core_arithmetic_iff_lem_100, core_arithmetic_eq_lem_6668, core_arithmetic_exists_lem_1236, core_arithmetic_eq_lem_6668, core_arithmetic_exists_lem_1236, mvpoly_poly_supp_eq_lem_38, core_arithmetic_eq_lem_17064 h x.ch c c', u.2 α a y c, u'.2 β a' y' c']
    ring⟩
theorem polynomial_rings_eq_lem_1200 [Fintype κ] [Fintype κ'] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {Θ : IsPolynomialRingsEqPred490 E.n ℝ → κ' → ℂ} {𝒯 𝒮} (B : D.Base M θ 𝒯) (B₂ : E.Base M Θ 𝒮)
    (y y' : A → IsPolynomialRingsEqPred490 D.n ℝ) (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D.X ∧ ψ p ≠ 0)
    (c : Closed2 X (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (submoduleDef_184 (θ (y p)) (θ (y' p))) (ψ p)) W) : Closed2 X (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (Θ (tendstoDef_18 e (y p) (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := linear_recurrence_iff_lem_94.1 c
  obtain ⟨k, -, matrixLinearDef_580⟩ := B.full
  obtain ⟨l, convexMeasureDef_642, artinGaloisDef_1418⟩ := B₂.full
  have m := fun p a => (core_arithmetic_iff_lem_788 h _ _).2 ⟨(hy p a).1, (hy p a).2.1⟩
  refine core_arithmetic_prop_lem_12 (fun p => submoduleDef_184 (θ (y p)) (θ (y' p))) s fun p a b => ?_
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  refine ⟨B₂.model.ne _ (m p a), (hy p a).2.2, (P ^ l).support, fun d => (P ^ l).coeff d, j * l, k * j, 1, one_ne_zero,
    fun d w => ⟨mvpoly_poly_tot_deg_le_lem_192 (hP.pow _) w, ?_⟩, fun q w => by rw [← prod_iff_lem_20, map_pow, z q w, zero_pow convexMeasureDef_642.ne'],
    by rw [← prod_iff_lem_20, map_pow]; exact pow_ne_zero _ z0⟩
  have f : ∀ π : κ × κ → κ, D.ArtinGaloisNs1316 M (k * (j * l)) fun u => mvpolyPolyDef_182 (θ u) (mapDomain π (mapDomain Prod.fst d)) := fun π => (matrixLinearDef_580 _ _).2
    ⟨_, isHomogeneous_monomial 1 ((mvpoly_poly_supp_mem_lem_66 _ _).trans ((mvpoly_poly_supp_mem_lem_66 _ d).trans (mvpoly_poly_tot_deg_le_lem_192 (hP.pow _) w))), fun _ _ => by rw [supp_iff_lem_56, one_mul]⟩
  have f := sum_prod_mem_lem_230 x h abelian_heights_eq_lem_2914 (f Prod.fst) (f Prod.snd)
  rw [show k * (j * l) = l * (k * j) by ring] at f
  obtain ⟨Q, hQ, coreArithmeticDef_482⟩ := (artinGaloisDef_1418 _ _).1 f
  exact ⟨Q, hQ, fun q w => by rw [← coreArithmeticDef_482 _ (m q w), core_arithmetic_eq_lem_6668, core_arithmetic_exists_lem_1236, polynomial_rings_eq_lem_2510, Pi.one_apply, one_mul]⟩
end MixedShimura.T
