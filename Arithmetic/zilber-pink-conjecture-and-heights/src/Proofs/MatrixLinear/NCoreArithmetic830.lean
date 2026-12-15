import Proofs.PolynomialRings.NMatrixLinearNs1568
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearEq
import Proofs.MatrixLinear.ArtinGaloisNs2422MatrixLinearEventually
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.N
open Matrix Complex Filter Topology Metric MvPolynomial PureShimura PureShimura.N PureShimura.N.CoreArithmeticNs322 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 CoreArithmeticNs3622
open MatrixLinearNs2372 (ArtinGaloisNs1088 IsMvpolyPolyMatrixExistsPred142 ComplexAnalyticNs154)
open PureShimura.N.PolynomialRingsNs328 (polynomialRingsDef_854 IsConvexMeasureExistsPred2 sumDef_200)
open PureShimura.N.CoreArithmeticNs2508 (complexAnalyticDef_2 polynomial_rings_prop_lem_12)
open PureShimura.ArtinGaloisNs2422 (computable_eq_lem_48)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {ι σ : Type} [Fintype ι] [Fintype σ] {S : Set (ι ⊕ σ → ℂ)}
def coreArithmeticDef_830 (S : Set (ι ⊕ σ → ℂ)) (w : ι → ℂ) (s Δ : σ → ℂ) : Prop :=
  ∀ f ∈ polynomialRingsDef_854 (ι ⊕ σ), (∀ u ∈ S, f u = 0) → deriv (fun e : ℂ => f (Sum.elim w (s + e • Δ))) 0 = 0
theorem finrank_prop_of_submodule_lem (ta : MatrixLinearNs2372.MvpolyPolyFinrankStruct26) {a : ℕ} {w : ℂ → ι → ℂ} {s : ℂ → σ → ℂ} (h1 : ComplexAnalyticNs154 w) (h2 : ComplexAnalyticNs154 s) (h3 : IsMvpolyPolyMatrixExistsPred142 a w)
    (hS : ∀ t ∈ ball (0 : ℂ) 1, Sum.elim (w t) (s t) ∈ S) {U : Submodule ℂ (σ → ℂ)} (h4 : ∀ Δ, coreArithmeticDef_830 S (w 0) (s 0) Δ → Δ ∈ U) :
    IsMvpolyPolyMatrixExistsPred142 (a + Module.finrank ℂ U) s := by
  let e := Fintype.equivFin σ
  let φ := LinearEquiv.funCongrLeft ℂ ℂ e
  have := ta ι {P : MvPolynomial (ι ⊕ σ) ℂ // ∀ u ∈ S, eval u P = 0} _ a w (fun t => s t ∘ e.symm)
    (fun P => rename (Sum.map id e) P.1) (U.map φ.symm.toLinearMap) h1 (fun i => h2 (e.symm i)) h3
    (fun P t ht => by simpa [eval_rename, Sum.elim_comp_map, Function.comp_assoc] using P.2 _ (hS t ht))
    fun y hy => ⟨φ y, h4 _ fun f ⟨P, hP⟩ z => by
      refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (hy ⟨P, fun u m => (hP u).trans (z u m)⟩)
      rw [eval_rename, Sum.elim_comp_map, ← hP]
      exact congrArg (fun x => eval (Sum.elim (w 0) x) P) (funext fun p => by simp [φ]), φ.symm_apply_apply y⟩
  rw [LinearEquiv.finrank_map_eq] at this
  exact fun j => (this (e ∘ j)).imp fun P a => ⟨a.1, fun t ht => by simpa using a.2 t ht⟩
theorem poly_eq_lem_2 (s Δ : σ → ℂ) : HasDerivAt (fun e : ℂ => s + e • Δ) Δ 0 := by
  simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const Δ).const_add s
variable {w : ι → ℂ} {s Δ : σ → ℂ}
theorem matrix_linear_eq_of_has_deriv_lem {β : ℂ → σ → ℂ} (h : HasDerivAt β Δ 0) (m : ∀ᶠ t in 𝓝 0, Sum.elim w (β t) ∈ S) : coreArithmeticDef_830 S w (β 0) Δ := by
  rintro f ⟨P, hP⟩ z
  have c := fun β (h : HasDerivAt β Δ 0) => (OptimalSubvarieties.N.log_card_sum_le_lem (x := fun t => Sum.elim w (β t)) (y := Sum.elim 0 Δ)
    (Sum.rec (fun i => hasDerivAt_const _ (w i)) (hasDerivAt_pi.1 h)) P).deriv
  simp only [hP] at c
  rw [c _ (poly_eq_lem_2 _ _), zero_smul, add_zero, ← c β h, EventuallyEq.deriv_eq (f := fun _ => 0) (m.mono fun t u => z _ u), deriv_const]
omit [Fintype ι] [Fintype σ] in
theorem matrix_linear_eq_lem_3480 : MatrixLinearNs2564 (polynomialRingsDef_854 (ι ⊕ σ)) fun x j => x (.inr j) := fun j => mvpoly_poly_mem_lem_222 (Sum.inr j)
theorem matrix_linear_eq_zero_lem_1644 {X κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {f : X → κ → ℂ} (h : MatrixLinearNs2564 𝓡 f) (a : κ → ℂ) : MatrixLinearNs2564 𝓡 fun x => f x - a :=
  fun j => sub_mem (h j) (MatrixLinearNs2564.const a j)
omit [Fintype ι] in
theorem deriv_eq_zero_lem_94 {κ : Type} (h : coreArithmeticDef_830 S w s Δ) (L : (σ → ℂ) →ₗ[ℂ] κ → ℂ) (z : ∀ u ∈ S, L (fun j => u (.inr j)) = 0) : L Δ = 0 :=
  funext fun k => by
    have : deriv (fun e : ℂ => L (s + e • Δ) k) 0 = 0 := h _ (polynomial_rings_mem_lem_50 matrix_linear_eq_lem_3480 L k) fun u m => congrFun (z u m) k
    simpa using this
end
theorem finrank_le_lem_280 {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (φ : V →ₗ[ℂ] W) {T B : Submodule ℂ V} {A : Submodule ℂ W} (h : ∀ x ∈ T, φ x ∈ A ∧ (φ x = 0 → x ∈ B)) :
    Module.finrank ℂ T ≤ Module.finrank ℂ B + Module.finrank ℂ A := by
  rw [← (φ ∘ₗ T.subtype).finrank_range_add_finrank_ker, add_comm, ← Submodule.finrank_map_subtype_eq]
  exact add_le_add (Submodule.finrank_mono fun _ ⟨x, a, e⟩ => e ▸ (h _ x.2).2 a)
    (Submodule.finrank_mono fun _ ⟨x, e⟩ => e ▸ (h _ x.2).1)

section
variable {D : PolynomialRingsNs280} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {c : CoreArithmeticNs1920 D.n ℂ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ}
def mvpolyPolyIdealDef_138 (y : IsPolynomialRingsEqPred490 D.n ℝ) (c : CoreArithmeticNs1920 D.n ℂ) (ξ w : IsPolynomialRingsEqPred490 D.n ℂ) : IsPolynomialRingsEqPred490 D.n ℂ := D.pm y *ᵥ (complexAnalyticDef_2 (D.e2 ξ) *ᵥ (c *ᵥ w))
theorem matrix_linear_eq_lem_2274 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → CoreArithmeticNs1920 D.n ℂ} {ξ w : X → IsPolynomialRingsEqPred490 D.n ℂ} (h1 : PolynomialRingsRingNs 𝓡 c) (h2 : MatrixLinearNs2564 𝓡 ξ)
    (h3 : MatrixLinearNs2564 𝓡 w) : MatrixLinearNs2564 𝓡 fun x => mvpolyPolyIdealDef_138 y (c x) (ξ x) (w x) := (PolynomialRingsRingNs.const _).matrix_linear_eq_lem_120 ((polynomial_rings_eq_lem_342 h2.e2).matrix_linear_eq_lem_120 (h1.matrix_linear_eq_lem_120 h3))
theorem matrix_linear_eq_zero_lem_1530 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → CoreArithmeticNs1920 D.n ℂ} (h : PolynomialRingsRingNs 𝓡 c) (N : ℕ) : PolynomialRingsRingNs 𝓡 fun x => computable_eq_lem_48 N (c x) :=
  fun i j => sub_mem (PolynomialRingsRingNs.const ((N : ℂ) • (1 : CoreArithmeticNs1920 D.n ℂ)) i j) (h i j)
theorem mvpoly_poly_le_lem_204 (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (z : y ∈ D.X) (u : MatrixLinearNs34 D (D.e2 ξ)) (t : IsTensorLiouvilleMemPred2 D (D.e2 ξ) y y') (k : D.WittSubspacePointsNs4 c y') (N : ℕ) :
    mvpolyPolyIdealDef_138 y (computable_eq_lem_48 N c) ξ (D.e2 ξ *ᵥ mvpoly_poly_eq_lem_10 y) = 0 := by
  have linear_recurrence_eq_lem_372 := (ArtinGaloisNs2422.matrix_linear_eq_zero_lem_1424 y).pm (by ring)
  have linear_recurrence_eq_lem_844 := congrArg (· *ᵥ mvpoly_poly_eq_lem_10 y) ((((((artinGaloisDef_260 D).2.2 _ z).2.2.2 _ _ u t).2.2 _).1 k).1)
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, linear_recurrence_eq_lem_372, sub_zero, zero_mulVec, inv_eq_right_inv (polynomial_rings_prop_lem_12 u)] at linear_recurrence_eq_lem_844
  rw [mvpolyPolyIdealDef_138, computable_eq_lem_48, sub_mulVec, mulVec_sub, mulVec_sub, linear_recurrence_eq_lem_844, sub_zero, smul_mulVec, one_mulVec, mulVec_smul, mulVec_mulVec (mvpoly_poly_eq_lem_10 _),
    mul_eq_one_comm.1 (polynomial_rings_prop_lem_12 u), one_mulVec, mulVec_smul, linear_recurrence_eq_lem_372, smul_zero]
theorem deriv_supp_mem_of_mvpoly_poly_lem_2 (z : y ∈ D.X) (h1 : c * D.artinGaloisDef_152 y = D.artinGaloisDef_152 y * c) (h2 : c *ᵥ mvpoly_poly_eq_lem_10 y = 0)
    (e : ∀ i, deriv (fun e : ℂ => mvpolyPolyIdealDef_138 y c (e • ξ) (D.e2 (e • ξ) *ᵥ mvpoly_poly_eq_lem_10 y) i) 0 = 0) : c *ᵥ (D.pm y *ᵥ ξ) = 0 := by
  have i0 : ∀ a b : IsPolynomialRingsEqPred490 D.n ℂ, MatrixLinearNs2564 (coreArithmeticDef_1116 (0 : ℂ)) fun e => a + e • b := fun a b => core_arithmetic_iff_lem_476.2 (by fun_prop)
  have matrix_linear_eq_lem_6810 := matrix_linear_eq_lem_2274 (y := y) (PolynomialRingsRingNs.const c) (i0 0 ξ) (i0 (ad D.L ℂ ξ *ᵥ mvpoly_poly_eq_lem_10 y) ((2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ mvpoly_poly_eq_lem_10 y)))
  have e0 : D.pm y *ᵥ (c *ᵥ (ad D.L ℂ ξ *ᵥ mvpoly_poly_eq_lem_10 y)) = 0 := funext fun i => by
    have := ((hasDerivAt_id' (0 : ℂ)).fun_mul (AnalyticAt.differentiableAt (matrix_linear_eq_lem_6810 i)).hasDerivAt).deriv
    simp only [mvpolyPolyIdealDef_138, zero_smul, MatrixLinearNs2780.matrix_linear_eq_lem_1728, CoreArithmeticNs2508.log_height_finrank_eq_lem, one_mulVec, add_zero, zero_add, one_mul, zero_mul] at this
    refine this.symm.trans (Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (e i))
    simp only [mvpolyPolyIdealDef_138, ArtinGaloisNs2422.matrix_linear_eq_lem_286, ArtinGaloisNs2422.matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_add, mulVec_smul, h2, zero_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [ArtinGaloisNs2422.det_sum_eq_of_matrix_lem, mulVec_mulVec, ← show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec, mulVec_neg, mulVec_mulVec ξ, ← PolynomialRingsNs280.artinGaloisDef_152,
    (ArtinGaloisNs2422.matrix_linear_eq_lem_12860 z).2.1, smul_mulVec, neg_smul, neg_neg, mulVec_smul] at e0
  exact (smul_eq_zero.1 e0).resolve_left I_ne_zero
end

variable {g r : ℕ} {B : CoreArithmeticNs3622 g}
abbrev MatrixLinearNs44 (B : CoreArithmeticNs3622 g) (r : ℕ) := OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n → ℂ
def prod_eq_lem_6 : MatrixLinearNs44 B r →ₗ[ℂ] ArtinGaloisNs1088 (g + r) := ⟨⟨fun Δ => of fun i j => Δ (.inl (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def log_sum_prod_exists_lem : MatrixLinearNs44 B r →ₗ[ℂ] IsPolynomialRingsEqPred490 B.D.n ℂ := LinearMap.funLeft ℂ ℂ .inr
def matrixDef_726 (n : ArtinGaloisNs1088 g →ₗ[ℂ] IsPolynomialRingsEqPred490 B.CoreArithmeticNs3580.n ℂ) : MatrixLinearNs44 B r →ₗ[ℂ] IsPolynomialRingsEqPred490 B.E.n ℂ := coreArithmeticDef_2656 ℂ B.e ∘ₗ (n ∘ₗ coreArithmeticDef_2468 ∘ₗ prod_eq_lem_6).prod log_sum_prod_exists_lem
def CoreArithmeticNs2718 (B : CoreArithmeticNs3622 g) (r : ℕ) : Set (MatrixLinearNs1568 B r ⊕ (OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n) → ℂ) :=
  {u | ∃ x ∈ B.X r, ∃ d, B.E.WittSubspacePointsNs4 (polynomial_rings_eq_lem_7108 d) (B.IsMatrixLinearLePred x) ∧ u = Sum.elim d (diff_deriv_eq_lem x)}
def MatrixLinearNs1736 (n : ArtinGaloisNs1088 g →ₗ[ℂ] IsPolynomialRingsEqPred490 B.CoreArithmeticNs3580.n ℂ) (c : CoreArithmeticNs1920 B.E.n ℂ) (p : B.P r) : Submodule ℂ (MatrixLinearNs44 B r) :=
  LinearMap.eqLocus ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ prod_eq_lem_6) prod_eq_lem_6 ⊓ LinearMap.eqLocus ((B.D.pm B.D.y₀).mulVecLin ∘ₗ log_sum_prod_exists_lem) log_sum_prod_exists_lem ⊓
    LinearMap.ker (c.mulVecLin ∘ₗ (B.E.pm (B.IsMatrixLinearLePred p)).mulVecLin ∘ₗ matrixDef_726 n)
theorem matrix_linear_iff_lem_302 {n : ArtinGaloisNs1088 g →ₗ[ℂ] IsPolynomialRingsEqPred490 B.CoreArithmeticNs3580.n ℂ} {c : CoreArithmeticNs1920 B.E.n ℂ} {p : B.P r} (Δ : MatrixLinearNs44 B r) : Δ ∈ MatrixLinearNs1736 n c p ↔ (prod_eq_lem_6 Δ).IsSymm ∧
    B.D.pm B.D.y₀ *ᵥ log_sum_prod_exists_lem Δ = log_sum_prod_exists_lem Δ ∧ c *ᵥ (B.E.pm (B.IsMatrixLinearLePred p) *ᵥ matrixDef_726 n Δ) = 0 := and_assoc
variable (a : CoreArithmeticStruct268) (b : CoreArithmeticStruct38) {n : ArtinGaloisNs1088 g →ₗ[ℂ] IsPolynomialRingsEqPred490 B.CoreArithmeticNs3580.n ℂ} (ν : ArtinGaloisStruct252 B.CoreArithmeticNs3580 B.π n) {p x : B.P r} (hp : p ∈ B.X r) {Δ : MatrixLinearNs44 B r}
include b hp
section
include ν
theorem sum_eq_lem_20 (hx : x ∈ B.X r) :
    MatrixLinearNs34 B.E (B.E.e2 (matrixDef_726 n (diff_deriv_eq_lem x - diff_deriv_eq_lem p))) ∧ IsTensorLiouvilleMemPred2 B.E (B.E.e2 (matrixDef_726 n (diff_deriv_eq_lem x - diff_deriv_eq_lem p))) (B.IsMatrixLinearLePred p) (B.IsMatrixLinearLePred x) := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := ArtinGaloisNs2422.artin_galois_eq_lem_7100 b.ch b.aut sumDef_200 hp.2
  obtain ⟨l1, -, core_arithmetic_le_lem_1308⟩ := ArtinGaloisNs2422.artin_galois_eq_lem_7100 b.ch b.aut sumDef_200 hx.2
  have w : ArtinGaloisNs2422.ConvexMeasureNs1494 B.D.y₀ (-I) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) := by rw [ArtinGaloisNs2422.ConvexMeasureNs1494, mulVec_sub, linear_recurrence_eq_lem_486, l1, smul_sub]
  have u := (b.aut _).1 _ ((pow_three _).trans (ArtinGaloisNs2422.det_eq_lem_342 sumDef_200 w w w))
  rw [show matrixDef_726 n (diff_deriv_eq_lem x - diff_deriv_eq_lem p) = tendstoDef_18 B.e (n (OptimalSubvarieties.tau_2 x.1 - OptimalSubvarieties.tau_2 p.1)) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) from rfl, core_arithmetic_mem_lem_314 B.card_prod_le_lem_40]
  refine ⟨core_arithmetic_eq_lem_23618 B.card_prod_le_lem_40 ((b.aut _).1 _ (ν.nil _)) u, core_arithmetic_eq_lem_21202 B.card_prod_le_lem_40 (ν.tr _ hp.1.2 _ hx.1.2)
    (((((b.aut _).2.2 _ sumDef_200).2.2.2 _ _ linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320).2.1 _ _ u).2 ?_)⟩
  rwa [← ArtinGaloisNs2422.matrix_linear_eq_lem_9142 sumDef_200 w linear_recurrence_eq_lem_486, sub_add_cancel]

theorem matrix_linear_mem_lem_1258 {N : ℕ} {d : MatrixLinearNs1568 B r → ℂ} (h1 : computable_eq_lem_48 N (polynomial_rings_eq_lem_7108 d) * B.E.artinGaloisDef_152 (B.IsMatrixLinearLePred p) = B.E.artinGaloisDef_152 (B.IsMatrixLinearLePred p) * computable_eq_lem_48 N (polynomial_rings_eq_lem_7108 d))
    (h2 : computable_eq_lem_48 N (polynomial_rings_eq_lem_7108 d) *ᵥ mvpoly_poly_eq_lem_10 (B.IsMatrixLinearLePred p) = 0) (h : coreArithmeticDef_830 (CoreArithmeticNs2718 B r) d (diff_deriv_eq_lem p) Δ) : Δ ∈ MatrixLinearNs1736 n (computable_eq_lem_48 N (polynomial_rings_eq_lem_7108 d)) p := by
  have e1 := deriv_eq_zero_lem_94 h (IsSumLtPred24 ∘ₗ ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ prod_eq_lem_6 - prod_eq_lem_6)) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact funext fun e => show x.1 e.2 e.1 - x.1 e.1 e.2 = 0 from sub_eq_zero.2 (hx.1.1.apply _ _))
  have e2 := deriv_eq_zero_lem_94 h ((B.D.pm B.D.y₀).mulVecLin ∘ₗ log_sum_prod_exists_lem - log_sum_prod_exists_lem) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact sub_eq_zero.2 (((b.ch _).1 _ sumDef_200).2 _ hx.2).1)
  refine (matrix_linear_iff_lem_302 _).2 ⟨IsSymm.ext fun i j => sub_eq_zero.1 (congrFun e1 (i, j)), sub_eq_zero.1 e2, deriv_supp_mem_of_mvpoly_poly_lem_2 (matrix_linear_mem_lem_328 hp) h1 h2 fun i => ?_⟩
  have q : MatrixLinearNs2564 (polynomialRingsDef_854 (MatrixLinearNs1568 B r ⊕ (OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n))) fun u => matrixDef_726 n ((fun j => u (.inr j)) - diff_deriv_eq_lem p) :=
    polynomial_rings_mem_lem_50 (matrix_linear_eq_zero_lem_1644 matrix_linear_eq_lem_3480 (diff_deriv_eq_lem p)) (matrixDef_726 n)
  have q' : PolynomialRingsRingNs (polynomialRingsDef_854 (MatrixLinearNs1568 B r ⊕ (OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n))) fun u => computable_eq_lem_48 N (polynomial_rings_eq_lem_7108 fun e => u (.inl e)) :=
    matrix_linear_eq_zero_lem_1530 (fun i j => mvpoly_poly_mem_lem_222 (Sum.inl (Sum.inr (i, j)))) N
  have := h _ (matrix_linear_eq_lem_2274 (y := B.IsMatrixLinearLePred p) q' q (q.e2.matrix_linear_eq_lem_120 (MatrixLinearNs2564.const (mvpoly_poly_eq_lem_10 (B.IsMatrixLinearLePred p)))) i) (by
    rintro _ ⟨x, hx, d, k, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr, mvpoly_poly_le_lem_204 b.aut (matrix_linear_mem_lem_328 hp) (sum_eq_lem_20 b ν hp hx).1 (sum_eq_lem_20 b ν hp hx).2 k N, Pi.zero_apply])
  simpa only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left, map_smul] using this

include a in
theorem matrix_linear_mem_lem_80 (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) {U : MatrixLinearNs1520 B.E.n} {N : ℕ} {v : MatrixLinearNs1568 B r → ℤ} (pj : B.E.MatrixLinearNs80 U N (polynomial_rings_eq_lem_7108 v)) (hU : B.E.ConvexMeasureNs1540 U (B.IsMatrixLinearLePred p))
    {𝔭 : MatrixLinearNs2372.Lie (g + r)} (h1 : ∀ A, A ∈ 𝔭 ↔ OptimalSubvarieties.IsTensorLiouvilleExistsPred10 A) (h2 : OptimalSubvarieties.ArtinGaloisNs1668 𝔭 p.1) (h3 : OptimalSubvarieties.submoduleAbsDef 𝔭 p.1 = OptimalSubvarieties.absDef_574 g r)
    (h : coreArithmeticDef_830 (CoreArithmeticNs2718 B r) (fun e => v e) (diff_deriv_eq_lem p) Δ) : B.D.pm B.D.y₀ *ᵥ log_sum_prod_exists_lem Δ = log_sum_prod_exists_lem Δ ∧ Δ ∈ CoreArithmeticNs3622.deriv_sum_eq_zero_lem (submoduleAbsDef (𝔭, U) p) p := by
  have wittSubspaceDef_592 := ArtinGaloisNs2422.matrix_linear_exists_lem_634 hU
  obtain ⟨-, -, -, -, -, -, s1, -, s2⟩ := b.core_arithmetic_le_lem_6338 _ U _ wittSubspaceDef_592
  have t := fun Δ => matrix_linear_mem_lem_1258 b ν hp (Δ := Δ) (N := N) (d := fun e => v e) (ArtinGaloisNs2422.matrix_linear_eq_lem_3054 b.aut hU.1 ((s2 N _ pj _ hU.1).2 wittSubspaceDef_592))
    (ArtinGaloisNs2422.matrix_linear_exists_lem_74 pj wittSubspaceDef_592 hU.2.2)
  refine ⟨((matrix_linear_iff_lem_302 Δ).1 (t Δ h)).2.1, (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).ge (t Δ h)⟩
  · rintro Δ ⟨β, rfl, m, u⟩
    exact t Δ (matrix_linear_eq_of_has_deriv_lem u (m.mono fun s m => ⟨β s, ⟨m.1.1, ((B.card_prod_le_lem_40.2.1 _ _).1 m.2.1).2⟩, fun e => v e,
      (s2 N _ pj _ m.2.1).2 ((b.val_fld_3436 _ U _ wittSubspaceDef_592).1 _ m.2).1, rfl⟩))
  refine (finrank_le_lem_280 ((B.E.pm (B.IsMatrixLinearLePred p)).mulVecLin ∘ₗ matrixDef_726 n) (A := B.E.slice U (B.IsMatrixLinearLePred p)) (B := CoreArithmeticNs3622.deriv_sum_eq_zero_lem (submoduleAbsDef (𝔭, ⊥) p) p)
    fun Δ m => ⟨⟨ArtinGaloisNs2422.submodule_ne_zero_lem_28 pj ((matrix_linear_iff_lem_302 Δ).1 m).2.2, _, rfl⟩, fun e => ?_⟩).trans_eq ?_
  · change B.E.pm (tendstoDef_18 B.e _ _) *ᵥ tendstoDef_18 B.e (n (OptimalSubvarieties.tau_2 (prod_eq_lem_6 Δ))) (log_sum_prod_exists_lem Δ) = 0 at e
    rw [core_arithmetic_eq_lem_19362 B.card_prod_le_lem_40, inj_lt_lem_12, ← core_arithmetic_eq_zero_lem_992 (e := B.e), core_arithmetic_iff_lem_662] at e
    obtain ⟨IsMatrixSumEqPred2, matrix_linear_le_lem_2338, -⟩ := (matrix_linear_iff_lem_302 Δ).1 m
    have e1 : coreArithmeticDef_2468 (prod_eq_lem_6 Δ) = 0 := ν.inj _ hp.1.2 _ (IsMatrixSumEqPred2.submatrix _) e.1
    have e2 : log_sum_prod_exists_lem Δ = 0 := eq_zero_of_mulVec_eq_zero (((b.ch _).1 _ sumDef_200).2 _ hp.2).2.2.1 (by
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm B.D.y₀), one_mulVec, matrix_linear_le_lem_2338, e.2,
        sub_self, mulVec_zero, add_zero])
    have matrix_linear_eq_lem_9940 : ∀ s : ℂ, OptimalSubvarieties.tau_2 (p.1 + s • prod_eq_lem_6 Δ) = OptimalSubvarieties.tau_2 p.1 := fun s => show coreArithmeticDef_2468 _ = coreArithmeticDef_2468 _ by
      rw [map_add, map_smul, e1, smul_zero, add_zero]
    refine Submodule.subset_span ⟨fun s => (p.1 + s • prod_eq_lem_6 Δ, p.2), by simp, Eventually.of_forall fun s =>
      ⟨h3.ge ⟨hp.1.1.add (IsMatrixSumEqPred2.smul s), (matrix_linear_eq_lem_9940 s).symm.subst (motive := (· ∈ MatrixLinearNs2372.absDef_314 g)) hp.1.2⟩, ?_⟩,
      (poly_eq_lem_2 (diff_deriv_eq_lem p) Δ).congr_of_eventuallyEq (Eventually.of_forall fun s => funext (Sum.rec (fun _ => rfl) fun i => ?_))⟩
    · simp only [IsMatrixLinearLePred, matrix_linear_eq_lem_9940]
      exact ⟨hU.1, by rw [sub_self]; exact zero_mem _⟩
    · change diff_deriv_eq_lem p (.inr i) = diff_deriv_eq_lem p (.inr i) + s * log_sum_prod_exists_lem Δ i
      rw [e2, Pi.zero_apply, mul_zero, add_zero]
  · refine Eq.trans ?_ (sqrtNormIntegralDef g r B (𝔭, U) p ⟨h2, wittSubspaceDef_592⟩).2.1.symm
    rw [(sqrtNormIntegralDef g r B (𝔭, ⊥) p ⟨h2, WittSubspaceNs26.submodule_eq_zero_lem_40 hU.1⟩).2.1, s1, finrankDef_12, finrankDef_12, bot_inf_eq, (inf_eq_left (a := U)).2, PolynomialRingsNs280.finrankDef_12.eq_1 B.E ⊥,
      show matrixLinearDef_666 (⊥ : MatrixLinearNs1520 B.E.n) = ⊥ from Submodule.span_eq_bot.2 (Set.forall_mem_image.2 fun x (e : x = 0) => by
        rw [e]; exact funext fun _ => Rat.cast_zero), bot_inf_eq, finrank_bot]
    · rfl
    exact fun x _ => Submodule.subset_span ⟨OptimalSubvarieties.linearRecurrenceDef 0 _ 0 0, (h1 _).2 ((((a.l.val_fld_388 g r).2.1 ℚ _ 0).2 ⟨_, 0, 0, (B.sum_prod_eq_lem_184.2.1 _).2 ⟨_, rfl⟩,
      isSymm_zero, rfl⟩).imp_right fun u => ⟨_, u⟩), ((a.l.val_fld_388 g r).1 ℚ 0 0 0 _ 0 0 0 0 0).2.2.1⟩
end

include a in
theorem matrix_linear_mem_lem_1762 {𝔩 : MatrixLinearNs2372.Lie (g + r)} (h1 : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 p.1) (h2 : prod_eq_lem_6 Δ ∈ OptimalSubvarieties.submodule_abs_mem_lem_20 𝔩 p.1) (h3 : B.D.pm B.D.y₀ *ᵥ log_sum_prod_exists_lem Δ = log_sum_prod_exists_lem Δ) :
    Δ ∈ CoreArithmeticNs3622.deriv_sum_eq_zero_lem (submoduleAbsDef (𝔩, ⊤) p) p := by
  obtain ⟨Ω, Φ, Ξ, ⟨matrix_linear_le_lem_2040, -, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩, matrix_linear_eq_lem_6810, -, -, ta, -⟩ := a.l.val_fld_3120 g r 𝔩 _ h1
  obtain ⟨w, hw⟩ := ((ta 0 polynomial_rings_le_lem_1078).2 _).1 (core_arithmetic_le_lem_1400.symm ▸ h2)
  obtain ⟨c1, -, -, c2⟩ := ((b.ch _).1 _ sumDef_200).2 _ hp.2
  have combinatorics_graph_eq_lem_5482 : ∀ y ∈ B.D.X, IsConvexMeasureExistsPred2 (B.D.e2 (B.D.co B.D.y₀ y)) B.D.y₀ = y := fun y m =>
    PolynomialRingsNs328.witt_eq_of_prime_lem_20 b.aut sumDef_200 (ArtinGaloisNs2422.artin_galois_eq_lem_7100 b.ch b.aut sumDef_200 m).2.1 (ArtinGaloisNs2422.artin_galois_eq_lem_7100 b.ch b.aut sumDef_200 m).2.2
  have l1 := poly_eq_lem_2 (B.D.co B.D.y₀ p.2) (log_sum_prod_exists_lem Δ)
  have sqrtNormIntegralDef := poly_eq_lem_2 0 w
  have e1 : ∀ᶠ s : ℂ in 𝓝 0, B.D.co B.D.y₀ p.2 + s • log_sum_prod_exists_lem Δ ∈ B.D.co B.D.y₀ '' B.D.X := (tendsto_nhdsWithin_iff.2
    ⟨by simpa using l1.continuousAt.tendsto, Eventually.of_forall fun s => by
      rw [Set.mem_setOf_eq, mulVec_add, mulVec_smul, c1, h3]⟩).eventually (c2 _ self_mem_nhdsWithin)
  have e2 : ∀ᶠ s : ℂ in 𝓝 0, 0 + s • w ∈ Ω := sqrtNormIntegralDef.continuousAt.eventually_mem (matrix_linear_le_lem_2040.mem_nhds (by simpa using polynomial_rings_le_lem_1078))
  have d1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (PolynomialRingsRingNs.matrix_linear_eq_lem_6810 (x := 0) (A := Φ) fun i j => matrix_linear_eq_lem_6810 i j 0 polynomial_rings_le_lem_1078).differentiableAt.hasFDerivAt
    sqrtNormIntegralDef (by simp)
  refine Submodule.subset_span ⟨fun s => (Φ (0 + s • w), IsConvexMeasureExistsPred2 (B.D.e2 (B.D.co B.D.y₀ p.2 + s • log_sum_prod_exists_lem Δ)) B.D.y₀),
    by simp only [zero_smul, add_zero, core_arithmetic_le_lem_1400, combinatorics_graph_eq_lem_5482 _ hp.2], ?_, hasDerivAt_pi.2 (Sum.rec (fun i => ?_) (hasDerivAt_pi.1
      (l1.congr_of_eventuallyEq (e1.mono fun s ⟨y, m, e⟩ => show B.D.co _ (IsConvexMeasureExistsPred2 _ _) = _ by simp only [← e, combinatorics_graph_eq_lem_5482 y m]))))⟩
  · filter_upwards [e1, e2] with s ⟨y, m, e⟩ u
    have := core_arithmetic_le_lem_2942.le ⟨_, u, rfl⟩
    exact ⟨this, matrix_linear_mem_lem_328 ⟨this.1, by rwa [← e, combinatorics_graph_eq_lem_5482 y m]⟩, L.matrix_linear_mem_lem_2534⟩
  · rw [show Δ (.inl i) = _ from congrFun (congrFun hw i.1) i.2]
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i.1) i.2

omit hp in
include a in
theorem matrix_linear_mem_lem_2132 (l1 : IsFinrankIffPred4) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) {l : B.L r} {Y v} (h : ArtinGaloisNs2300 l Y v) (hp : ConvexMeasureNs1540 l p) {x : ℂ → B.P r} {d : ℂ → MatrixLinearNs1568 B r → ℂ}
    (h1 : ArtinGaloisNs2220 x) (h2 : ComplexAnalyticNs154 d) (h3 : d 0 = fun e => (v e : ℂ)) (h4 : IsMvpolyPolyMatrixExistsPred142 1 d) (h5 : ∀ t ∈ ball (0 : ℂ) 1, PolynomialRingsNs756 (polynomial_rings_eq_lem_7224 l p) (d t) (x t)) :
    x 0 ∈ submoduleAbsDef l p ∧ ∀ k, ArtinGaloisNs1668 k (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleAbsDef k (x 0)) → IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (k ⊓ l) (x 0)) fun t => diff_deriv_eq_lem (x t) := by
  have hx : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h1.1.2 t m, h1.2.2.1 t m⟩
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have ad := (mvpoly_poly_eq_of_lin_indep_lem_2 a b h hp (hx 0 z0)).1 (h3 ▸ h5 0 z0)
  have matrixLinearDef_216 := (((l1 g r B).2 l _).1 ad).1
  refine ⟨((((l1 g r B).2 l p).1 hp).2 _).2 ad, fun k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 => ?_⟩
  obtain ⟨-, -, core_arithmetic_le_lem_4728, 𝒬, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := sqrtNormIntegralDef g r B k _ linear_recurrence_eq_lem_486
  rw [← (sqrtNormIntegralDef g r B _ _ ((((l1 g r B).2 k _).2 linear_recurrence_eq_lem_486).2.2.2 l matrixLinearDef_216).1).2.1, core_arithmetic_le_lem_4728 l matrixLinearDef_216]
  refine finrank_prop_of_submodule_lem a.G.f.val_fld_2238 h2 (Sum.rec h1.1.1 h1.2.1) h4 (S := {u | ∃ t ∈ ball (0 : ℂ) 1, u = Sum.elim (d t) (diff_deriv_eq_lem (x t))})
    (fun t m => ⟨t, m, rfl⟩) fun Δ u => ⟨core_arithmetic_exists_lem_182 Δ fun P m => u _ (mvpoly_poly_abs_mem_lem_16 matrix_linear_eq_lem_3480 P) ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact witt_subspace_eq_lem_336 P m _ (linear_recurrence_eq_lem_500 t ht)
  obtain ⟨n, ν⟩ := nu_2 B.sum_prod_eq_lem_184
  obtain ⟨N, pj⟩ := h.pj
  obtain ⟨𝔭, p1, p2⟩ := (a.l.val_fld_3830 g r).2.1
  have core_arithmetic_ne_zero_lem_70 := (((a.l.val_fld_3830 g r).2.2 _ ad.1.1).2.2.1 _ (p2 _ ad.1.1).1).1
  rw [h3] at u
  obtain ⟨s1, s2⟩ := matrix_linear_mem_lem_80 a b ν (hx 0 z0) sqrtNormIntegralDef pj ad.2 p1 core_arithmetic_ne_zero_lem_70 (p2 _ ad.1.1).2.1 fun f m z => u f m (by
    rintro _ ⟨t, ht, rfl⟩
    exact z _ ⟨_, hx t ht, _, (h5 t ht).2, rfl⟩)
  rw [show l = (l.1, ⊤) ⊓ (𝔭, l.2) from Prod.ext (inf_eq_left.2 fun A m => (p1 A).2 (ad.1.2.1 A m)).symm (top_inf_eq _).symm,
    (sqrtNormIntegralDef g r B (l.1, ⊤) _ ⟨matrixLinearDef_216.1, ad.2.1, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩).2.2.1 (𝔭, l.2) ⟨core_arithmetic_ne_zero_lem_70, matrixLinearDef_216.2⟩]
  refine ⟨matrix_linear_mem_lem_1762 a b (hx 0 z0) matrixLinearDef_216.1 (OptimalSubvarieties.N.submodule_le_lem_62 _ _ ?_) s1, s2⟩
  obtain ⟨L, _, R, hR⟩ := OptimalSubvarieties.N.matrixLinearDef_14 a.k (g + r) (polynomial_rings_eq_lem_7224 l p).1 (polynomial_rings_eq_lem_7224 l p).2 (MatrixLinearNs2372.artinGaloisDef_1040 (g + r) × MatrixLinearNs2372.artinGaloisDef_1040 (g + r))
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := (a.l.val_fld_678 g r).1 _ _ ad.1
  have q : MatrixLinearNs2564 (polynomialRingsDef_854 (MatrixLinearNs1568 B r ⊕ (OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n))) fun u => Sum.elim (fun e => u (.inl (.inl e))) fun e =>
      u (.inr (.inl e)) := by
    rintro (e | e)
    exacts [mvpoly_poly_mem_lem_222 (Sum.inl (Sum.inl e)), mvpoly_poly_mem_lem_222 (Sum.inr (Sum.inl e))]
  have := (hR (fun e => v (.inl e)) (x 0).1).2
  rw [h.sp] at this
  replace := this (le_antisymm ((((a.l.val_fld_678 g r).1 _ _ hp.1).1 _ ad.1.1).1 ad.1).1 ((linear_recurrence_eq_lem_486 _ hp.1.1).1 hp.1).1) (prod_eq_lem_6 Δ)
    (fun i => u _ (mvpoly_poly_abs_mem_lem_16 q (R i)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact (hR (fun e => d t (.inl e)) (x t).1).1.2 (h5 t ht).1 i)) _ ad.1.2.2 linear_recurrence_eq_lem_500
  rwa [linear_recurrence_eq_lem_320, Submodule.smul_mem_iff _ (by simp)] at this
end MixedShimura.N
