import Proofs.ArtinGalois.PComplexAnalytic2

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisNs298.P
open MatrixLinearNs2372 OptimalSubvarieties Matrix Complex MvPolynomial
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436 Le)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht IsMvpolyPolyCoeffNeZeroPred absDef_560 CardStruct)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M R : ℕ}

def IsMvpolyPolyExistsPred172 (g r M b : ℕ) : Prop := ∀ c₀ : tensorLiouvilleDef_74 g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (tensorLiouvilleDef_74 g r M)) ℤ),
  (∀ f ∈ 𝓔, CurveReduction.MatrixLinearNs1270 f b (2 ^ b) ∧ ∀ T ∈ absDef_574 g r, OptimalSubvarieties.co M T c₀ ≠ 0 →
    aeval (fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) c₀ T)) f = 0) ∧
  ∀ x : tensorLiouvilleDef_74 g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) x) f = 0) → MatrixLinearNs2764 (IsCoreArithmeticIffPred24 g M) x →
    ∃ T ∈ absDef_574 g r, OptimalSubvarieties.co M T c₀ ≠ 0 ∧ F.linear_recurrence_le_lem (OptimalSubvarieties.co M) c₀ T = x

theorem matrix_linear_prop_of_deg_lem {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) (i₀ : Fin D.n) {x y : tensorLiouvilleDef_74 g r M → ℂ} (h : ConvexMeasureNs1122 x y) :
    ConvexMeasureNs1122 (prod_eq_lem_2 D.α x) (prod_eq_lem_2 D.α y) := by
  obtain ⟨s, s0, rfl⟩ := h
  refine ⟨s ^ (D.α i₀).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  simp only [prod_eq_lem_2, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← (D.hom i i₀).1, Finsupp.degree_apply]

theorem core_arithmetic_ne_zero_lem_678 {κ : Type} {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) (i : κ) : y i ≠ 0 ↔ x i ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  simp [s0]

theorem artin_galois_eq_lem_7100 (eq : IsMvpolyPolyExistsPred172 g r M R) {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) (dg : ∀ i, (D.α i).degree + 1 ≤ R) {p : ArtinGaloisNs1088 (g + r)}
    (hp : p ∈ absDef_574 g r) (off : MatrixLinearNs2764 (IsCoreArithmeticIffPred24 g M) (OptimalSubvarieties.co M p)) {c : tensorLiouvilleDef_74 g r M} (hc : OptimalSubvarieties.co M p c ≠ 0) {i₀ : Fin D.n}
    (hi : D.θ p i₀ ≠ 0) {σ : Type} {S ξ : σ → ℂ}
    (rel : ∀ f : MvPolynomial σ ℤ, CurveReduction.MatrixLinearNs1270 f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0) (ne : ∀ i, S i ≠ 0 → ξ i ≠ 0)
    {IsPolynomialRingsIffPred36 : σ} {primeDef_258 : tensorLiouvilleDef_74 g r M → σ} {h_step_hyp_48574 : Fin D.n → σ} (hz : S IsPolynomialRingsIffPred36 = MatrixLinearNs1842.hasDerivDef_8 M) (hz' : ξ IsPolynomialRingsIffPred36 = MatrixLinearNs1842.hasDerivDef_8 M)
    (hx : S ∘ primeDef_258 = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) c p) (hy : S ∘ h_step_hyp_48574 = F.linear_recurrence_le_lem D.θ i₀ p) :
    ∃ T ∈ absDef_574 g r, ConvexMeasureNs1122 (OptimalSubvarieties.co M T) (ξ ∘ primeDef_258) ∧ D.θ T i₀ ≠ 0 ∧ F.linear_recurrence_le_lem D.θ i₀ T = ξ ∘ h_step_hyp_48574 := by
  obtain ⟨𝓔, e1, e2⟩ := eq c
  have p1 : ConvexMeasureNs1122 (OptimalSubvarieties.co M p) (S ∘ primeDef_258) := hx ▸ mvpoly_poly_iff_lem_150 hc
  have nz : ∀ k, OptimalSubvarieties.co M p k ≠ 0 → (ξ ∘ primeDef_258) k ≠ 0 := fun k h => ne _ ((core_arithmetic_ne_zero_lem_678 p1 k).2 h)
  have el : ∀ t : σ → ℂ, (t ∘ fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim IsPolynomialRingsIffPred36 primeDef_258) = fun o => o.elim (t IsPolynomialRingsIffPred36) (t ∘ primeDef_258) :=
    fun t => funext fun o => by cases o <;> rfl
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := e2 (ξ ∘ primeDef_258) (fun f hf => by
      have := rel _ (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (e1 f hf).1 fun o => o.elim IsPolynomialRingsIffPred36 primeDef_258) (by
        rw [aeval_rename, el, hz, hx]; exact (e1 f hf).2 p hp hc)
      rwa [aeval_rename, el, hz'] at this)
    ⟨off.1.imp fun U h => ⟨h.1, Finset.prod_ne_zero_iff.2 fun k hk => nz _ (Finset.prod_ne_zero_iff.1 h.2 k hk)⟩,
      fun o => (off.2 o).imp fun k => nz _⟩
  have p2 : ConvexMeasureNs1122 (OptimalSubvarieties.co M T) (ξ ∘ primeDef_258) := matrix_linear_le_lem_2088 ▸ mvpoly_poly_iff_lem_150 t2
  have m0 : prod_eq_lem_2 D.α (ξ ∘ primeDef_258) i₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (nz k fun z =>
    Finset.prod_ne_zero_iff.1 hi k hk (show OptimalSubvarieties.co M p k ^ _ = 0 by
      rw [z]; exact zero_pow (Finsupp.mem_support_iff.1 hk)))
  refine ⟨T, t1, p2, (core_arithmetic_ne_zero_lem_678 (matrix_linear_prop_of_deg_lem D i₀ p2) i₀).1 m0, funext fun i => ?_⟩
  have ev : ∀ t : σ → ℂ, aeval t (X (h_step_hyp_48574 i) * rename primeDef_258 (monomial (D.α i₀) (1 : ℤ)) - rename primeDef_258 (monomial (D.α i) 1)) =
      (t ∘ h_step_hyp_48574) i * prod_eq_lem_2 D.α (t ∘ primeDef_258) i₀ - prod_eq_lem_2 D.α (t ∘ primeDef_258) i := fun t => by
    simp only [map_sub, map_mul, aeval_X, aeval_rename, aeval_monomial, map_one, one_mul, prod_eq_lem_2, Function.comp_apply]
  have := rel _ (((((CurveReduction.MatrixLinearNs1270.X (h_step_hyp_48574 i)).mul (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (mvpoly_poly_le_of_deg_lem (D.α i₀)) primeDef_258)).mono (by have := dg i₀; omega) le_rfl).core_arithmetic_prop_lem_12
    ((coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (mvpoly_poly_le_of_deg_lem (D.α i)) primeDef_258).mono (by have := dg i; omega) le_rfl)).mono le_rfl (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by have := dg i; omega)
      linarith)) (by
    rw [ev, hy, sub_eq_zero, ← eq_div_iff ((core_arithmetic_ne_zero_lem_678 (matrix_linear_prop_of_deg_lem D i₀ p1) i₀).2 hi)]
    exact (congrFun (artin_galois_eq_lem_1958 (matrix_linear_prop_of_deg_lem D i₀ p1)) (i, i₀)).symm)
  rw [ev, sub_eq_zero, ← eq_div_iff m0] at this
  exact (congrFun (artin_galois_eq_lem_1958 (matrix_linear_prop_of_deg_lem D i₀ p2)) (i, i₀)).symm.trans this.symm

structure ConvexMeasureNs860 (g r M R : ℕ) where
  (𝔲 val_fld_1400 : Sub r)
  D : TensorLiouvilleNs16 g r M 𝔲
  D₁ : TensorLiouvilleNs16 g r M val_fld_1400
  (𝔮 𝔟 val_fld_1926 : Lie (g + r))
  (p q : ArtinGaloisNs1088 (g + r))
  (m n m' b : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ Fin D.n) ℤ)
  𝒬 : Set (MvPolynomial (Fin n ⊕ tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₂ : Fin n → Fin m'
  e₃ : Fin m'
  (c c' : tensorLiouvilleDef_74 g r M)
  i : Fin D.n
  i' : Fin D₁.n
  G : PolynomialRingsStruct232
  l : coreArithmeticDef_1042
  rk : IsFinrankSubmoduleAbsLePred
  eq : IsMvpolyPolyExistsPred172 g r M R
  off : ∀ T ∈ absDef_574 g r, MatrixLinearNs2764 (IsCoreArithmeticIffPred24 g M) (OptimalSubvarieties.co M T)
  al : D.WittSubspaceNs1056 ∧ D₁.WittSubspaceNs1056
  mvpolyPolyIdealDef_142 : ∀ T ∈ absDef_574 g r, D.mvpolyPolyIdealDef_142 T = OptimalSubvarieties.artinGaloisDef_56 F.AlgebraicNumbers (D.θ T) ∧ D₁.mvpolyPolyIdealDef_142 T = OptimalSubvarieties.artinGaloisDef_56 F.AlgebraicNumbers (D₁.θ T)
  matrix_linear_eventually_lem_124 : ∀ T T', OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T → T' ∈ OptimalSubvarieties.submoduleAbsDef 𝔟 T → OptimalSubvarieties.ConvexMeasureNs1540 val_fld_1926 T' → IsComplexAnalyticEqPred292 F.AlgebraicNumbers (D.θ T) (D₁.θ T')
  dg : (∀ i, (D.α i).degree + 1 ≤ R) ∧ ∀ i, (D₁.α i).degree + 1 ≤ R
  sl : ConvexMeasureNs80 𝔮 𝔟 val_fld_1926 val_fld_1400
  hu : subsetEqualIndicator g 𝔲 ≤ 𝔟
  hp : OptimalSubvarieties.ConvexMeasureNs1540 𝔮 p
  hq : OptimalSubvarieties.ConvexMeasureNs1540 val_fld_1926 q
  polynomialRingsDef_1072 : q ∈ OptimalSubvarieties.submoduleAbsDef 𝔟 p
  full : OptimalSubvarieties.finrankDef_12 𝔟 p ≤ OptimalSubvarieties.finrankDef_12 (𝔟 ⊓ tensorLiouvilleDef_70 𝔲 p) p
  hb : 2 * b ≤ R
  h𝒢 : CoreArithmeticNs1386 b 𝒢
  val_fld_2712 : CoreArithmeticNs1386 b 𝒬
  pair : ∀ p ∈ absDef_574 g r, ∀ p' ∈ absDef_574 g r, (∀ F ∈ 𝒬, aeval (Sum.elim (a ∘ e₂) fun k : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M =>
    OptimalSubvarieties.co M p k.1 * OptimalSubvarieties.co M p' k.2) F = 0) ↔ ∃ δ ∈ artin_galois_eq_lem_4852 g r M, ∃ δ' ∈ artin_galois_eq_lem_4852 g r M,
      OptimalSubvarieties.ConvexMeasureNs1540 𝔮 (arithmeticAction δ.1 p) ∧ OptimalSubvarieties.ConvexMeasureNs1540 val_fld_1926 (arithmeticAction δ'.1 p') ∧ arithmeticAction δ'.1 p' ∈ OptimalSubvarieties.submoduleAbsDef 𝔟 (arithmeticAction δ.1 p)
  alg : ∀ i, a i ∈ F.AlgebraicNumbers
  hasDerivDef_8 : a e₃ = MatrixLinearNs1842.hasDerivDef_8 M
  mem : p ∈ TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 (a ∘ e₁)
  IsAbsExistsPred342 : ¬ D.CoreArithmeticNs78 (TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 (a ∘ e₁)) p
  ne : OptimalSubvarieties.co M p c ≠ 0 ∧ OptimalSubvarieties.co M q c' ≠ 0 ∧ D.θ p i ≠ 0 ∧ D₁.θ q i' ≠ 0

theorem matrix_linear_le_of_card_lem_2 (G : PolynomialRingsStruct232) {𝔲 : Sub r} {D : TensorLiouvilleNs16 g r M 𝔲} (al : D.WittSubspaceNs1056) {T τ : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r)
    (h : τ ∈ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers T) : D.matrixLinearDef_510 (D.coreArithmeticDef_62 τ) ≤ D.matrixLinearDef_510 (D.coreArithmeticDef_62 T) :=
  D.tensor_liouville_le_lem_152 G ((al.1.least τ h.1).2 ⟨(al.1.least T hT).1.1,
    ((G.f.val_fld_6206 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 F.AlgebraicNumbers inferInstance T hT).1 h⟩)

namespace ConvexMeasureNs860
variable (s : ConvexMeasureNs860 g r M R)
def x : tensorLiouvilleDef_74 g r M → ℂ := F.linear_recurrence_le_lem (OptimalSubvarieties.co M) s.c s.p
def x' : tensorLiouvilleDef_74 g r M → ℂ := F.linear_recurrence_le_lem (OptimalSubvarieties.co M) s.c' s.q
def y : Fin s.D.n → ℂ := F.linear_recurrence_le_lem s.D.θ s.i s.p
def y' : Fin s.D₁.n → ℂ := F.linear_recurrence_le_lem s.D₁.θ s.i' s.q

theorem matrix_linear_prop_of_matrix_lem {T T' : ArtinGaloisNs1088 (g + r)} (h : OptimalSubvarieties.ConvexMeasureNs1540 s.𝔮 T) (h' : OptimalSubvarieties.ConvexMeasureNs1540 s.val_fld_1926 T') (w : T' ∈ OptimalSubvarieties.submoduleAbsDef s.𝔟 T)
    (v : T ∈ TensorLiouvilleUltraNs (absDef_574 g r) s.D.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers T)
    (sd : s.D₁.matrixLinearDef_510 (s.D₁.coreArithmeticDef_62 T') ≤ s.D₁.matrixLinearDef_510 (s.D₁.coreArithmeticDef_62 s.q) + s.D₁.mvpolyPolyIdealDef_142 T') : s.D.mvpolyPolyIdealDef_142 T = 0 ∧ s.D₁.mvpolyPolyIdealDef_142 T' = 0 := by
  have r1 := artin_galois_le_lem_2340 s.rk (s.D.matrix_linear_ne_zero_of_matrix_lem_2 h.1) (s.D₁.matrix_linear_ne_zero_of_matrix_lem_2 h'.1) (s.matrix_linear_eventually_lem_124 T T' h w h')
  rw [← (s.mvpolyPolyIdealDef_142 T h.1).1, ← (s.mvpolyPolyIdealDef_142 T' h'.1).2] at r1
  suffices z : s.D.mvpolyPolyIdealDef_142 T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.IsAbsExistsPred342 ⟨s.D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers T, ((s.G.f.val_fld_3504 _ _ _ s.D.θ s.D.𝒯 s.D.model).2 (s.al.1.1.sub _ s.al.1.1.top).2 F.AlgebraicNumbers
    inferInstance T h.1).1, lo, abs_eq_lem_836 ((artin_galois_prop_of_mvpoly_poly_lem_344 _ s.D.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).submodule_mem_lem_6
      subset_rfl) v,
    Nat.one_le_iff_ne_zero.2 z, fun τ hτ => (matrix_linear_le_of_card_lem_2 s.G s.al.1 h.1 hτ).trans ?_⟩
  show _ ≤ s.D.matrixLinearDef_510 (s.D.coreArithmeticDef_62 s.p) + s.D.mvpolyPolyIdealDef_142 T
  obtain ⟨a1, a2, -⟩ := s.l.val_fld_3704 g r _ _ _ _ _ _ _ s.sl s.hu h w h'
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := s.l.val_fld_3704 g r _ _ _ _ _ _ _ s.sl s.hu s.hp s.polynomialRingsDef_1072 s.hq
  have c1 := s.hp.submodule_mem_lem_382 s.l h
  have c2 := s.hq.submodule_mem_lem_382 s.l h'
  have matrix_linear_eq_lem_12938 := finrank_submodule_le_lem_6 (inf_le_left : s.𝔟 ⊓ tensorLiouvilleDef_70 s.𝔲 T ≤ s.𝔟) T
  have combinatoricsGraphDef_634 := s.full
  have d1 := TensorLiouvilleNs16.finrank_eq_lem_24 s.l s.al.1 h.1
  have d2 := TensorLiouvilleNs16.finrank_eq_lem_24 s.l s.al.1 s.hp.1
  have d3 := TensorLiouvilleNs16.finrank_eq_lem_24 s.l s.al.2 h'.1
  have core_arithmetic_le_lem_3474 := TensorLiouvilleNs16.finrank_eq_lem_24 s.l s.al.2 s.hq.1
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : IsArtinGaloisPropPred116 R S I)
    (ia : Fin s.m' → σ) (primeDef_258 h_eq_hyp_1064 : tensorLiouvilleDef_74 g r M → σ) (h_step_hyp_48574 : Fin s.D.n → σ)
    (h_step_hyp_23426 : Fin s.D₁.n → σ) (ha : S ∘ ia = s.a) (hx : S ∘ primeDef_258 = s.x) (hx' : S ∘ h_eq_hyp_1064 = s.x') (hy : S ∘ h_step_hyp_48574 = s.y)
    (hy' : S ∘ h_step_hyp_23426 = s.y') (IsAbelianHeightsLePred24 : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T T' : ArtinGaloisNs1088 (g + r)), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.AlgebraicNumbers P → eval ξ P = 0 → P ∈ I) ∧
      OptimalSubvarieties.ConvexMeasureNs1540 s.𝔮 T ∧ OptimalSubvarieties.ConvexMeasureNs1540 s.val_fld_1926 T' ∧ T' ∈ OptimalSubvarieties.submoduleAbsDef s.𝔟 T ∧ T ∈ TensorLiouvilleUltraNs (absDef_574 g r) s.D.θ s.𝒢 (s.a ∘ s.e₁) ∧
      s.p ∈ s.D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers T ∧ (s.D.θ T s.i ≠ 0 ∧ F.linear_recurrence_le_lem s.D.θ s.i T = ξ ∘ h_step_hyp_48574) ∧
      s.D₁.θ T' s.i' ≠ 0 ∧ F.linear_recurrence_le_lem s.D₁.θ s.i' T' = ξ ∘ h_step_hyp_23426 := by
  obtain ⟨ξ, z, mvpolyPolySuppDef_90⟩ := s.G.f.val_fld_3554 σ I F.AlgebraicNumbers hI.1 artin_galois_eq_lem_2002
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, CurveReduction.MatrixLinearNs1270 f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (core_arithmetic_le_lem_5630 ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (mvpolyPolySuppDef_90 _ (mvpoly_poly_mem_lem_214 _ i) ((eval_X i).trans k))))
  have matrix_linear_eq_lem_13958 : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (IsAbelianHeightsLePred24 i)
  have matrix_linear_mem_lem_1776 : S (ia s.e₃) = _ := (congrFun ha s.e₃).trans s.hasDerivDef_8
  have matrix_linear_ne_zero_lem_38 : ξ (ia s.e₃) = _ := (congrFun matrix_linear_eq_lem_13958 s.e₃).trans s.hasDerivDef_8
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := artin_galois_eq_lem_7100 s.eq s.D s.dg.1 s.hp.1 (s.off _ s.hp.1) s.ne.1 s.ne.2.2.1 rel ne matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 hx hy
  obtain ⟨T', u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := artin_galois_eq_lem_7100 s.eq s.D₁ s.dg.2 s.hq.1 (s.off _ s.hq.1) s.ne.2.1 s.ne.2.2.2 rel ne matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 hx' hy'
  have mvpoly_poly_eq_lem_1986 := s.hb
  have pp : ∀ {x y x' y' : tensorLiouvilleDef_74 g r M → ℂ}, ConvexMeasureNs1122 x y → ConvexMeasureNs1122 x' y' →
      ConvexMeasureNs1122 (fun k : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M => x k.1 * x' k.2) fun k => y k.1 * y' k.2 := by
    rintro x _ x' _ ⟨c, c0, rfl⟩ ⟨c', h_ne_zero_hyp_170, rfl⟩
    exact ⟨c * c', mul_ne_zero c0 h_ne_zero_hyp_170, funext fun k => mul_mul_mul_comm _ _ _ _⟩
  obtain ⟨δ, d1, δ', d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330⟩ := (s.pair T t1 T' u1).1 fun P hP => by
    obtain ⟨mvpolyPolyIdealDef_138, k, hk⟩ := s.val_fld_2712 P hP
    have ev : ∀ t : σ → ℂ, aeval t (aeval (Sum.elim (fun i => X (ia (s.e₂ i))) fun k : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M =>
        (X (primeDef_258 k.1) * X (h_eq_hyp_1064 k.2) : MvPolynomial σ ℤ)) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₂) fun k : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M => (t ∘ primeDef_258) k.1 * (t ∘ h_eq_hyp_1064) k.2) P := fun t => by
      rw [comp_aeval_apply]
      refine congrArg (fun u => aeval u P) (funext fun i => ?_)
      rcases i with i | i <;> simp
    rw [← artin_galois_iff_of_mvpoly_poly_lem_18 _ hk (pp t2 core_arithmetic_eq_lem_20322), ← matrix_linear_eq_lem_13958, ← ev]
    refine rel _ (artin_galois_prop_of_mvpoly_poly_lem_40 (b' := s.b) ((mvpolyPolyIdealDef_138.comp (E := 2) le_rfl ?_).mono le_rfl (by simp)) mvpoly_poly_eq_lem_1986 (by omega)) ?_
    · rintro (i | i)
      exacts [(CurveReduction.MatrixLinearNs1270.X _).mono one_le_two le_rfl, ((CurveReduction.MatrixLinearNs1270.X _).mul (CurveReduction.MatrixLinearNs1270.X _)).mono le_rfl (one_mul _).le]
    · rw [ev, ha, hx, hx', x, x', artin_galois_iff_of_mvpoly_poly_lem_18 _ hk (pp (mvpoly_poly_iff_lem_150 s.ne.1) (mvpoly_poly_iff_lem_150 s.ne.2.1))]
      exact (s.pair _ s.hp.1 _ s.hq.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simpa only [core_arithmetic_eq_lem_248] using And.intro s.hp (And.intro s.hq s.polynomialRingsDef_1072)⟩ P hP
  have witt_subspace_eq_lem_336 := s.D.combinatorics_graph_prop_lem_1018 s.G s.l d1 t1
  have core_arithmetic_exists_lem_182 := s.D₁.combinatorics_graph_prop_lem_1018 s.G s.l d2 u1
  have matrix_linear_ne_zero_lem_334 : ConvexMeasureNs1122 (s.D.θ T) (ξ ∘ h_step_hyp_48574) := matrix_linear_lt_lem_352 ▸ mvpoly_poly_iff_lem_150 matrix_linear_le_lem_2088
  have core_arithmetic_exists_lem_1208 : ConvexMeasureNs1122 (s.D.θ s.p) (S ∘ h_step_hyp_48574) := by rw [hy]; exact mvpoly_poly_iff_lem_150 s.ne.2.2.1
  refine ⟨ξ, _, _, z, mvpolyPolySuppDef_90, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, ⟨d3.1, fun P hP => ?_⟩, ⟨s.hp.1, ?_⟩, ⟨(core_arithmetic_ne_zero_lem_678 witt_subspace_eq_lem_336 _).2 matrix_linear_le_lem_2088,
    Eq.trans (funext fun i => congrFun (artin_galois_eq_lem_1958 witt_subspace_eq_lem_336) (i, s.i)) matrix_linear_lt_lem_352⟩, (core_arithmetic_ne_zero_lem_678 core_arithmetic_exists_lem_182 _).2 wittMvpolyPolyDef_84,
    Eq.trans (funext fun i => congrFun (artin_galois_eq_lem_1958 core_arithmetic_exists_lem_182) (i, s.i')) u4⟩
  · obtain ⟨mvpolyPolyIdealDef_138, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) h_step_hyp_48574) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ h_step_hyp_48574)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [artin_galois_iff_of_mvpoly_poly_lem_18 _ hk witt_subspace_eq_lem_336, ← artin_galois_iff_of_mvpoly_poly_lem_18 _ hk matrix_linear_ne_zero_lem_334, ← matrix_linear_eq_lem_13958, ← ev]
    refine rel _ (artin_galois_prop_of_mvpoly_poly_lem_40 (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 mvpolyPolyIdealDef_138 _) (by omega) (by omega)) ?_
    rw [ev, ha, artin_galois_iff_of_mvpoly_poly_lem_18 _ hk core_arithmetic_exists_lem_1208]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (mvpolyPolySuppDef_90 _ (artin_galois_eq_of_mvpoly_poly_lem_174 o h_step_hyp_48574) (by rw [eval_rename, artin_galois_iff_of_mvpoly_poly_lem_26 hk matrix_linear_ne_zero_lem_334, ← artin_galois_iff_of_mvpoly_poly_lem_26 hk witt_subspace_eq_lem_336]; exact h))
    rwa [eval_rename, artin_galois_iff_of_mvpoly_poly_lem_26 hk core_arithmetic_exists_lem_1208] at this

theorem core_arithmetic_eq_lem_13896 {σ : Type} {S ξ : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : IsArtinGaloisPropPred116 R S I)
    (mvpolyPolySuppDef_90 : ∀ P, Over F.AlgebraicNumbers P → eval ξ P = 0 → P ∈ I) {j : σ} (h : ξ j ∈ F.AlgebraicNumbers) : X j - C (S j) ∈ I := by
  have m := mvpolyPolySuppDef_90 _ (mvpoly_poly_eq_lem_54 j h) (by simp)
  have e : S j = ξ j := by simpa [sub_eq_zero] using hI.2.1 _ m
  rwa [e]

theorem witt_subspace_mem_lem_92 {I} (hI : IsArtinGaloisPropPred116 R (Sum.elim (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)) I)
    (IsAbelianHeightsLePred24 : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : Fin s.D.n) : X (.inr (.inr j)) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, mvpolyPolySuppDef_90, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, ⟨-, polynomial_rings_exists_lem_148⟩, a7, core_arithmetic_le_lem_6554⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => IsAbelianHeightsLePred24 (.inl i)
  have e : F.linear_recurrence_le_lem s.D₁.θ s.i' T' = s.y' := core_arithmetic_le_lem_6554.trans (funext fun i => by simpa [sub_eq_zero] using z _ (IsAbelianHeightsLePred24 (.inr i)))
  have k := (s.matrix_linear_prop_of_matrix_lem a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 (le_add_right (matrix_linear_le_of_card_lem_2 s.G s.al.2 s.hq.1 ⟨a2.1, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (artin_galois_iff_of_mvpoly_poly_lem_26 hk (mvpoly_poly_iff_lem_150 a7)).1 (by rw [e]; exact (artin_galois_iff_of_mvpoly_poly_lem_26 hk (mvpoly_poly_iff_lem_150 s.ne.2.2.2)).2 h)⟩))).1
  rw [(s.mvpolyPolyIdealDef_142 T a1.1).1, artin_galois_iff_lem_814 s.rk (s.D.matrix_linear_ne_zero_of_matrix_lem_2 a1.1)] at k
  exact core_arithmetic_eq_lem_13896 hI mvpolyPolySuppDef_90 (j := .inr (.inr j)) ((congrFun polynomial_rings_exists_lem_148 j).subst (motive := (· ∈ F.AlgebraicNumbers)) (k s.i j))

theorem witt_subspace_mem_lem_12 (wittSubspaceDef_750 : ∀ j, s.y j ∈ F.AlgebraicNumbers) {I}
    (hI : IsArtinGaloisPropPred116 R (Sum.elim (Sum.elim s.a s.y) (Sum.elim (Sum.elim s.x s.x') s.y')) I)
    (IsAbelianHeightsLePred24 : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : Fin s.D₁.n) : X (.inr (.inr j)) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, mvpolyPolySuppDef_90, a1, a2, a3, -, -, ⟨polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩, -, core_arithmetic_le_lem_6554⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inl (.inr i)) (fun i => .inr (.inr i))
    rfl rfl rfl rfl rfl fun i => IsAbelianHeightsLePred24 (.inl i)
  have e : F.linear_recurrence_le_lem s.D.θ s.i T = s.y := polynomial_rings_exists_lem_148.trans (funext fun i => by simpa [sub_eq_zero] using z _ (IsAbelianHeightsLePred24 (.inr i)))
  have k := artin_galois_le_lem_2340 s.rk (s.D.matrix_linear_ne_zero_of_matrix_lem_2 a1.1) (s.D₁.matrix_linear_ne_zero_of_matrix_lem_2 a2.1) (s.matrix_linear_eventually_lem_124 T T' a1 a3 a2)
  rw [(artin_galois_iff_lem_814 s.rk (s.D.matrix_linear_ne_zero_of_matrix_lem_2 a1.1)).2 fun c i => (congrFun (artin_galois_eq_lem_1958 (mvpoly_poly_iff_lem_150 polynomial_rings_le_lem_1056)) (i, c)).subst
    (motive := (· ∈ F.AlgebraicNumbers)) (by rw [e]; exact div_mem (wittSubspaceDef_750 i) (wittSubspaceDef_750 c)), Nat.le_zero,
    artin_galois_iff_lem_814 s.rk (s.D₁.matrix_linear_ne_zero_of_matrix_lem_2 a2.1)] at k
  exact core_arithmetic_eq_lem_13896 hI mvpolyPolySuppDef_90 (j := .inr (.inr j)) ((congrFun core_arithmetic_le_lem_6554 j).subst (motive := (· ∈ F.AlgebraicNumbers)) (k s.i' j))

def mvpoly_poly_exists_lem_6 (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ Fin s.D₁.n) ℤ) := {P | (CurveReduction.MatrixLinearNs1270 P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.D₁.θ s.q)) P = 0}

theorem lift (tac_step_4 : CoreArithmeticNs2920) (hR : ContainsSpecialLinear R) (c1 : Fintype.card (Fin s.m' ⊕ Fin s.D₁.n) ≤ R)
    (c2 : Fintype.card ((tensorLiouvilleDef_74 g r M ⊕ tensorLiouvilleDef_74 g r M) ⊕ Fin s.D.n) ≤ R) :
    ¬ s.D₁.CoreArithmeticNs78 (TensorLiouvilleUltraNs (absDef_574 g r) s.D₁.θ (s.mvpoly_poly_exists_lem_6 (E 3 R)) s.a) s.q := by
  rintro ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.val_fld_1576 _ _ _ s.D₁.θ s.D₁.𝒯 s.D₁.model).2 s.i').1 W abelianHeightsDef_260 ⟨_, complexAnalyticDef_38, s.ne.2.2.2⟩
  have matrix_eq_lem_2602 : ∀ P, P ∈ F.mvpolyPolyIdealDef_66 s.D₁.θ s.i' W ↔ ∀ τ ∈ W, s.D₁.θ τ s.i' ≠ 0 → eval (F.linear_recurrence_le_lem s.D₁.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, deriv_norm_integral_le_lem_2⟩ := tac_step_4 _ _ R hR c1 c2 (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)
    ((F.mvpolyPolyIdealDef_66 s.D₁.θ s.i' W).comap (schemesCurvesDef_666 s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (mvpoly_poly_weighted_homog_lt_lem _ _ P).symm.trans ((matrix_eq_lem_2602 _).1 (Ideal.mem_comap.1 h) _ complexAnalyticDef_38 s.ne.2.2.2),
      fun f a b => Ideal.mem_comap.2 <| (matrix_eq_lem_2602 _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := mvpoly_poly_weighted_homog_eq_lem_8 CurveReduction.ArtinGaloisNs678.core_arithmetic_eq_lem_192 a s.i'
        have polyPrimeDef_4 : Le 0 (E 2 R) (E 2 R) := Le.coreArithmeticDef_56 le_rfl
        rw [mvpoly_poly_weighted_homog_lt_lem, core_arithmetic_le_lem_5630, ← core_arithmetic_ne_zero_lem_70 _ _ (div_self t2), artin_galois_iff_of_mvpoly_poly_lem_18 _ p2 (mvpoly_poly_iff_lem_150 t2)]
        refine (complexAnalyticDef_128 t1).2 P ⟨⟨p1.mono (CoreArithmeticNs1418.matrix_linear_eq_lem_192 hR (polyPrimeDef_4.add polyPrimeDef_4).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.coreArithmeticDef_56 le_rfl) Le.abelian_heights_le_lem_14) (Le.mul (Le.pow (polyPrimeDef_4.add Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 c1)))
            (Le.pow Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 le_rfl)))
        · rw [← artin_galois_iff_of_mvpoly_poly_lem_18 _ p2 (mvpoly_poly_iff_lem_150 s.ne.2.2.2), core_arithmetic_ne_zero_lem_70 _ _ (div_self s.ne.2.2.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, mvpolyPolySuppDef_90, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, -, a7, core_arithmetic_le_lem_6554⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => by
      have := (deriv_norm_integral_le_lem_2 (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, schemesCurvesDef_666])
      rwa [map_sub, rename_X, rename_C] at this
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.mvpolyPolyIdealDef_66 s.D₁.θ s.i' W := fun Q => by
    have := deriv_norm_integral_le_lem_2 (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, schemesCurvesDef_666, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2.1, fun Q hQ k hk => (artin_galois_iff_of_mvpoly_poly_lem_26 hk (mvpoly_poly_iff_lem_150 a7)).1 (by
    rw [core_arithmetic_le_lem_6554, ← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have log_sum_prod_exists_lem : s.D₁.matrixLinearDef_510 W ≤ s.D₁.mvpolyPolyIdealDef_142 T' := s.D₁.tensor_liouville_le_lem_152 s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (mvpolyPolySuppDef_90 _ (artin_galois_eq_of_mvpoly_poly_lem_174 o _) (by
      rw [eval_rename, ← core_arithmetic_le_lem_6554]; exact (artin_galois_iff_of_mvpoly_poly_lem_26 hk (mvpoly_poly_iff_lem_150 a7)).2 h))) k hk⟩
  have := (s.matrix_linear_prop_of_matrix_lem a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 ((h_le_hyp_11112 T' m1).trans (Nat.add_le_add_left log_sum_prod_exists_lem _))).2
  exact absurd (complexAnalyticDef_66.trans log_sum_prod_exists_lem) (by omega)

end ConvexMeasureNs860
end ArtinGaloisNs298.P
