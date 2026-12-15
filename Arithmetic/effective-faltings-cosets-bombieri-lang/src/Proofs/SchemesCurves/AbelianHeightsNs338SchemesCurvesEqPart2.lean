import Proofs.SchemesCurves.AbelianVarietyAddScheme138
import Proofs.SchemesCurves.AbelianHeightsNs338SumMem168
import Proofs.ComplexAnalytic.AbelianHeightsNs2PolyMatrixExists
import Proofs.MatrixLinear.ConeMatrixMatrix30

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem schemes_curves_eq_lem_1816 {K : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {R R' R'' : Type} [CommRing R]
    [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'')
      (P : SchemesCurvesPointsNs2 A i) :
    SchemesCurvesPointsNs2.schemesCurvesDef_528 A ψ' h' (SchemesCurvesPointsNs2.schemesCurvesDef_528 A ψ h P) = SchemesCurvesPointsNs2.schemesCurvesDef_528 A χ h'' P := by
  subst w
  apply SchemesCurvesPointsNs2.ext
  show CategoryTheory.CategoryStruct.comp (schemesCurvesDef_794 ψ')
    (CategoryTheory.CategoryStruct.comp (schemesCurvesDef_794 ψ) P.schemesCurvesDef) = _
  rw [← CategoryTheory.Category.assoc, schemes_curves_eq_lem_1108]
  rfl

variable {K : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits ExplicitBounds.AbelianVariety.Complex TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem matrix_eq_lem_1340 {F : artinGaloisDef_1604} {B : SchemesCurvesPointsNs F}
    {φ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B} (h : SchemesCurvesNs526 φ) (a : SchemesCurvesStruct228 A)
    (b : SchemesCurvesStruct228 B) :
    ∃ J : Matrix (Fin (schemesCurvesDef_874 B)) (Fin (schemesCurvesDef_874 A)) artinGaloisDef_782,
      ∀ (e : artinGaloisDef_782 →+* ℂ) σ σ' (p : e.comp (algebraMap K artinGaloisDef_782) = σ)
      (p' : e.comp (algebraMap F artinGaloisDef_782) = σ') (u : _ →+ SchemesCurvesPointsNs2 A σ)
        (v : _ →+ SchemesCurvesPointsNs2 B σ'), SchemesCurvesStruct122 a.t u → SchemesCurvesStruct122 b.t v →
        ∀ z, core_arithmetic_eq_lem_19234 h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := schemes_curves_eq_lem_3434 A
  have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : artinGaloisDef_782 →+* ℂ := (IsAlgClosed.lift : artinGaloisDef_782 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := a.exp (e₀.comp (algebraMap K artinGaloisDef_782))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F artinGaloisDef_782))
  obtain ⟨c, hc⟩ := C.det_deriv_exists_lem (C.schemes_curves_iff_lem_172.1 (u₀.map_zero ▸ h_ne_zero_hyp_810.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] artinGaloisDef_782)) ⟶ schemeDef_138 A := pullback.lift
    (Affine.schemesCurvesDef_170 (includeLeft (R := K) (S := K) (B := artinGaloisDef_782)).toRingHom ≫
      Complex.IsSchemesCurvesExistsPred136 C.θ)
    (Affine.schemesCurvesDef_170 (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show Complex.IsSchemesCurvesExistsPred136 C.θ ≫ A.X.hom = Affine.schemesCurvesDef_170
        (algebraMap K C.S) from Over.w C.θ,
        ← Affine.schemes_curves_eq_lem_3210, ← Affine.schemes_curves_eq_lem_3210]
      exact congrArg Affine.schemesCurvesDef_170 (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : artinGaloisDef_782 →+* Ω)
    (P : SchemesCurvesPointsNs2 A (e.comp (algebraMap K artinGaloisDef_782)))
      (w : C.S ⊗[K] artinGaloisDef_782 →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) →
        (∀ q, w (1 ⊗ₜ q) = e q) →
      P.schemesCurvesDef = Affine.schemesCurvesDef_170 z ≫ Complex.IsSchemesCurvesExistsPred136 C.θ →
        (core_arithmetic_eq_lem_19234 h e rfl rfl P).schemesCurvesDef = Affine.schemesCurvesDef_170 w ≫ j ≫ schemesCurvesDef_524 h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ schemesCurvesDef_524 h) (pullback.hom_ext ?_ ?_)
    · rw [schemes_curves_eq_lem_300, Category.assoc, pullback.lift_fst, ← Category.assoc,
        ← Affine.schemes_curves_eq_lem_3210, h3]
      exact congrArg (Affine.schemesCurvesDef_170 · ≫ _) (RingHom.ext h1).symm
    · rw [schemes_curves_eq_lem_1268, Category.assoc, pullback.lift_snd, ← Affine.schemes_curves_eq_lem_3210]
      exact congrArg Affine.schemesCurvesDef_170 (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (Affine.schemesCurvesDef_170 (productMap ((Algebra.ofId K artinGaloisDef_782).comp C.o)
    (AlgHom.id K artinGaloisDef_782)).toRingHom ≫
      j ≫ schemesCurvesDef_524 h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id artinGaloisDef_782) 0 _ ((Algebra.ofId K artinGaloisDef_782).comp C.o).toRingHom (by
      simp) (by simp)
      (congrArg Complex.IsSchemesCurvesExistsPred136 C.exp_norm_eq_lem), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (SchemesCurvesPointsNs2.schemesCurvesDef_528 B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (Affine.schemesCurvesDef_170 e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    diff_deriv_sum_eq_lem_4 (schemes_curves_prop_lem_1290 C.o fun a =>
      mvpoly_poly_eq_lem_2402 (n := schemesCurvesDef_874 A) C.o.toRingHom a 0) _ h0
        (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K artinGaloisDef_782), ?_⟩
  rintro e _ _ rfl rfl u v hu core_arithmetic_eq_lem_15176 z
  obtain ⟨L, M, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := hc _ _ u (schemes_curves_prop_lem_1098 hu)
  obtain rfl := hu.deriv.unique sqrtNormIntegralDef
  obtain ⟨-, c2⟩ := det_eq_of_matrix_lem_164 core_arithmetic_le_lem_1308
  obtain ⟨Z, z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := C.convex_measure_prop_lem_20 (schemes_curves_prop_lem_1098 hu)
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2⟩ : ∃ Y : _ → C.S ⊗[K] artinGaloisDef_782 →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K artinGaloisDef_782)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, matrix_linear_mem_lem_1776 x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have h_val_hyp_172 : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← core_arithmetic_le_lem_1694, ← y2 x, ← map_mul]
    simp
  have IsWittSubspaceLtPred50 : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [h_val_hyp_172] using (matrix_linear_ne_zero_lem_38 a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have sumDef_200 : Y 0 = e.comp (productMap ((Algebra.ofId K artinGaloisDef_782).comp C.o)
    (AlgHom.id K artinGaloisDef_782)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [h_val_hyp_172, z0]
      | add a b h k => simp only [map_add, h, k]
  have h_eventually_hyp_96 : ∀ᶠ x in 𝓝 0, (((core_arithmetic_eq_lem_19234 h e rfl rfl).comp u) x).schemesCurvesDef = Affine.schemesCurvesDef_170
    (Y x) ≫ j ≫ schemesCurvesDef_524 h :=
    matrix_linear_mem_lem_616.mono fun x hx => key e _ _ _ (core_arithmetic_le_lem_1694 x) (y2 x) hx
  have hw : SchemesCurvesNs788 ((core_arithmetic_eq_lem_19234 h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := diff_eventually_lem_6 _ IsWittSubspaceLtPred50 (h_eventually_hyp_96.self_of_nhds ▸ hs) s
    exact ⟨(linear_recurrence_eq_lem_486.and h_eventually_hyp_96).mono fun x hx => hx.2 ▸ hx.1,
      linear_recurrence_eq_lem_500.congr_of_eventuallyEq (h_eventually_hyp_96.mono fun x hx => congrArg (sectionValue · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.artin_galois_prop_lem_1672 _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact core_arithmetic_eq_lem_15176.mem)).2.hasFDerivAt
  refine ((submodule_exists_lem_40 core_arithmetic_eq_lem_15176).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i =>
    ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.wittSubspaceDef_16 l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (matrix_linear_mem_lem_616.mono fun x hx => by simp only [hx, C.schemes_curves_eq_lem_3948])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (h_eventually_hyp_96.mono fun x hx => congrArg (sectionValue · b.U (b.t i)) hx), hc' i e _ Y sumDef_200 y2 IsWittSubspaceLtPred50,
      Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, core_arithmetic_le_lem_1694, ← k, SchemesCurvesNs632.wittSubspaceDef_16]

theorem schemes_curves_eq_zero_of_submodule_lem_2 {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H]
    [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤)
      (d : AbelianHeightsNs2.IsPolyMatrixEventuallyPred u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ,
      smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ :=
    Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ConvexMeasureNs1662
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

open Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {σ : K →+* ℂ} {V : A.X.left.Opens}

theorem schemes_curves_frequently_lem {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ SchemesCurvesPointsNs2 A σ} (k : SchemesCurvesStruct122 t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).schemesCurvesDef ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).schemesCurvesDef ⁻¹ᵁ V ∧
          p z = q z * sectionValue (u z).schemesCurvesDef V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).schemesCurvesDef (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := schemes_curves_exists_lem_268 (S := R) θ
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.isOpen_iff.1 (k.artin_galois_prop_lem_1672 U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) :=
    ⟨(Affine.schemes_curves_eq_lem_3568 (R := R) θ (u a).schemesCurvesDef (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self abelianHeightsDef_526) (Set.mem_univ x)))).choose⟩
  choose! Z IsConvexMeasureExistsPred82 using fun z (m : z ∈ Metric.ball a r) =>
    Affine.schemes_curves_eq_lem_3568 (R := R) θ (u z).schemesCurvesDef (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have matrix_linear_eq_lem_6810 : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((analytic_prop_of_diff_on_diff_lem (k.artin_galois_prop_lem_1672 U s').1 (k.artin_galois_prop_lem_1672 U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [IsConvexMeasureExistsPred82 z m]
        exact (schemes_curves_le_lem_438 h₁ _).2 s'
  refine ⟨r, abelianHeightsDef_526, fun b m v => ?_⟩
  obtain ⟨f, g, linear_recurrence_eq_lem_96, e⟩ := schemes_curves_ne_zero_lem_150 (S := R) θ (z₀ := Z b) (IsConvexMeasureExistsPred82 b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨matrix_linear_eq_lem_6810 g z n, matrix_linear_eq_lem_6810 f z n, fun q => linear_recurrence_eq_lem_96
    ((matrix_linear_eq_lem_6810 f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [IsConvexMeasureExistsPred82 z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem schemes_curves_eq_lem_1118 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ SchemesCurvesPointsNs2 A σ} (k : SchemesCurvesStruct122 t u)
    (s : Γ(A.X.left, V)) :
      TorusFourierNs22.MatrixLinearNs94.IsMvpolyPolyFrequentlyPred fun z => sectionValue (u z).schemesCurvesDef V s := by
  choose r abelianHeightsDef_526 h using schemes_curves_frequently_lem k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).schemesCurvesDef ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a),
    ⊤ ≤ (u b).schemesCurvesDef ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (abelianHeightsDef_526 a))
  have c : closure {z | ⊤ ≤ (u z).schemesCurvesDef ⁻¹ᵁ V} = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, abelianHeightsDef_526 a, fun z q => by
      obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  have := e a (Metric.mem_ball_self (abelianHeightsDef_526 a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (abelianHeightsDef_526 a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem compact_exists_of_submodule_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ConvexMeasureNs1662 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

variable {K : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type}
    [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ SchemesCurvesPointsNs2 A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : SchemesCurvesPointsNs2 A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem schemes_curves_eq_lem_170 {x y : ι → ℂ} (h : AbelianHeightsNs2.IsPolyMatrixExistsPred x y) (i j : ι) :
    x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem schemes_curves_iff_lem_134 {x y : ι → ℂ} (h : AbelianHeightsNs2.IsPolyMatrixExistsPred x y) (j : ι) :
    x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem mvpoly_poly_ne_zero_lem_224 (k : SchemesCurvesStruct122 t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : AbelianHeightsNs2.ComplexAnalyticNs26 π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : SchemesCurvesPointsNs2 A σ, ⊤ ≤ Q.schemesCurvesDef ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r =>
          sectionValue Q.schemesCurvesDef V (t r)) P = 0 := by
  classical
  have matrixLinearDef_510 : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have polynomial_rings_prop_lem_664 : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp matrixLinearDef_510) i
  have matrix_linear_eq_lem_6810 : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    analytic_prop_of_diff_on_diff_lem isOpen_univ (polynomial_rings_prop_lem_664 i).differentiableOn a trivial
  obtain ⟨C, hC, convex_measure_exists_lem_240⟩ := compact_exists_of_submodule_lem s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          sectionValue (u z).schemesCurvesDef V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          sectionValue (u z).schemesCurvesDef V (t r)) P = 0 := fun p => by
    refine TorusFourierNs22.MatrixLinearNs94.mvpoly_poly_ne_zero_of_finrank_compact_lem_2 (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact TorusFourierNs22.MatrixLinearNs94.matrix_linear_eq_lem_12884 (matrix_linear_eq_lem_6810 p.1) (matrix_linear_eq_lem_6810 p.2)
      | some r => exact schemes_curves_eq_lem_1118 k (t r)
    · obtain ⟨y, hy, m⟩ := convex_measure_exists_lem_240 z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, schemes_curves_eq_lem_170 b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, schemes_curves_eq_lem_170 b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none =>
    exact (matrix_linear_eq_lem_6810 i z).continuousAt.div (matrix_linear_eq_lem_6810 j z).continuousAt ((schemes_curves_iff_lem_134 b j).1 n)
  | some r =>
    exact ((k.artin_galois_prop_lem_1672 V (t r)).2.differentiableAt ((k.artin_galois_prop_lem_1672 V (t r)).1.mem_nhds hQ)).continuousAt

theorem matrix_eq_of_submodule_lem_14 (k : SchemesCurvesStruct122 t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : AbelianHeightsNs2.ComplexAnalyticNs26 π f)
    (e' : AbelianHeightsNs2.ComplexAnalyticNs26 π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ}
      (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → AbelianHeightsNs2.IsPolyMatrixExistsPred (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, SchemesCurvesPointsNs2.schemesCurvesDef_528 A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := mvpoly_poly_ne_zero_lem_224 k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ :=
    TorusFourierNs22.MatrixLinearNs94.matrix_eq_of_mvpoly_poly_lem_16 e'
    (m.comp (κ.comp ((SchemesCurvesPointsNs2.schemesCurvesDef_528 A _ c').comp u)))
    (τ := fun z r => sectionValue (u z).schemesCurvesDef V (t r)) (analyticAt_pi_iff.2 fun j =>
      analytic_prop_of_diff_on_diff_lem (k.artin_galois_prop_lem_1672 V (t j)).1 (k.artin_galois_prop_lem_1672 V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.artin_galois_prop_lem_1672 V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := schemes_curves_le_lem_438 hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.combinatorics_graph_eq_lem_462 (κ (SchemesCurvesPointsNs2.schemesCurvesDef_528 A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (schemes_curves_iff_lem_134 p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (SchemesCurvesPointsNs2.schemesCurvesDef_528 A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (schemes_curves_eq_lem_170 p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : SchemesCurvesPointsNs2.schemesCurvesDef_528 A _ c' (u x) = Q := by
    rw [← hx, schemes_curves_eq_lem_1816 (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply SchemesCurvesPointsNs2.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.schemesCurvesDef = _
    simp
  rw [← this]
  rfl

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end
