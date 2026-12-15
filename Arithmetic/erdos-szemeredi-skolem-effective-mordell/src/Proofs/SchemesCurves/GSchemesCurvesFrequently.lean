import Proofs.CoreArithmetic.CoreArithmeticUnitPart3
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSchemesCurvesNs918
import Proofs.PolynomialRings.SchemesCurvesNs536PolynomialRings1264
import Proofs.ArtinGalois.KArtinGaloisEqPart3
import Proofs.PolynomialRings.KConvexMeasureEq
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEq
import Proofs.SchemesCurves.ArtinGaloisNs1956AddSchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182
import Proofs.PolynomialRings.GMatrixLinearNs972
import Proofs.ConvexMeasure.KDiffDiffOn

namespace CoreArithmeticNs1462.B.G

open ArtinGaloisNs790 SchemesCurvesNs36 Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {σ : K →+* ℂ} {V : A.X.left.Opens}

open SchemesCurvesNs456 SchemesCurvesNs536 in
theorem schemes_curves_frequently_lem_8 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ ArtinGaloisNs1088 A σ} (k : SchemesCurvesStruct78 t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).artinGaloisDef_16 ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ V ∧ p z = q z * ev (u z).artinGaloisDef_16 V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).artinGaloisDef_16 (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := schemes_curves_exists_lem_270 (S := R) θ
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.isOpen_iff.1 (k.artin_galois_prop_lem_1672 U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) := ⟨(core_arithmetic_exists_of_abs_lem (R := R) θ (u a).artinGaloisDef_16 (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self abelianHeightsDef_526) (Set.mem_univ x)))).choose⟩
  choose! Z IsConvexMeasureExistsPred82 using fun z (m : z ∈ Metric.ball a r) => core_arithmetic_exists_of_abs_lem (R := R) θ (u z).artinGaloisDef_16 (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have matrix_linear_eq_lem_6810 : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((CoreArithmeticNs1168.K.analytic_prop_of_diff_on_diff_lem_2 (k.artin_galois_prop_lem_1672 U s').1 (k.artin_galois_prop_lem_1672 U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [IsConvexMeasureExistsPred82 z m]
        exact (computable_eq_lem_1182 h₁ _).2 s'
  refine ⟨r, abelianHeightsDef_526, fun b m v => ?_⟩
  obtain ⟨f, g, linear_recurrence_eq_lem_96, e⟩ := schemes_curves_ne_zero_lem_78 (S := R) θ (z₀ := Z b) (IsConvexMeasureExistsPred82 b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨matrix_linear_eq_lem_6810 g z n, matrix_linear_eq_lem_6810 f z n, fun q => linear_recurrence_eq_lem_96
    ((matrix_linear_eq_lem_6810 f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [IsConvexMeasureExistsPred82 z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem schemes_curves_eq_lem_3354 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ ArtinGaloisNs1088 A σ} (k : SchemesCurvesStruct78 t u)
    (s : Γ(A.X.left, V)) : MatrixLinearNs972 fun z => ev (u z).artinGaloisDef_16 V s := by
  choose r abelianHeightsDef_526 h using schemes_curves_frequently_lem_8 k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a), ⊤ ≤ (u b).artinGaloisDef_16 ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (abelianHeightsDef_526 a))
  have c : closure {z | ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ V} = Set.univ := IsClopen.eq_univ ⟨isClosed_closure,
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

theorem compact_exists_of_submodule_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end CoreArithmeticNs1462.B.G
