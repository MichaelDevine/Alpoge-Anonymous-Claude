import Proofs.CoreArithmetic.CoreArithmeticUnitPart3
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSchemesCurvesNs918
import Proofs.PolynomialRings.SchemesCurvesNs536PolynomialRings1264
import Proofs.ArtinGalois.KArtinGaloisEqPart3
import Proofs.PolynomialRings.KConvexMeasureEq
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEq
import Proofs.SchemesCurves.ArtinGaloisNs1956AddSchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesEq
import Proofs.MatrixLinear.GNormNeZero
import Proofs.SchemesCurves.GSchemesCurvesFrequently
import Proofs.PolynomialRings.GPolynomialRingsEqPart2
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesMem

namespace CoreArithmeticNs1650.SchemesCurvesNs450

open CoreArithmeticNs1462 CoreArithmeticNs1462.B.G
open ArtinGaloisNs790 SchemesCurvesNs36 Filter Topology Matrix CategoryTheory AlgebraicGeometry
open PolynomialRingsNs922 (IsPolynomialRingsExistsPred456)
variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type} [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ ArtinGaloisNs1088 A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : ArtinGaloisNs1088 A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem schemes_curves_eq_lem_3116 {x y : ι → ℂ} (h : IsPolynomialRingsExistsPred456 x y) (i j : ι) : x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem schemes_curves_iff_lem_106 {x y : ι → ℂ} (h : IsPolynomialRingsExistsPred456 x y) (j : ι) : x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem matrix_linear_eq_zero_of_matrix_lem_102 (k : SchemesCurvesStruct78 t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : CoreArithmeticNs2300.CoreArithmeticNs40 π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : ArtinGaloisNs1088 A σ, ⊤ ≤ Q.artinGaloisDef_16 ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r => ev Q.artinGaloisDef_16 V (t r)) P = 0 := by
  classical
  have matrixLinearDef_510 : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have polynomial_rings_prop_lem_664 : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp matrixLinearDef_510) i
  have matrix_linear_eq_lem_6810 : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    CoreArithmeticNs1168.K.analytic_prop_of_diff_on_diff_lem_2 isOpen_univ (polynomial_rings_prop_lem_664 i).differentiableOn a trivial
  obtain ⟨C, hC, convex_measure_exists_lem_240⟩ := compact_exists_of_submodule_lem_2 s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).artinGaloisDef_16 V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).artinGaloisDef_16 V (t r)) P = 0 := fun p => by
    refine mvpoly_poly_ne_zero_of_finrank_compact_lem (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact analytic_eq_zero_lem (matrix_linear_eq_lem_6810 p.1) (matrix_linear_eq_lem_6810 p.2)
      | some r => exact schemes_curves_eq_lem_3354 k (t r)
    · obtain ⟨y, hy, m⟩ := convex_measure_exists_lem_240 z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, schemes_curves_eq_lem_3116 b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, schemes_curves_eq_lem_3116 b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none => exact (matrix_linear_eq_lem_6810 i z).continuousAt.div (matrix_linear_eq_lem_6810 j z).continuousAt ((schemes_curves_iff_lem_106 b j).1 n)
  | some r => exact ((k.artin_galois_prop_lem_1672 V (t r)).2.differentiableAt ((k.artin_galois_prop_lem_1672 V (t r)).1.mem_nhds hQ)).continuousAt

theorem matrix_eq_of_submodule_lem_2 (k : SchemesCurvesStruct78 t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : CoreArithmeticNs2300.CoreArithmeticNs40 π f)
    (e' : CoreArithmeticNs2300.CoreArithmeticNs40 π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ} (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → IsPolynomialRingsExistsPred456 (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, ArtinGaloisNs1088.map A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := matrix_linear_eq_zero_of_matrix_lem_102 k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ := matrix_eq_of_mvpoly_poly_lem_8 e' (m.comp (κ.comp ((ArtinGaloisNs1088.map A _ c').comp u)))
    (τ := fun z r => ev (u z).artinGaloisDef_16 V (t r)) (analyticAt_pi_iff.2 fun j =>
      CoreArithmeticNs1168.K.analytic_prop_of_diff_on_diff_lem_2 (k.artin_galois_prop_lem_1672 V (t j)).1 (k.artin_galois_prop_lem_1672 V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.artin_galois_prop_lem_1672 V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := SchemesCurvesNs536.computable_eq_lem_1182 hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.combinatorics_graph_eq_lem_462 (κ (ArtinGaloisNs1088.map A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (schemes_curves_iff_lem_106 p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (ArtinGaloisNs1088.map A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (schemes_curves_eq_lem_3116 p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : ArtinGaloisNs1088.map A _ c' (u x) = Q := by
    rw [← hx, schemes_curves_eq_lem_1958 (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply ArtinGaloisNs1088.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.artinGaloisDef_16 = _
    simp
  rw [← this]
  rfl

end CoreArithmeticNs1650.SchemesCurvesNs450
