import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
import Proofs.ComplexAnalytic.CoreArithmeticNs3214MvpolyPolyNe
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
theorem polynomial_rings_eq_lem_4952 : MatrixLinearStruct34 → IsMatrixExistsPred110 → IsDetExistsPred8 := by
  intro o t1 σ J J' G G' P Z ε hP pj g matrixLinearDef_936
  have cl := o.MatrixLinearNs1394 σ.N' J' G'
  have h_mem_hyp_4370 := o.MatrixLinearNs1394 σ.N J G
  have k := fun x (m : x ∈ cone_2 G') => hP.matrix_linear_nonempty_lem_12 ℂ (RingHom.id ℂ) x ((cl _).1.2 m)
  refine ⟨?_, fun e he => ?_⟩
  · choose x m hx using fun z : Z.M => pj.lines.2.le ⟨z, rfl⟩
    choose B hB using fun z => (k _ (m z)).1
    refine ⟨fun i z => matrix_linear_iff_of_submodule_lem_24 (g *ᵥ P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) (B z) (x z) i), fun x' m' β z i h0 e => ?_⟩
    obtain ⟨a, a0, e1⟩ := (((cl _).2.2.2.1 m'.1).2.2 _ (m z).1).1 (e.symm.trans (hx z).symm)
    have h1 := (MatrixLinearSysNs.hom hP h0 a0).1
    have e2 : P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (a • x') i = P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) β x' i :=
      funext fun j => MatrixLinearSysNs.matrix_linear_eq_of_mvpoly_poly_lem_4 (((hP.hom β).2.2 i).2 j) (hP.hom β).1 a0 x'
    rw [← e1] at h1 e2
    obtain ⟨t, ht⟩ := (((k _ (m z)).2 β h1).2 _ (hB z)).1 i
    have t0 : t ≠ 0 := fun t0 => (((k _ (m z)).2 _ (hB z)).1 i).1 (by rw [ht, t0, zero_smul])
    dsimp only
    rw [ht, mulVec_smul, (h_mem_hyp_4370 _).2.2.1 t t0, e2]
  have key : ∀ (c : ComplexAnalyticNs64 (σ.r * σ.n) Z.M) p x β i, IsDiffMemPred c → ConvexMeasureNs1122 G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
      IsMatrixLinearEventuallyPred (e i) c (fun y => g *ᵥ P.IsConvexMeasureExistsPred2 (RingHom.id ℂ) β (p y) i) x := fun c p x β i hc hp h0 => by
    refine ⟨hc, hp.1, ?_⟩
    filter_upwards [hp.2, (AnalyticAt.comp (g := fun z => eval z (P.h β)) (MatrixLinearSysNs.mvpoly_poly_supp_le_lem_98 _ _)
      hp.2.self_of_nhds.1.1).continuousAt.eventually_ne h0] with y u n1
    refine ⟨((LinearMap.toContinuousLinearMap g.mulVecLin).analyticAt _).comp
      (((t1 σ J J' G G' P Z ε hP pj).2.2 p y β u.1.1 n1).1 i), fun z => (((k _ u.2.1).2 β n1).1 i).1 ?_,
      (he _ u.2.1 β _ i n1 u.2.2.1.symm).symm⟩
    exact Matrix.eq_zero_of_mulVec_eq_zero matrixLinearDef_936 z
  refine ⟨fun i x => ?_, key⟩
  obtain ⟨p, hp⟩ := (pj.artin_galois_prop_lem_1672 _).1 (Z.artin_galois_prop_lem_1672 x) x (mem_chart_source _ x)
  obtain ⟨β, h0⟩ := (k _ hp.2.self_of_nhds.2.1).1
  exact ⟨_, _, key _ p x β i (Z.artin_galois_prop_lem_1672 x) hp h0⟩

end ProjectiveVarieties.CoreArithmeticNs3214
