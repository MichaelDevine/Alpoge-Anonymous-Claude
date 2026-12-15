import Proofs.TensorLiouville.GCoreArithmeticEq
import Proofs.ArtinGalois.GNormSumLe
import Proofs.PolynomialRings.AAnalyticDetDeriv
import Proofs.CoreArithmetic.ComplexAnalyticNs6CoreArithmeticEq
import Proofs.ComplexAnalytic.PPolynomialRingsNs712

set_option autoImplicit false
noncomputable section
namespace MixedShimura.G
open Matrix MvPolynomial Filter Topology Metric PureShimura MixedShimura.A
open Function (Injective ne_iff)
open MatrixLinearNs2372 (ArtinGaloisNs1088 artinGaloisDef_1040 matrixDef_106)
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_106 complexAnalyticDef_90 sym complexAnalyticDef_36 ComplexAnalyticNs22 zmodDef_250 convexMeasureDef_96 MatrixLinearNs1134 ComplexAnalyticNs122)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs642.MatrixLinearNs1470 (CombinatoricsGraphNs1064)
open PureShimura.G (poly_eq_of_mvpoly_lem_20 cont_eventually_lem_4)

def lo (G : ℕ) : Matrix (Fin G) (artinGaloisDef_1040 G) ℂ := fromCols 0 1
theorem matrix_eq_lem_2242 {G : ℕ} (T : ArtinGaloisNs1088 G) : lo G * matrixDef_106 T = 1 := by simp [lo, matrixDef_106, fromCols_mul_fromRows]
theorem matrix_eq_lem_214 {G : ℕ} {n : Type} (T : ArtinGaloisNs1088 G) (A : Matrix (Fin G) n ℂ) : lo G * (matrixDef_106 T * A) = A := by
  rw [← Matrix.mul_assoc, matrix_eq_lem_2242, Matrix.one_mul]

section
variable {G n : ℕ} (U : MatrixLinearNs1134 G (Fin n)) (f : complexAnalyticDef_106 G → Fin n)
def polynomial_rings_eq_lem_3886 : Subalgebra ℂ (complexAnalyticDef_90 G → ℂ) where
  carrier := {φ | AnalyticOnNhd ℂ φ U.Ω ∧ (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (complexAnalyticDef_36 γ v) = φ v) ∧ ComplexAnalyticNs22 U.Ω (fun v p => U.x v (f p)) φ}
  mul_mem' a b := ⟨a.1.mul b.1, fun γ c v h => congrArg₂ (· * ·) (a.2.1 γ c v h) (b.2.1 γ c v h),
    ((ComplexAnalyticNs6.core_arithmetic_eq_lem_14374 _ _ _ _).2.2.1 _ _ a.2.2 b.2.2).2⟩
  add_mem' a b := ⟨a.1.add b.1, fun γ c v h => congrArg₂ (· + ·) (a.2.1 γ c v h) (b.2.1 γ c v h),
    ((ComplexAnalyticNs6.core_arithmetic_eq_lem_14374 _ _ _ _).2.2.1 _ _ a.2.2 b.2.2).1⟩
  algebraMap_mem' c := ⟨analyticOnNhd_const, fun _ _ _ _ => rfl, show ComplexAnalyticNs22 _ _ fun _ => c by simpa only [eval_C] using (ComplexAnalyticNs6.core_arithmetic_eq_lem_14374 _ _ U.Ω _).2.1 (C c)⟩
variable {U f} (cn : IsPreconnected U.Ω) {v₁ : complexAnalyticDef_90 G} (m1 : v₁ ∈ U.Ω) (ch : ∀ v ∈ U.Ω, Injective (fderiv ℂ (fun y p => U.x y (f p)) v))
include cn m1 ch
theorem complex_analytic_exists_lem_22 (fl : MatrixLinearNs2372.MvpolyPolyIdealStruct116) {κ : Type} [Fintype κ] {ψ : complexAnalyticDef_90 G → κ → ℂ} {i : Fin n → κ} (e : ∀ v k, ψ v (i k) = U.x v k)
    (h : ∀ k, (ψ · k) ∈ polynomial_rings_eq_lem_3886 U f) (z : κ → ℂ) (r : ∀ p, (∀ v ∈ U.Ω, eval (ψ v) p = 0) → eval z p = 0) : ∃ v ∈ U.Ω, ψ v = z := by
  obtain ⟨P, -, hP⟩ := OptimalSubvarieties.MatrixLinearNs1428.P.complex_analytic_exists_of_deriv_inj_lem fl ComplexAnalyticNs6.core_arithmetic_eq_lem_1280 ComplexAnalyticNs6.core_arithmetic_eq_lem_6542 G κ ⟨U.Γ, U.Ω, ψ, U.isOpen, U.schemes_curves_eq_lem_3268, fun γ c v m => ⟨(U.schemes_curves_eq_lem_248 γ c v m).1,
    funext fun k => (h k).2.1 γ c v m⟩, fun v m => .pi fun k => (h k).1 v m, fun v m => ⟨i ∘ f, by simpa only [Function.comp, e] using ch v m⟩,
    fun K c => (U.proper _ (c.image (contDef_18 i).continuous)).imp fun _ a => ⟨a.1, a.2.1, fun v m k => a.2.2 v m ⟨_, k, funext (e v)⟩⟩⟩
    (i ∘ f) cn ⟨v₁, m1, by simpa only [Function.comp, e] using ch _ m1⟩ fun k => by simpa only [Function.comp, e] using (h k).2.2
  exact hP.le fun p m => r p fun v a => hP.ge ⟨v, a, rfl⟩ p m
theorem complex_analytic_eq_lem_98 (fl : MatrixLinearNs2372.MvpolyPolyIdealStruct116) (sp : MatrixLinearNs2372.F.InjStruct50) (sep : OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs82 U) (hx : ∀ k, (U.x · k) ∈ polynomial_rings_eq_lem_3886 U f) : ∃ (k : ℕ) (ψ : complexAnalyticDef_90 G → Fin k → ℂ),
    (∀ i, (ψ · i) ∈ polynomial_rings_eq_lem_3886 U f) ∧ ∀ φ ∈ polynomial_rings_eq_lem_3886 U f, ∃ p, ∀ v ∈ U.Ω, φ v = eval (ψ v) p := by
  let res : (complexAnalyticDef_90 G → ℂ) →ₐ[ℂ] U.Ω → ℂ := Pi.algHom ℂ _ fun y => Pi.evalAlgHom ℂ _ y.1
  let R := (polynomial_rings_eq_lem_3886 U f).map res
  let ev : U.Ω → R →ₐ[ℂ] ℂ := fun y => (Pi.evalAlgHom ℂ _ y).comp R.val
  have : Nonempty U.Ω := ⟨⟨_, m1⟩⟩
  have : NoZeroDivisors R := ⟨by
    rintro ⟨_, φ, a, rfl⟩ ⟨_, φ', b, rfl⟩ e
    refine or_iff_not_imp_left.2 fun n => Subtype.ext (funext fun y => ?_)
    obtain ⟨v, n⟩ := ne_iff.1 (mt Subtype.ext n)
    exact b.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero cn v.2 ((((a.1 v v.2).continuousAt.eventually_ne n).and
      (U.isOpen.mem_nhds v.2)).mono fun w u => (mul_eq_zero.1 (congrFun (congrArg Subtype.val e) ⟨w, u.2⟩)).resolve_left u.1) y.2⟩
  have := NoZeroDivisors.to_isDomain R
  obtain ⟨k, F, s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (MvpolyPolyInjStruct2 (ev := ev) (x := fun k => ⟨_, _, hx k, rfl⟩) (by
    rintro ⟨_, φ, a, rfl⟩ z r
    obtain ⟨v, m, rfl⟩ := complex_analytic_exists_lem_22 cn m1 ch fl (ψ := fun v o => Option.elim o (φ v) (U.x v)) (i := some) (fun _ _ => rfl)
      (fun o => o.rec a hx) z fun p h => r p (Subtype.ext (funext fun y => (comp_aeval_apply _ (ev y) p).trans
        ((congrArg (eval · p) (funext fun o => o.rec rfl fun _ => rfl)).trans (h y y.2))))
    exact ⟨⟨v, m⟩, fun o => o.rec rfl fun _ => rfl⟩) (by
    rintro ⟨_, φ, a, rfl⟩ y y' e
    obtain ⟨γ, c, e⟩ := sep y y.2 y' y'.2 (funext e)
    exact (a.2.1 γ c y y.2).symm.trans (congrArg φ e.symm)) (by
    rintro ⟨_, φ, a, rfl⟩ ρ
    obtain ⟨K, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := U.proper _ (isCompact_univ_pi fun _ => isCompact_closedBall 0 ρ)
    refine (polynomial_rings_eq_lem_4406.exists_bound_of_continuousOn (a.1.mono mvpoly_poly_eq_lem_1986).continuousOn).imp fun b h y u => ?_
    obtain ⟨γ, c, e⟩ := polynomial_rings_eq_lem_3516 y y.2 fun i _ => mem_closedBall_zero_iff.2 (u i)
    exact (congrArg norm (a.2.1 γ c y y.2)).ge.trans (h _ e)) sp)
  choose ψ a b using fun i => (F (X i)).2
  refine ⟨k, fun v i => ψ i v, a, fun φ h => (s ⟨_, φ, h, rfl⟩).imp fun p e v m => (congrArg (ev ⟨v, m⟩) e).symm.trans ?_⟩
  exact AlgHom.congr_fun (algHom_ext (f := (ev ⟨v, m⟩).comp F) (g := aeval fun i => ψ i v) fun i =>
    (congrFun (b i) ⟨v, m⟩).symm.trans (aeval_X (fun i => ψ i v) i).symm) p
theorem combinatoricsGraphDef_8 (j : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred162) : ∃ absDef_552 : complexAnalyticDef_106 G → complexAnalyticDef_90 G → complexAnalyticDef_90 G, (∀ v ∈ U.Ω, (∀ z, ∃ r : complexAnalyticDef_106 G → ℂ, z = ∑ k, r k • absDef_552 k v) ∧
    ∀ k, AnalyticAt ℂ (absDef_552 k) v ∧ fderiv ℂ (fun y p => U.x y (f p)) v (absDef_552 k v) = Pi.single k 1) ∧
    ∀ k, ∀ φ ∈ polynomial_rings_eq_lem_3886 U f, (fun v => fderiv ℂ φ v (absDef_552 k v)) ∈ polynomial_rings_eq_lem_3886 U f := by
  set ξ := fun y p => U.x y (f p)
  have h_mem_hyp_1798 : AnalyticOnNhd ℂ ξ U.Ω := fun v m => .pi fun p => analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 v m) _
  let J := fun v => LinearMap.toMatrix' (fderiv ℂ ξ v).toLinearMap
  have e : ∀ v w, J v *ᵥ w = fderiv ℂ ξ v w := fun v w => LinearMap.toMatrix'_mulVec _ _
  have d : ∀ v ∈ U.Ω, IsUnit (J v).det := fun v m => (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    (funext (e v) ▸ ch v m :))
  have a1 : ∀ v ∈ U.Ω, ∀ k, AnalyticAt ℂ (fun v => (J v)⁻¹ *ᵥ Pi.single k 1) v ∧ fderiv ℂ ξ v ((J v)⁻¹ *ᵥ Pi.single k 1) = Pi.single k 1 :=
    fun v m k => ⟨.pi fun p => by
      simp only [mulVec_single_one]
      exact CombinatoricsGraphNs1064.core_arithmetic_eq_lem_90 (f := J) (fun k p => analyticAt_pi_iff.1
        (((ContinuousLinearMap.apply ℂ (complexAnalyticDef_90 G) (Pi.single p 1 : complexAnalyticDef_90 G)).analyticAt _).comp (h_mem_hyp_1798 v m).fderiv) k) (d v m).ne_zero p k,
      by rw [← e, mulVec_mulVec, mul_nonsing_inv _ (d v m), one_mulVec]⟩
  refine ⟨fun k v => (J v)⁻¹ *ᵥ Pi.single k 1, fun v m => ⟨fun z => ⟨J v *ᵥ z, ?_⟩, a1 v m⟩, fun k φ h => ⟨fun v m =>
    ((ContinuousLinearMap.id ℂ (complexAnalyticDef_90 G →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((h.1 v m).fderiv.prod (a1 v m k).1), fun γ c v m => ?_, ?_⟩⟩
  · simp only [← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ', mulVec_mulVec, nonsing_inv_mul _ (d v m), one_mulVec]
  · have m' := (U.schemes_curves_eq_lem_248 γ c v m).1
    have i : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : complexAnalyticDef_90 G → E}, AnalyticAt ℂ F (complexAnalyticDef_36 γ v) →
        (∀ y ∈ U.Ω, F (complexAnalyticDef_36 γ y) = F y) → ∀ w, fderiv ℂ F (complexAnalyticDef_36 γ v) (fderiv ℂ (complexAnalyticDef_36 γ) v w) = fderiv ℂ F v w := fun a b w => by
      rw [← EventuallyEq.fderiv_eq (mem_of_superset (U.isOpen.mem_nhds m) b), fderiv_fun_comp v a.differentiableAt
        ((j G v).2 γ (U.schemes_curves_eq_lem_3268 γ c v m)).1.differentiableAt]
      rfl
    beta_reduce
    rw [← i (h.1 _ m') (h.2.1 γ c), ch _ m' ((i (h_mem_hyp_1798 _ m') (fun y u => congrArg (· ∘ f) (U.schemes_curves_eq_lem_248 γ c y u).2) _).trans
      ((a1 v m k).2.trans (a1 _ m' k).2.symm))]
  · obtain ⟨ψ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ComplexAnalyticNs6.core_arithmetic_eq_lem_1280 _ ξ _ (h_mem_hyp_1798 _ m1) (ch _ m1)
    obtain ⟨r, abelianHeightsDef_526, polynomial_rings_exists_lem_690⟩ := Metric.eventually_nhds_iff_ball.1 ((mvpoly_poly_eq_lem_1986.eventually_analyticAt.and polynomial_rings_eq_lem_3516).and
      (mvpoly_poly_eq_lem_1986.continuousAt.eventually (polynomial_rings_eq_lem_4406.self_of_nhds.symm ▸ U.isOpen.mem_nhds m1 :)))
    have core_arithmetic_le_lem_4402 : AnalyticOnNhd ℂ (φ ∘ ψ) (ball (ξ v₁) r) := fun z u => (h.1 _ (polynomial_rings_exists_lem_690 z u).2).comp (polynomial_rings_exists_lem_690 z u).1.1
    refine (ComplexAnalyticNs6.core_arithmetic_eq_lem_11104.1 _ _ _ (Pi.single k 1) isOpen_ball core_arithmetic_le_lem_4402 (h.2.2.imp fun P p => ⟨p.1, fun z u =>
      (congrArg (zmodDef_250 P · (φ (ψ z))) (polynomial_rings_exists_lem_690 z u).1.2.symm).trans (p.2 _ (polynomial_rings_exists_lem_690 z u).2)⟩)).imp fun P p => ⟨p.1,
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun v m => OptimalSubvarieties.MatrixLinearNs1428.P.complex_analytic_eq_of_mvpoly_poly_lem_22 (h_mem_hyp_1798 v m)
        (((ContinuousLinearMap.id ℂ (complexAnalyticDef_90 G →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((h.1 v m).fderiv.prod (a1 v m k).1)) P) cn m1 ?_⟩
    filter_upwards [polynomial_rings_eq_lem_4406.eventually_nhds, U.isOpen.mem_nhds m1, (h_mem_hyp_1798 _ m1).continuousAt.eventually (ball_mem_nhds _ abelianHeightsDef_526)] with y c1 c2 matrix_linear_eq_lem_12938
    refine (congrArg (zmodDef_250 P _) ?_).trans (p.2 _ matrix_linear_eq_lem_12938)
    rw [← EventuallyEq.fderiv_eq (f₁ := (φ ∘ ψ) ∘ ξ) (f := φ) (c1.mono fun _ u => congrArg φ u),
      fderiv_comp y (core_arithmetic_le_lem_4402 _ matrix_linear_eq_lem_12938).differentiableAt (h_mem_hyp_1798 y c2).differentiableAt]
    exact congrArg _ (a1 y c2 k).2
end

theorem polynomial_rings_eq_lem_5734 (a : CoreArithmeticStruct268) (j : IsAnalyticDetDerivLePred) {g r M L c₀} (Y : OptimalSubvarieties.MatrixLinearNs1428.ComplexAnalyticNs30 g r M L c₀) :
    CoreArithmeticNs812 Y.U.Ω (fun v => linear_recurrence_le_lem (OptimalSubvarieties.co M) c₀ (sym v)) (fun v => matrixDef_106 (sym v) * lo (g + r)) (matrixDef_106 (0 : ArtinGaloisNs1088 (g + r)) * lo (g + r)) 1 := by
  obtain ⟨h_step_hyp_40694, h_step_hyp_23602⟩ := Y.full.all
  have m1 := Y.C.sub Y.C.mem
  have ch := h_step_hyp_40694 ▸ Y.C.artin_galois_eq_lem_7100
  have hx : ∀ k, (Y.U.x · k) ∈ polynomial_rings_eq_lem_3886 Y.U Y.C.f := fun k => ⟨fun v m => analyticAt_pi_iff.1 (Y.U.matrix_linear_eq_lem_6810 v m) k,
    fun γ c v m => congrFun (Y.U.schemes_curves_eq_lem_248 γ c v m).2 k, h_step_hyp_40694 ▸ Y.C.abs_eq_lem_1334 k⟩
  obtain ⟨k, ψ, a1, a2⟩ := complex_analytic_eq_lem_98 Y.mu.conn m1 ch a.G.f.val_fld_3952 a.G.f.val_fld_460 Y.mu.sep hx
  obtain ⟨absDef_552, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := combinatoricsGraphDef_8 Y.mu.conn m1 ch j.complex_analytic_mem_lem_50
  have hψ : ∀ o, (fun v => Sum.elim (Y.U.x v) (ψ v) o) ∈ polynomial_rings_eq_lem_3886 Y.U Y.C.f := fun o => o.rec hx a1
  choose p hp using fun k o => a2 _ (polynomial_rings_eq_lem_4406 k _ (hψ o))
  choose matrix_linear_le_lem_1332 hB using Y.full.mvpolyPolySuppDef_10
  refine ⟨Y.U.isOpen, _, inferInstance, .inl ∘ Y.ι, fun v => Sum.elim (Y.U.x v) (ψ v), fun v => (Y.C.IsPrimeAbsMemPred v)⁻¹, absDef_552,
    fun k o => rename .inr (p k o), fun k => of fun i l => -X (.inl (matrix_linear_le_lem_1332 k i l)),
    complex_analytic_exists_lem_22 Y.mu.conn m1 ch a.G.f.val_fld_3952 (i := .inl) (fun _ _ => rfl) hψ, fun v m => ?_⟩
  have d := (Y.C.ne v (h_step_hyp_40694.ge m)).2
  have e1 : Y.C.IsPrimeAbsMemPred v * matrixDef_106 (0 : ArtinGaloisNs1088 (g + r)) = matrixDef_106 (sym v) * (Y.C.IsPrimeAbsMemPred v).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (Y.C.IsPrimeAbsMemPred v), Y.C.flag v m]
    simp [matrixDef_106, fromBlocks_mul_fromRows, fromRows_mul]
  have e2 : matrixDef_106 (0 : ArtinGaloisNs1088 (g + r)) = (Y.C.IsPrimeAbsMemPred v)⁻¹ * matrixDef_106 (sym v) * (Y.C.IsPrimeAbsMemPred v).toBlocks₂₂ := by
    rw [Matrix.mul_assoc, ← e1, nonsing_inv_mul_cancel_left _ _ d.isUnit]
  have matrix_linear_eq_lem_9940 := mul_eq_one_comm.1 (((Matrix.mul_assoc _ _ _).trans (congrArg _ e2.symm)).trans (matrix_eq_lem_2242 0))
  refine ⟨⟨funext (Y.rat v m).2, ?_, ?_, (one_mul _).trans (mul_one _).symm⟩, fun o => (hψ o).1 v m,
    (isUnit_nonsing_inv_det _ d.isUnit).ne_zero, CombinatoricsGraphNs1064.core_arithmetic_eq_lem_90 (fun i l => Y.C.val_fld_4678 i l v m) d, (mvpoly_poly_eq_lem_1986 v m).1, fun k => ⟨((mvpoly_poly_eq_lem_1986 v m).2 k).1,
      fun o => (hp k o v m).trans (cont_eventually_lem_4 _ _ _).symm, fun i l => congrFun (congrFun
        ((ComplexAnalyticNs6.core_arithmetic_eq_lem_21460 ℂ _ _ Y.C.IsPrimeAbsMemPred v _ (fun i l _ u => u ▸ Y.C.val_fld_4678 i l v m) d).1.trans ?_) i) l⟩⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _⁻¹, ← Matrix.mul_assoc (lo (g + r)), ← Matrix.mul_assoc (matrixDef_106 (0 : ArtinGaloisNs1088 (g + r))), e2, Matrix.mul_assoc _ _ (lo (g + r) * _), matrix_linear_eq_lem_9940, Matrix.mul_one]
  · rw [nonsing_inv_nonsing_inv _ d.isUnit, ← Matrix.mul_assoc (Y.C.IsPrimeAbsMemPred v), e1, Matrix.mul_assoc _ (Y.C.IsPrimeAbsMemPred v), ← Matrix.mul_assoc (Y.C.IsPrimeAbsMemPred v), e1]
    simp only [Matrix.mul_assoc, matrix_eq_lem_214]
  · have c := Y.C.conn v (h_step_hyp_40694.ge m) (absDef_552 k v)
    have c' := ((mvpoly_poly_eq_lem_1986 v m).2 k).2
    rw [fderiv_pi fun p => ((hx _).1 v m).differentiableAt] at c'
    simp only [h_step_hyp_23602, Pi.one_apply, _root_.inv_one, one_smul, show ∀ p, fderiv ℂ (fun y => Y.U.x y (Y.C.f p)) v (absDef_552 k v) = _ from congrFun c',
      Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at c
    rw [c, nonsing_inv_mul_cancel_left _ _ d.isUnit, ← neg_mul]
    exact congrArg (· * _) (Matrix.ext fun i l => by simp [hB k i l v m])

theorem CoreArithmeticNs812.sum_prod_mem_of_mvpoly_poly_lem {ι ι' κ κ' N N' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype N] [DecidableEq N] [Fintype N']
    [DecidableEq N'] {O O'} {y : (ι → ℂ) → κ → ℂ} {y' : (ι' → ℂ) → κ' → ℂ} {p p'} {π : Matrix N N ℂ} {π' : Matrix N' N' ℂ}
    (h : CoreArithmeticNs812 O y p π 1) (h' : CoreArithmeticNs812 O' y' p' π' 1) : CoreArithmeticNs812 {v : ι ⊕ ι' → ℂ | v ∘ .inl ∈ O ∧ v ∘ .inr ∈ O'}
      (fun v (k : κ × κ') => y (v ∘ .inl) k.1 * y' (v ∘ .inr) k.2) (fun v => fromBlocks (p (v ∘ .inl)) 0 0 (p' (v ∘ .inr)))
      (fromBlocks π 0 0 π') (fromBlocks 1 0 0 0) := by
  obtain ⟨o, σ, _, e, x, H, absDef_552, a, B, s, h⟩ := h
  obtain ⟨o', σ', _, e', x', H', h_step_hyp_19430, a', B', s', h'⟩ := h'
  let P := MvPolynomial ((σ ⊕ σ') ⊕ κ × κ') ℂ
  let b : ι ⊕ ι' → σ ⊕ σ' → P := Sum.elim (fun k => Sum.elim (fun o => rename (.inl ∘ .inl) (a k o)) 0)
    fun k => Sum.elim 0 fun o => rename (.inl ∘ .inr) (a' k o)
  let matrixDef_400 := fun v : ι ⊕ ι' → ℂ => Sum.elim (Sum.elim (x (v ∘ .inl)) (x' (v ∘ .inr))) fun k : κ × κ' =>
    x (v ∘ .inl) (e k.1) * x' (v ∘ .inr) (e' k.2)
  let matrixDef_688 : ι ⊕ ι' → (ι ⊕ ι' → ℂ) → _ := Sum.elim (fun k v => Sum.elim (absDef_552 k (v ∘ .inl)) 0) fun k v => Sum.elim 0 (h_step_hyp_19430 k (v ∘ .inr))
  refine ⟨(o.preimage (contDef_18 Sum.inl).continuous).inter (o'.preimage (contDef_18 Sum.inr).continuous), (σ ⊕ σ') ⊕ κ × κ', inferInstance, .inr,
    matrixDef_400, fun v => fromBlocks (H (v ∘ .inl)) 0 0 (H' (v ∘ .inr)), matrixDef_688,
    fun k => Sum.elim (b k) fun c => X (.inl (.inl (e c.1))) * b k (.inr (e' c.2)) + X (.inl (.inr (e' c.2))) * b k (.inl (e c.1)),
    Sum.elim (fun k => fromBlocks ((B k).map (rename (.inl ∘ .inl))) 0 0 0) fun k => fromBlocks 0 0 0 ((B' k).map (rename (.inl ∘ .inr))),
    fun z r => ?_, fun v m => ?_⟩
  · obtain ⟨v, m, c⟩ := s (z ∘ .inl ∘ .inl) fun f u => (eval_rename _ _ _).symm.trans (r _ fun v m => (eval_rename _ _ _).trans (u _ m.1))
    obtain ⟨v', m', c'⟩ := s' (z ∘ .inl ∘ .inr) fun f u => (eval_rename _ _ _).symm.trans (r _ fun v m => (eval_rename _ _ _).trans (u _ m.2))
    refine ⟨Sum.elim v v', ⟨m, m'⟩, funext ?_⟩
    rintro ((o | o) | k)
    exacts [congrFun c o, congrFun c' o, by
      have := r (X (.inl (.inl (e k.1))) * X (.inl (.inr (e' k.2))) - X (.inr k)) fun _ _ => by simp [matrixDef_400]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero] at this
      exact (congrArg₂ (· * ·) (congrFun c _) (congrFun c' _)).trans this]
  obtain ⟨⟨c1, c2, matrix_linear_eq_lem_12938, -⟩, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, matrix_linear_prop_lem_1382, matrix_linear_prop_lem_1058⟩ := h _ m.1
  obtain ⟨⟨d1, d2, d3, -⟩, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198, h_eq_hyp_9174, h_step_hyp_39832⟩ := h' _ m.2
  have r1 : ∀ f, eval (x (v ∘ .inl)) f = eval (matrixDef_400 v) (rename (.inl ∘ .inl) f) := fun f => by rw [eval_rename]; rfl
  have r2 : ∀ f, eval (x' (v ∘ .inr)) f = eval (matrixDef_400 v) (rename (.inl ∘ .inr) f) := fun f => by rw [eval_rename]; rfl
  have dt := (det_fromBlocks_zero₂₁ _ 0 _).trans_ne (mul_ne_zero combinatoricsGraphDef_290 combinatorics_graph_eq_lem_3330)
  refine ⟨⟨funext fun k => congrArg₂ (· * ·) (congrFun c1 _) (congrFun d1 _), by simp only [sum_mem_lem_1478, c2, d2],
    by simp only [det_eq_of_matrix_lem_238 dt, sum_mem_lem_1478, matrix_linear_eq_lem_12938, d3], by simp only [sum_mem_lem_1478, mul_one, one_mul, mul_zero, zero_mul]⟩, ?_, dt, ?_, fun z => ?_,
    fun k => ⟨k.rec (fun k => polynomial_rings_eq_lem_1434 (matrix_mem_lem_30 _ (matrix_linear_prop_lem_1058 k).1) analyticAt_const) fun k => polynomial_rings_eq_lem_1434 analyticAt_const (matrix_mem_lem_30 _ (h_step_hyp_39832 k).1), ?_, ?_⟩⟩
  · rintro ((o | o) | k)
    exacts [matrix_mem_lem_30 _ (combinatoricsGraphDef_634 o), matrix_mem_lem_30 _ (core_arithmetic_le_lem_3474 o), (matrix_mem_lem_30 _ (combinatoricsGraphDef_634 _)).mul (matrix_mem_lem_30 _ (core_arithmetic_le_lem_3474 _))]
  · rintro (i | i) (l | l)
    exacts [matrix_mem_lem_30 _ (polynomial_rings_prop_lem_1164 i l), analyticAt_const, analyticAt_const, matrix_mem_lem_30 _ (matrix_eq_zero_lem_198 i l)]
  · obtain ⟨t, e1⟩ := matrix_linear_prop_lem_1382 (z ∘ .inl)
    obtain ⟨t', e2⟩ := h_eq_hyp_9174 (z ∘ .inr)
    refine ⟨Sum.elim t t', funext ?_⟩
    rintro (i | i)
    exacts [by simpa [matrixDef_688] using congrFun e1 i, by simpa [matrixDef_688] using congrFun e2 i]
  · have f : ∀ o, fderiv ℂ (fun v => matrixDef_400 v (.inl o)) v (matrixDef_688 k v) = eval (matrixDef_400 v) (b k o) := by
      rcases k with k | k <;> rintro (o | o)
      exacts [(deriv_eq_lem_422 _ (combinatoricsGraphDef_634 o) _).trans (((matrix_linear_prop_lem_1058 k).2.1 o).trans (r1 _)), (deriv_eq_lem_422 _ (core_arithmetic_le_lem_3474 o) _).trans ((map_zero _).trans (map_zero (eval _)).symm),
        (deriv_eq_lem_422 _ (combinatoricsGraphDef_634 o) _).trans ((map_zero _).trans (map_zero (eval _)).symm), (deriv_eq_lem_422 _ (core_arithmetic_le_lem_3474 o) _).trans (((h_step_hyp_39832 k).2.1 o).trans (r2 _))]
    rintro (o | c)
    · exact f o
    simp only [Sum.elim_inr, map_add, map_mul, eval_X, ← f]
    exact congrArg (· (matrixDef_688 k v)) (fderiv_fun_mul (matrix_mem_lem_30 Sum.inl (combinatoricsGraphDef_634 (e c.1))).differentiableAt (matrix_mem_lem_30 Sum.inr (core_arithmetic_le_lem_3474 (e' c.2))).differentiableAt)
  · rcases k with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr, fromBlocks_map, Matrix.map_zero _ (map_zero (eval _)), sum_mem_lem_1478,
      zero_mul, Matrix.map_map, Function.comp_def (eval _), ← r1, ← r2] <;> rintro (i | i) (l | l)
    exacts [(deriv_eq_lem_422 _ (polynomial_rings_prop_lem_1164 i l) _).trans ((matrix_linear_prop_lem_1058 k).2.2 i l), by simp, by simp, (deriv_eq_lem_422 _ (matrix_eq_zero_lem_198 i l) _).trans (map_zero _),
      (deriv_eq_lem_422 _ (polynomial_rings_prop_lem_1164 i l) _).trans (map_zero _), by simp, by simp, (deriv_eq_lem_422 _ (matrix_eq_zero_lem_198 i l) _).trans ((h_step_hyp_39832 k).2.2 i l)]
end MixedShimura.G
