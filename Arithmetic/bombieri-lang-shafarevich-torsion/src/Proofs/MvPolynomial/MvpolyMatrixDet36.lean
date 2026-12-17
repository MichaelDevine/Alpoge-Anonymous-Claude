import Proofs.Measure.MeasurableMeasureIntegral13
import Proofs.Derivation.DerivationMvpolyComplexEq
import Proofs.MvPolynomial.MvpolyMatrixDetEq6

set_option autoImplicit false

noncomputable section

open Filter Topology MvPolynomial aux_sym_4033

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_8455

theorem det_lem_62 {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι] [DecidableEq ι] {M : B → Matrix ι ι ℂ}
    {x : B} (h : ∀ i j, AnalyticAt ℂ (fun q => M q i j) x) : AnalyticAt ℂ (fun q => (M q).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem mvpoly_complex_lem_23 {N k d : ℕ} {U : Set (E k)} (o : IsOpen U) {f : E k → aux_sym_7951 N} (h : complexCoeffDef_6 U f)
    (hd : ∀ y ∈ U, (f y).IsHomogeneous d) (q : E N × E k) (m : q.2 ∈ U) (i : Fin N) :
    AnalyticAt ℂ (fun q : E N × E k => eval q.1 (pderiv i (f q.2))) q := by
  refine aux_sym_5471.aux_sym_5420 (d := d - 1) (f := fun y => pderiv i (f y)) o (fun α y hy => ?_) (fun y hy => (hd y hy).pderiv) q m
  simp only [coeff_pderiv]
  exact (h _ y hy).mul analyticAt_const

end aux_sym_8455

open aux_sym_8455 in
theorem aux_lem_9925 : ringHomComplexAnalyticDef := by
  intro σ J J' p U G G' P hc y hy x β
  have o := hc.base.isOpen
  have aux_sym_8600 : ∀ y ∈ U, ((P y).h β).IsHomogeneous σ.e := fun y hy => ((hc.patch y hy).hom β).1
  have aux_sym_538 : ∀ y ∈ U, ((P y).u β).IsHomogeneous σ.e := fun y hy => ((hc.patch y hy).hom β).2.1
  have h_step_11656 : ∀ i j, ∀ y ∈ U, ((P y).ψ β i j).IsHomogeneous σ.e := fun i j y hy => (((hc.patch y hy).hom β).2.2 i).2 j
  have aux_sym_9766 := aux_sym_5471.aux_sym_5420 o (hc.holo β).1 aux_sym_8600 (x, y) hy
  have aux_sym_1524 := aux_sym_5471.aux_sym_5420 o (hc.holo β).2.1 aux_sym_538 (x, y) hy
  have h_step_14709 := fun i j => aux_sym_5471.aux_sym_5420 o ((hc.holo β).2.2 i j) (h_step_11656 i j) (x, y) hy
  have aux_sym_1602 := mvpoly_complex_lem_23 o (hc.holo β).1 aux_sym_8600 (x, y) hy
  have h_step_36976 := fun i j => mvpoly_complex_lem_23 o ((hc.holo β).2.2 i j) (h_step_11656 i j) (x, y) hy
  refine ⟨aux_sym_9766, fun a ha => ⟨aux_sym_9640.aux_sym_5617 (aux_sym_8600 y hy) a x, ?_⟩, fun h0 => ⟨fun i => ?_, fun w => ?_⟩⟩
  · funext i j
    show eval (a • x) ((P y).ψ β i j) / eval (a • x) ((P y).h β) = eval x ((P y).ψ β i j) / eval x ((P y).h β)
    rw [aux_sym_9640.aux_sym_5617 (aux_sym_8600 y hy), aux_sym_9640.aux_sym_5617 (h_step_11656 i j y hy), mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  · exact AnalyticAt.pi fun j => (h_step_14709 i j).div aux_sym_9766 h0
  · have B : ∀ {g : E σ.N' × E p → ℂ}, AnalyticAt ℂ g (x, y) →
        AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') => g q.1) ((x, y), w) := fun h =>
      AnalyticAt.comp (f := Prod.fst) (x := ((x, y), w)) h analyticAt_fst
    have W : ∀ a m, AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') => q.2 a m) ((x, y), w) :=
      fun a m => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin σ.N' => ℂ) m).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin σ.r × Fin σ.n => E σ.N') a).analyticAt _).comp analyticAt_snd)
    unfold AuxNs4935.aux_sym_198
    simp only [eval₂_id, map_sub, map_mul]
    refine (B (aux_sym_1524.div aux_sym_9766 h0)).mul (det_lem_62 fun a b => ?_)
    simp only [Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun m _ => AnalyticAt.mul ?_ (W a m)
    exact B (((aux_sym_9766.mul (h_step_36976 _ _ m)).sub ((h_step_14709 _ _).mul (aux_sym_1602 m))).div (aux_sym_9766.pow 2) (pow_ne_zero 2 h0))

end aux_sym_7646.aux_sym_8701
