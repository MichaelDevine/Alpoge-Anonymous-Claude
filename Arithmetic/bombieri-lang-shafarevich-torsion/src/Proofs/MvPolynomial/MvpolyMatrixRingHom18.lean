import Proofs.Measure.MeasurableMeasureIntegral13
import Proofs.Matrix.MatrixDetLinearMapEq7
import Proofs.MvPolynomial.MvpolyMatrixLinearMap7
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
namespace AuxNs6690
variable {m n N : ℕ} {J : Type}

theorem aux_sym_110 {p₁ : E n → E N} (Y₁ : E n → E N) {τ : E m → E n} {s : E m → ℂ} {q : E m → E N} {y : E m} (t : E m) (V : E N)
    (i : auxDef_8270 p₁ (τ y)) (h_step_39366 : AnalyticAt ℂ τ y) (as : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p₁ (τ z)) :
    aux_decl_538 p₁ (fun _ => (s y)⁻¹ • V - Y₁ (τ y)) (τ y) =
      aux_decl_538 p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) - fderiv ℝ τ y (-t) + -aux_decl_538 p₁ Y₁ (τ y) := by
  have d2 := as.differentiableAt.hasFDerivAt.fun_smul
    (i.1.differentiableAt.hasFDerivAt.comp y h_step_39366.differentiableAt.hasFDerivAt)
  have d : fderiv ℂ q y t = s y • fderiv ℂ p₁ (τ y) (fderiv ℂ τ y t) + fderiv ℂ s y t • p₁ (τ y) :=
    congrArg (· t) (d2.congr_of_eventuallyEq (e.mono fun _ h => h.2)).fderiv
  have s0 := e.self_of_nhds.1
  have r : fderiv ℝ τ y (-t) = fderiv ℂ τ y (-t) :=
    congrArg (· (-t)) (h_step_39366.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [r]
  refine (aux_sym_2679.aux_decl_35 i _ _).2 fun u => ?_
  have h1 := (aux_sym_2679.aux_decl_35 i (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) _).1 rfl u
  have h2 := (aux_sym_2679.aux_decl_35 i Y₁ _).1 rfl u
  have h3 := aux_sym_2679.aux_eq_zero_lem_470 (aux_sym_2679.aux_lt_lem_302 (aux_sym_2679.nz i)).ne' (fderiv ℂ p₁ (τ y) u)
  generalize aux_decl_538 p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) = a at h1 ⊢
  generalize aux_decl_538 p₁ Y₁ (τ y) = b at h2 ⊢
  have e1 : (s y)⁻¹ • V - Y₁ (τ y) - fderiv ℂ p₁ (τ y) (a - fderiv ℂ τ y (-t) + -b) =
      ((s y)⁻¹ • (V - fderiv ℂ q y t) - fderiv ℂ p₁ (τ y) a) + ((-1 : ℂ) • (Y₁ (τ y) - fderiv ℂ p₁ (τ y) b) +
        ((s y)⁻¹ * fderiv ℂ s y t) • p₁ (τ y)) := by
    rw [d]
    simp only [map_add, map_sub, map_neg, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ s0, one_smul, neg_smul]
    abel
  change aux_sym_2679.AuxStruct153 (p₁ (τ y)) (p₁ (τ y)) (fderiv ℂ p₁ (τ y) u) _ = 0 at h1 h2 ⊢
  rw [e1, map_add, map_add, map_smul, map_smul, h1, h2, h3, smul_zero, smul_zero, add_zero, add_zero]

theorem aux_sym_9307 {G ξ : J → aux_sym_7951 N} {p Y : E n → E N} {y : E n} (i : auxDef_8270 p y) (c : p y ∈ aux_decl_194 G)
    (sp : ∀ w, aux_sym_3888 G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u)
    (e : ∀ j, aux_sym_3888 G (p y) (Y y) j + eval (p y) (ξ j) = 0) : evalDef_23 G ξ (p y) (Y y - fderiv ℂ p y (aux_decl_538 p Y y)) := by
  refine ⟨c, fun j => ?_, fun w h => ?_⟩
  · have h := congrFun ((sp (fderiv ℂ p y (aux_decl_538 p Y y))).2 ⟨0, _, by rw [zero_smul, zero_add]⟩) j
    have e := e j
    simp only [aux_sym_3888, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at h e ⊢
    rw [h, sub_zero, e]
  · obtain ⟨a, u, rfl⟩ := (sp w).1 h
    have h := aux_sym_2679.aux_decl_130 one_ne_zero c.1 (Y y - fderiv ℂ p y (aux_decl_538 p Y y)) (fderiv ℂ p y u) 0 a
    rw [one_smul, one_smul, one_smul, zero_smul, add_zero, add_comm] at h
    exact h.trans ((aux_sym_2679.aux_decl_35 i Y _).1 rfl u)

theorem aux_decl_49 {k N' : ℕ} {Ψ : E N' × E k → E N} {p : E m → E N'} {y : E m} {b : E k} (a : AnalyticAt ℂ Ψ (p y, b))
    (ap : AnalyticAt ℂ p y) (Y : E N') (v : E k) (t : E m) : fderiv ℂ Ψ (p y, b) (Y - fderiv ℂ p y t, v) =
      fderiv ℂ Ψ (p y, b) (Y, v) - fderiv ℂ (fun z => Ψ (p z, b)) y t := by
  have d : HasFDerivAt (fun z => Ψ (p z, b)) _ y := HasFDerivAt.comp y (g := Ψ) (f := fun z => (p z, b))
    a.differentiableAt.hasFDerivAt (ap.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const b y))
  rw [d.fderiv, ContinuousLinearMap.comp_apply, ← map_sub]
  congr 1
  simp

end AuxNs6690

open AuxNs6690 in
theorem aux_lem_25628 : AuxStruct47 → detComplexAnalyticDef → auxDef_8701 → auxDef_8593 := by
  intro o pa aux_sym_9551 σ J J' _ _ p U G G' P hc G₁ g f₁ aux_sym_4870 hg y aux_sym_4131 Z ε X ε₁ ψ v μ ν pj h_step_30257 mp h_step_27512 hμ hν
  obtain ⟨w, hw⟩ := aux_sym_9551 σ J J' p U G G' P hc G₁ g f₁ aux_sym_4870 hg y aux_sym_4131 Z ε X ε₁ ψ v μ ν pj h_step_30257 mp h_step_27512 hμ hν
  have pa := pa σ J J' p U G G' P hc G₁ g f₁ aux_sym_4870 hg y aux_sym_4131
  refine ⟨((o.aux_sym_9640.1 _ _ _ _ _ _ X ε₁ h_step_30257).2.2 ν hν).1, w, fun z => ?_⟩
  obtain ⟨c, p₀, Y, hY⟩ : ∃ (c : AuxStruct121 (σ.r * σ.n) Z.M), ∃ p₀ Y, Loc (G' y) (aux_sym_2737 σ.d' G' y v) ε c p₀ Y z := by
    obtain ⟨p₀, hp⟩ := (pj.aux_sym_5811 _).1 (Z.aux_sym_5811 z) z (mem_chart_source _ z)
    exact ⟨_, p₀, hμ.2.1 _ p₀ z (Z.aux_sym_5811 z) hp⟩
  refine ⟨c, _, hμ.2.2 c p₀ Y z hY, fun i => ?_⟩
  obtain ⟨c', p₁, Y₁, h_step_1081⟩ : ∃ (c' : AuxStruct121 σ.n X.M), ∃ p₁ Y₁, Loc (G₁ y) (aux_sym_2737 σ.d G₁ y v) ε₁ c' p₁ Y₁ (ψ i z) := by
    obtain ⟨p₁, hp⟩ := (h_step_30257.aux_sym_5811 _).1 (X.aux_sym_5811 (ψ i z)) _ (mem_chart_source _ _)
    exact ⟨_, p₁, hν.2.1 _ p₁ _ (X.aux_sym_5811 _) hp⟩
  refine ⟨c', _, hν.2.2 c' p₁ Y₁ _ h_step_1081, ?_⟩
  have hp := hY.2.1
  have h0 := hp.2.self_of_nhds
  obtain ⟨β, hβ⟩ : ∃ β, eval (p₀ (c z)) ((P y).h β) ≠ 0 :=
    ((hc.patch y aux_sym_4131).aux_sym_8060 ℂ (RingHom.id ℂ) (p₀ (c z)) ((o.AuxNs3458 _ _ _ _).1.2 h0.2.1)).1
  have h_step_23458 : aux_decl_969 (ψ i) c c' (c z) = c' (ψ i z) := congrArg (fun x => c' (ψ i x)) (c.left_inv hp.1)
  have aux_sym_1771 : Tendsto (fun y' => ψ i (c.symm y')) (𝓝 (c z)) (𝓝 (ψ i z)) :=
    (h_step_27512 i).continuousAt.tendsto.comp (c.tendsto_symm hp.1)
  have aux_sym_8299 : ContinuousAt (aux_decl_969 (ψ i) c c') (c z) := by
    rw [ContinuousAt, h_step_23458]
    exact (c'.continuousAt h_step_1081.2.1.1).tendsto.comp aux_sym_1771
  have aux_sym_8600 : ∀ᶠ y' in 𝓝 (c z), eval (p₀ y') ((P y).h β) ≠ 0 :=
    (ContinuousAt.comp (g := fun x => eval x ((P y).h β)) (MvPolynomial.continuous_eval _).continuousAt
      h0.1.1.continuousAt).eventually_ne hβ
  have e1 := aux_sym_1771.eventually (AuxNs3741.aux_sym_10587 h_step_1081)
  have h_step_37098 := pa _ h0.2.1 β i hβ
  have a0 : AnalyticAt ℂ (fun y' => (p₀ y', y)) (c z) := h0.1.1.prod analyticAt_const
  have aux_sym_6480 : AnalyticAt ℂ (fun y' => push P g β i (p₀ y', y)) (c z) :=
    AnalyticAt.comp (g := push P g β i) (f := fun y' => (p₀ y', y)) h_step_37098.1 a0
  have im : auxDef_8270 p₁ (aux_decl_969 (ψ i) c c' (c z)) := by
    rw [h_step_23458]
    exact h_step_1081.2.1.2.self_of_nhds.1
  obtain ⟨h_step_39366, s, as, aux_sym_4847⟩ := (o.AuxNs2062 _ _ _ p₁ _ _ _ im aux_sym_6480).1 aux_sym_8299 h_step_37098.2.1.1 (by
    filter_upwards [hp.2, aux_sym_8600, e1] with y' a b l
    have r := l.2.1.2.self_of_nhds.2.2.1
    rw [c'.left_inv l.2.1.1] at r
    exact (mp _ a.2.1 β _ i b a.2.2.1.symm).symm.trans r.symm)
  have aux_sym_4000 : AnalyticAt ℂ (fun y' => fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v)) (c z) :=
    (ContDiffAt.clm_apply (n := ω) (AnalyticAt.comp (g := fderiv ℂ (push P g β i)) (f := fun y' => (p₀ y', y))
      h_step_37098.1.fderiv a0).contDiffAt (hY.2.2.1.prod (analyticAt_const (v := v))).contDiffAt).analyticAt
  have aux_sym_10625 : AnalyticAt ℂ (fun y' => Y₁ (aux_decl_969 (ψ i) c c' y')) (c z) :=
    AnalyticAt.comp (g := Y₁) (by rw [h_step_23458]; exact h_step_1081.2.2.1) h_step_39366
  have aux_sym_2081 : AnalyticAt ℂ (fun y' => (s y')⁻¹ • fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v) -
      Y₁ (aux_decl_969 (ψ i) c c' y')) (c z) := ((as.inv aux_sym_4847.self_of_nhds.1).smul aux_sym_4000).sub aux_sym_10625
  have aux_sym_1524 := (o.AuxNs2062 _ _ _ p₁ _ _ _ im aux_sym_2081).2 h_step_39366 (by
    filter_upwards [hp.2, aux_sym_8600, e1, aux_sym_4847, hY.2.2.2] with y' a b l e r
    have t := ((pa _ a.2.1 β i b).2.2 v _ r).1
    rw [e.2] at t
    exact (l.2.1.2.self_of_nhds.2.2.2 _).1 (AuxNs3741.aux_decl_380 h_step_30257.form hν.1 e.1 l.2.2.2.self_of_nhds t))
  refine (aux_sym_1524.congr ?_).eventually_analyticAt.mono fun _ h => h.differentiableAt
  filter_upwards [hp.2, aux_sym_8600, e1, aux_sym_4847.eventually_nhds, hY.2.2.2, h_step_39366.eventually_analyticAt, as.eventually_analyticAt]
    with y' a b l e r h_step_39366 as
  have t := hw (c.symm y') i (p₀ y') _ β c' p₁ (s y') a.2.2.1.symm (aux_sym_9307 a.1 a.2.1 a.2.2.2 r) b l.1 l.2.1 e.self_of_nhds.2
  rw [aux_decl_49 (pa _ a.2.1 β i b).1 a.1.1] at t
  refine (aux_sym_110 (τ := aux_decl_969 (ψ i) c c') Y₁ (aux_decl_538 p₀ Y y') _ l.2.1.2.self_of_nhds.1 h_step_39366 as e).trans ?_
  exact congrArg (fun u => u - fderiv ℝ (aux_decl_969 (ψ i) c c') y' (-aux_decl_538 p₀ Y y') + -aux_decl_538 p₁ Y₁ (aux_decl_969 (ψ i) c c' y')) t.symm

end aux_sym_7646.aux_sym_8701
