import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
import Proofs.MatrixLinear.MatrixLinearNs766CoreArithmeticEq
import Proofs.PolynomialRings.CoreArithmeticNs3214MvpolyPolyCoeff
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace PolynomialRingsNs2268
variable {m n N : ℕ} {J : Type}

theorem sum_eq_lem_20 {p₁ : E n → E N} (Y₁ : E n → E N) {τ : E m → E n} {s : E m → ℂ} {q : E m → E N} {y : E m} (t : E m) (V : E N)
    (i : IsDerivEqZeroPred8 p₁ (τ y)) (h_step_hyp_44574 : AnalyticAt ℂ τ y) (as : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p₁ (τ z)) :
    tensorLiouvilleDef_46 p₁ (fun _ => (s y)⁻¹ • V - Y₁ (τ y)) (τ y) =
      tensorLiouvilleDef_46 p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) - fderiv ℝ τ y (-t) + -tensorLiouvilleDef_46 p₁ Y₁ (τ y) := by
  have d2 := as.differentiableAt.hasFDerivAt.fun_smul
    (i.1.differentiableAt.hasFDerivAt.comp y h_step_hyp_44574.differentiableAt.hasFDerivAt)
  have d : fderiv ℂ q y t = s y • fderiv ℂ p₁ (τ y) (fderiv ℂ τ y t) + fderiv ℂ s y t • p₁ (τ y) :=
    congrArg (· t) (d2.congr_of_eventuallyEq (e.mono fun _ h => h.2)).fderiv
  have s0 := e.self_of_nhds.1
  have r : fderiv ℝ τ y (-t) = fderiv ℂ τ y (-t) :=
    congrArg (· (-t)) (h_step_hyp_44574.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [r]
  refine (MatrixLinearNs766.submoduleMvpolyPolyDef i _ _).2 fun u => ?_
  have h1 := (MatrixLinearNs766.submoduleMvpolyPolyDef i (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) _).1 rfl u
  have h2 := (MatrixLinearNs766.submoduleMvpolyPolyDef i Y₁ _).1 rfl u
  have h3 := MatrixLinearNs766.sum_eq_zero_lem_52 (MatrixLinearNs766.matrix_linear_lt_lem_110 (MatrixLinearNs766.nz i)).ne' (fderiv ℂ p₁ (τ y) u)
  generalize tensorLiouvilleDef_46 p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) = a at h1 ⊢
  generalize tensorLiouvilleDef_46 p₁ Y₁ (τ y) = b at h2 ⊢
  have e1 : (s y)⁻¹ • V - Y₁ (τ y) - fderiv ℂ p₁ (τ y) (a - fderiv ℂ τ y (-t) + -b) =
      ((s y)⁻¹ • (V - fderiv ℂ q y t) - fderiv ℂ p₁ (τ y) a) + ((-1 : ℂ) • (Y₁ (τ y) - fderiv ℂ p₁ (τ y) b) +
        ((s y)⁻¹ * fderiv ℂ s y t) • p₁ (τ y)) := by
    rw [d]
    simp only [map_add, map_sub, map_neg, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ s0, one_smul, neg_smul]
    abel
  change MatrixLinearNs766.ArtinGaloisNs1316 (p₁ (τ y)) (p₁ (τ y)) (fderiv ℂ p₁ (τ y) u) _ = 0 at h1 h2 ⊢
  rw [e1, map_add, map_add, map_smul, map_smul, h1, h2, h3, smul_zero, smul_zero, add_zero, add_zero]

theorem matrix_linear_prop_lem_2132 {G ξ : J → MatrixLinearNs2040 N} {p Y : E n → E N} {y : E n} (i : IsDerivEqZeroPred8 p y) (c : p y ∈ cone_2 G)
    (sp : ∀ w, derivSumDef_2 G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u)
    (e : ∀ j, derivSumDef_2 G (p y) (Y y) j + eval (p y) (ξ j) = 0) : IsConvexMeasureEqZeroPred20 G ξ (p y) (Y y - fderiv ℂ p y (tensorLiouvilleDef_46 p Y y)) := by
  refine ⟨c, fun j => ?_, fun w h => ?_⟩
  · have h := congrFun ((sp (fderiv ℂ p y (tensorLiouvilleDef_46 p Y y))).2 ⟨0, _, by rw [zero_smul, zero_add]⟩) j
    have e := e j
    simp only [derivSumDef_2, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at h e ⊢
    rw [h, sub_zero, e]
  · obtain ⟨a, u, rfl⟩ := (sp w).1 h
    have h := MatrixLinearNs766.core_arithmetic_eq_lem_90 one_ne_zero c.1 (Y y - fderiv ℂ p y (tensorLiouvilleDef_46 p Y y)) (fderiv ℂ p y u) 0 a
    rw [one_smul, one_smul, one_smul, zero_smul, add_zero, add_comm] at h
    exact h.trans ((MatrixLinearNs766.submoduleMvpolyPolyDef i Y _).1 rfl u)

theorem log_card_sum_le_lem {k N' : ℕ} {Ψ : E N' × E k → E N} {p : E m → E N'} {y : E m} {b : E k} (a : AnalyticAt ℂ Ψ (p y, b))
    (ap : AnalyticAt ℂ p y) (Y : E N') (v : E k) (t : E m) : fderiv ℂ Ψ (p y, b) (Y - fderiv ℂ p y t, v) =
      fderiv ℂ Ψ (p y, b) (Y, v) - fderiv ℂ (fun z => Ψ (p z, b)) y t := by
  have d : HasFDerivAt (fun z => Ψ (p z, b)) _ y := HasFDerivAt.comp y (g := Ψ) (f := fun z => (p z, b))
    a.differentiableAt.hasFDerivAt (ap.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const b y))
  rw [d.fderiv, ContinuousLinearMap.comp_apply, ← map_sub]
  congr 1
  simp

end PolynomialRingsNs2268

open PolynomialRingsNs2268 in
theorem polynomial_rings_eq_lem_5732 : MatrixLinearStruct34 → IsAnalyticDetIffPred → IsConvexMeasureExistsPred100 → IsConvexMeasureEqPred158 := by
  intro o pa combinatorics_graph_eq_lem_5482 σ J J' _ _ p U G G' P hc G₁ g f₁ complex_analytic_eq_lem_432 hg y polynomial_rings_eq_lem_2682 Z ε X ε₁ ψ v μ ν pj h_step_hyp_34336 mp h_step_hyp_31174 hμ hν
  obtain ⟨w, hw⟩ := combinatorics_graph_eq_lem_5482 σ J J' p U G G' P hc G₁ g f₁ complex_analytic_eq_lem_432 hg y polynomial_rings_eq_lem_2682 Z ε X ε₁ ψ v μ ν pj h_step_hyp_34336 mp h_step_hyp_31174 hμ hν
  have pa := pa σ J J' p U G G' P hc G₁ g f₁ complex_analytic_eq_lem_432 hg y polynomial_rings_eq_lem_2682
  refine ⟨((o.MatrixLinearNs2568.1 _ _ _ _ _ _ X ε₁ h_step_hyp_34336).2.2 ν hν).1, w, fun z => ?_⟩
  obtain ⟨c, p₀, Y, hY⟩ : ∃ (c : ComplexAnalyticNs64 (σ.r * σ.n) Z.M), ∃ p₀ Y, Loc (G' y) (derivCoeffSumDef σ.d' G' y v) ε c p₀ Y z := by
    obtain ⟨p₀, hp⟩ := (pj.artin_galois_prop_lem_1672 _).1 (Z.artin_galois_prop_lem_1672 z) z (mem_chart_source _ z)
    exact ⟨_, p₀, hμ.2.1 _ p₀ z (Z.artin_galois_prop_lem_1672 z) hp⟩
  refine ⟨c, _, hμ.2.2 c p₀ Y z hY, fun i => ?_⟩
  obtain ⟨c', p₁, Y₁, h_eq_hyp_166⟩ : ∃ (c' : ComplexAnalyticNs64 σ.n X.M), ∃ p₁ Y₁, Loc (G₁ y) (derivCoeffSumDef σ.d G₁ y v) ε₁ c' p₁ Y₁ (ψ i z) := by
    obtain ⟨p₁, hp⟩ := (h_step_hyp_34336.artin_galois_prop_lem_1672 _).1 (X.artin_galois_prop_lem_1672 (ψ i z)) _ (mem_chart_source _ _)
    exact ⟨_, p₁, hν.2.1 _ p₁ _ (X.artin_galois_prop_lem_1672 _) hp⟩
  refine ⟨c', _, hν.2.2 c' p₁ Y₁ _ h_eq_hyp_166, ?_⟩
  have hp := hY.2.1
  have h0 := hp.2.self_of_nhds
  obtain ⟨β, hβ⟩ : ∃ β, eval (p₀ (c z)) ((P y).h β) ≠ 0 :=
    ((hc.patch y polynomial_rings_eq_lem_2682).matrix_linear_nonempty_lem_12 ℂ (RingHom.id ℂ) (p₀ (c z)) ((o.MatrixLinearNs1394 _ _ _ _).1.2 h0.2.1)).1
  have h_lt_hyp_930 : matrixLinearDef_1486 (ψ i) c c' (c z) = c' (ψ i z) := congrArg (fun x => c' (ψ i x)) (c.left_inv hp.1)
  have matrix_linear_le_lem_368 : Tendsto (fun y' => ψ i (c.symm y')) (𝓝 (c z)) (𝓝 (ψ i z)) :=
    (h_step_hyp_31174 i).continuousAt.tendsto.comp (c.tendsto_symm hp.1)
  have val_exists_lem_152 : ContinuousAt (matrixLinearDef_1486 (ψ i) c c') (c z) := by
    rw [ContinuousAt, h_lt_hyp_930]
    exact (c'.continuousAt h_eq_hyp_166.2.1.1).tendsto.comp matrix_linear_le_lem_368
  have artin_galois_eq_lem_8148 : ∀ᶠ y' in 𝓝 (c z), eval (p₀ y') ((P y).h β) ≠ 0 :=
    (ContinuousAt.comp (g := fun x => eval x ((P y).h β)) (MvPolynomial.continuous_eval _).continuousAt
      h0.1.1.continuousAt).eventually_ne hβ
  have e1 := matrix_linear_le_lem_368.eventually (PolynomialRingsNs1272.val_lt_lem_294 h_eq_hyp_166)
  have h_step_hyp_42064 := pa _ h0.2.1 β i hβ
  have a0 : AnalyticAt ℂ (fun y' => (p₀ y', y)) (c z) := h0.1.1.prod analyticAt_const
  have artin_galois_le_lem_2152 : AnalyticAt ℂ (fun y' => push P g β i (p₀ y', y)) (c z) :=
    AnalyticAt.comp (g := push P g β i) (f := fun y' => (p₀ y', y)) h_step_hyp_42064.1 a0
  have im : IsDerivEqZeroPred8 p₁ (matrixLinearDef_1486 (ψ i) c c' (c z)) := by
    rw [h_lt_hyp_930]
    exact h_eq_hyp_166.2.1.2.self_of_nhds.1
  obtain ⟨h_step_hyp_44574, s, as, sum_eq_lem_1098⟩ := (o.CoreArithmeticNs1150 _ _ _ p₁ _ _ _ im artin_galois_le_lem_2152).1 val_exists_lem_152 h_step_hyp_42064.2.1.1 (by
    filter_upwards [hp.2, artin_galois_eq_lem_8148, e1] with y' a b l
    have r := l.2.1.2.self_of_nhds.2.2.1
    rw [c'.left_inv l.2.1.1] at r
    exact (mp _ a.2.1 β _ i b a.2.2.1.symm).symm.trans r.symm)
  have matrixSumDef_10 : AnalyticAt ℂ (fun y' => fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v)) (c z) :=
    (ContDiffAt.clm_apply (n := ω) (AnalyticAt.comp (g := fderiv ℂ (push P g β i)) (f := fun y' => (p₀ y', y))
      h_step_hyp_42064.1.fderiv a0).contDiffAt (hY.2.2.1.prod (analyticAt_const (v := v))).contDiffAt).analyticAt
  have IsAbsLePred194 : AnalyticAt ℂ (fun y' => Y₁ (matrixLinearDef_1486 (ψ i) c c' y')) (c z) :=
    AnalyticAt.comp (g := Y₁) (by rw [h_lt_hyp_930]; exact h_eq_hyp_166.2.2.1) h_step_hyp_44574
  have core_arithmetic_mem_lem_248 : AnalyticAt ℂ (fun y' => (s y')⁻¹ • fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v) -
      Y₁ (matrixLinearDef_1486 (ψ i) c c' y')) (c z) := ((as.inv sum_eq_lem_1098.self_of_nhds.1).smul matrixSumDef_10).sub IsAbsLePred194
  have artinGaloisDef_260 := (o.CoreArithmeticNs1150 _ _ _ p₁ _ _ _ im core_arithmetic_mem_lem_248).2 h_step_hyp_44574 (by
    filter_upwards [hp.2, artin_galois_eq_lem_8148, e1, sum_eq_lem_1098, hY.2.2.2] with y' a b l e r
    have t := ((pa _ a.2.1 β i b).2.2 v _ r).1
    rw [e.2] at t
    exact (l.2.1.2.self_of_nhds.2.2.2 _).1 (PolynomialRingsNs1272.deriv_sum_eq_zero_lem h_step_hyp_34336.form hν.1 e.1 l.2.2.2.self_of_nhds t))
  refine (artinGaloisDef_260.congr ?_).eventually_analyticAt.mono fun _ h => h.differentiableAt
  filter_upwards [hp.2, artin_galois_eq_lem_8148, e1, sum_eq_lem_1098.eventually_nhds, hY.2.2.2, h_step_hyp_44574.eventually_analyticAt, as.eventually_analyticAt]
    with y' a b l e r h_step_hyp_44574 as
  have t := hw (c.symm y') i (p₀ y') _ β c' p₁ (s y') a.2.2.1.symm (matrix_linear_prop_lem_2132 a.1 a.2.1 a.2.2.2 r) b l.1 l.2.1 e.self_of_nhds.2
  rw [log_card_sum_le_lem (pa _ a.2.1 β i b).1 a.1.1] at t
  refine (sum_eq_lem_20 (τ := matrixLinearDef_1486 (ψ i) c c') Y₁ (tensorLiouvilleDef_46 p₀ Y y') _ l.2.1.2.self_of_nhds.1 h_step_hyp_44574 as e).trans ?_
  exact congrArg (fun u => u - fderiv ℝ (matrixLinearDef_1486 (ψ i) c c') y' (-tensorLiouvilleDef_46 p₀ Y y') + -tensorLiouvilleDef_46 p₁ Y₁ (matrixLinearDef_1486 (ψ i) c c' y')) t.symm

end ProjectiveVarieties.CoreArithmeticNs3214
