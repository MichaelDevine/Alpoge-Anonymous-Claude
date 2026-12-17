import Proofs.Matrix.MatrixComplexFilter16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_4567
open Matrix Complex Filter Topology Metric aux_sym_6671.L
open aux_sym_6671.N (AuxNs120 complexDef_122)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156)
open aux_sym_6671.aux_sym_10665.Y aux_sym_6671.N.MatrixDetNs5
open aux_sym_6671.aux_sym_10665.P (aux_sym_4150)
variable {D : AuxStruct54}

theorem aux_sym_1413 (a b c : ℂ) : HasDerivAt (fun ζ : ℂ => a + ζ * b + ζ * ζ * c) b 0 :=
  ((((hasDerivAt_id' (0 : ℂ)).mul_const b).const_add a).add
    (((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' (0 : ℂ))).mul_const c)).congr_deriv (by simp)
theorem complex_deriv_lem_122 (Z : aux_sym_3583 D.n ℂ) : HasDerivAt (fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j) (fun i j => ad D.L ℂ Z i j) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have : (fun ζ : ℂ => D.e2 (ζ • Z) i j) =
        fun ζ => (1 : aux_sym_5046 D.n ℂ) i j + ζ * ad D.L ℂ Z i j + ζ * ζ * (2⁻¹ * (ad D.L ℂ Z ^ 2) i j) := funext fun ζ => by
      rw [AuxStruct54.e2, L.aux_sym_8511, smul_pow]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    show HasDerivAt (fun ζ : ℂ => D.e2 (ζ • Z) i j) (ad D.L ℂ Z i j) 0
    rw [this]
    exact aux_sym_1413 _ _ _
theorem aux_decl_466 {C t : ℝ} (aux_sym_3044 : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C) {Z : aux_sym_3583 D.n ℂ} (h3 : ad D.L ℂ Z ^ 3 = 0) (t0 : 0 < t)
    (h : ∀ ζ ∈ ball (0 : ℂ) t, ∃ p, complexDef_122 D (D.e2 (ζ • Z)) D.y₀ p) : ‖D.pm D.y₀ *ᵥ Z‖ ≤ C / t := by
  have aux_sym_1524 := aux_lem_11768
  have ga : ∀ ζ : ℂ, AuxNs120 D (D.e2 (ζ • Z)) := fun ζ => (aux_sym_1524 D).1 _ (by rw [L.aux_sym_8511, smul_pow, h3, smul_zero])
  have aux_sym_5420 : ∀ p : ℂ, aux_sym_5904 (subalgebraComplexAnalyticDef_2 p) fun ζ : ℂ => D.e2 (ζ • Z) := fun p => aux_sym_9621.e2 (complex_analytic_iff_lem_4.2 (analyticAt_id.smul analyticAt_const))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → aux_sym_3583 D.n ℂ, φ = fun ζ => D.co D.y₀ (aux_sym_489 D.y₀ (D.e2 (ζ • Z))) := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ φ (ball 0 t) := fun ζ hζ => by
    rw [hφ]; exact (aux_sym_8472 aux_sym_1524 aux_sym_6407 aux_sym_4150 (aux_sym_5420 ζ) ga (aux_lem_340 (h ζ hζ))).2.2.differentiableAt.differentiableWithinAt
  have aux_sym_4746 : D.e2 ((0 : ℂ) • Z) = 1 := by rw [zero_smul, aux_eq_lem_1009]
  have aux_sym_5027 : φ 0 = 0 := by rw [congrFun hφ 0, aux_sym_4746, aux_lem_30529 aux_sym_1524 aux_sym_4150 aux_lem_2885 (aux_lem_778 aux_sym_4150), aux_sym_6847]
  have b := norm_deriv_le_div_of_mapsTo_ball d (R₂ := C) (fun ζ hζ => by
    rw [aux_sym_5027, mem_closedBall_zero_iff, congrFun hφ ζ]; exact aux_sym_3044 _ (aux_lem_340 (h ζ hζ)).1) t0
  obtain ⟨Φ, aux_sym_1240, aux_sym_10781, k⟩ := aux_sym_6407 D _ aux_sym_4150 _ aux_sym_4150
  have aux_sym_10825 : (fun i j => D.e2 ((0 : ℂ) • Z) i j) = (1 : aux_sym_5046 D.n ℂ) := aux_sym_4746
  have aux_sym_1771 := (complex_deriv_lem_122 Z).continuousAt.tendsto
  rw [aux_sym_10825] at aux_sym_1771
  have ev : φ =ᶠ[𝓝 0] Φ ∘ fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j := (aux_sym_1771.eventually (k _ univ_mem)).mono fun ζ hζ => by
    obtain ⟨y, -, aux_sym_6691, aux_sym_5404⟩ := hζ (ga ζ)
    rw [congrFun hφ ζ, aux_lem_30529 aux_sym_1524 aux_sym_4150 (ga ζ) aux_sym_6691]
    exact aux_sym_5404
  rw [ev.deriv_eq, (aux_sym_1240.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ (complex_deriv_lem_122 Z) aux_sym_10825.symm).deriv] at b
  exact (congrArg norm (aux_sym_10781 Z rfl)).symm.trans_le b

end aux_sym_6671.Z.aux_sym_4567
