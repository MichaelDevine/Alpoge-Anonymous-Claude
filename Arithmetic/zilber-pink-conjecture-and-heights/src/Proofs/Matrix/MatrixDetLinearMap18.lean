import Proofs.Matrix.MatrixComplexFilter16
import Proofs.Matrix.MatrixDetSubmodule45

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_4567
open Matrix Complex Filter Topology aux_sym_2281.B aux_sym_6671.aux_sym_298 aux_sym_6671.aux_sym_298.aux_sym_9507 aux_sym_6671.aux_sym_298.MvpolyMatrixNs34 aux_sym_6671.aux_sym_298.aux_sym_3719 aux_sym_6671.aux_sym_298.MatrixDetNs28
open aux_sym_6671.aux_sym_10665 (aux_sym_4497)
open aux_sym_6671.N (AuxNs120 complexDef_122)
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 complex_analytic_iff_lem_4)
variable {D : AuxStruct54} (c : AuxStruct68 D) {t : aux_sym_5046 D.n ℝ} (g : aux_sym_4497 D t) {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include g h

theorem complex_analytic_lem_14 : AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v := by
  have aux_sym_1524 := L.aux_lem_11768
  obtain ⟨F, -, hF⟩ := left c
  have aux_sym_2072 : ∀ u, AuxNs120 D (D.e2 (c.B *ᵥ u)) := fun u => (aux_sym_1524 D).1 _ (((aux_sym_1524 D).2.2 _ aux_mem_lem_1004).2.1 _ (eq_of_complex_lem_754 (aux_sym_1307 c u)))
  have ga : ∀ u, AuxNs120 D (t.map ofReal * D.e2 (c.B *ᵥ u)) := fun u => N.MatrixDetNs5.aux_sym_2164 (aux_lem_24750 g.1) (aux_sym_2072 u)
  have tg : ∀ u ∈ c.Ω, complexDef_122 D (t.map ofReal * D.e2 (c.B *ᵥ u)) D.y₀ (t *ᵥ c.pt u) := fun u hu => by
    have tr := (((L.aux_lem_6194 D).1 _ aux_mem_lem_1004).2 _ (c.bij.1 u hu).1).2.1
    rw [aux_lem_31147 c hu] at tr
    exact (aux_sym_10665.Y.aux_lem_12298 aux_sym_1524 aux_mem_lem_1004 (aux_sym_2072 u) tr (aux_lem_24750 g.1)).1 (aux_lem_4067 g (c.bij.1 u hu).1)
  have aux_sym_5420 : aux_sym_5904 (subalgebraComplexAnalyticDef_2 v) fun u => t.map ofReal * D.e2 (c.B *ᵥ u) := (aux_sym_5904.const _).mul (aux_sym_9621.e2 (complex_analytic_iff_lem_4.2 (aux_sym_378 c.B.mulVecLin v)))
  refine ((aux_sym_378 F _).comp (aux_sym_10665.Y.aux_sym_8472 aux_sym_1524 aux_sym_6407 aux_mem_lem_1004 aux_sym_5420 ga (tg v h)).2.2).congr ((c.op.1.eventually_mem h).mono fun u hu => ?_)
  show F (D.co D.y₀ (aux_sym_10665.Y.aux_sym_489 D.y₀ (t.map ofReal * D.e2 (c.B *ᵥ u)))) = c.cd (t *ᵥ c.pt u)
  rw [aux_sym_10665.Y.aux_lem_30529 aux_sym_1524 aux_mem_lem_1004 (ga u) (tg u hu)]
  exact hF _ (g.2 _ (c.bij.1 u hu).1)

theorem det_linear_map_eq_lem_2 : D.aux_sym_9256 (t.map ofReal) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap).det = 1 := by
  have hc := L.aux_lem_25823
  have ce := L.aux_lem_31058
  obtain ⟨m1, aux_sym_1112, -⟩ := c.bij.2 _ (g.2 _ (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (t *ᵥ c.pt v)) v
    (c.aux_sym_5420.1 _ m1).differentiableAt.hasFDerivAt
    ((complex_analytic_lem_14 c g h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap t.mulVecLin).hasFDerivAt.comp v
        (c.aux_sym_5420.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (g.2 _ (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (t *ᵥ c.pt v)) (A *ᵥ w) = t *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have aux_sym_7858 : ∀ η w, D.aux_sym_905 D.y₀ *ᵥ η = I • η →
      aux_decl_12 D (t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = aux_decl_12 D η (c.B *ᵥ w) := fun η w e => by
    have f := aux_sym_288 c hc ce h e
    have p := aux_sym_352 c hc ce m1 (u := t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [aux_sym_1112, AuxStruct54.aux_sym_905, L.eq_of_matrix_lem_759, mulVec_mulVec, ← (aux_lem_24750 g.1).2, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := aux_sym_6643 (E := (D.aux_sym_905 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) aux_sym_1400
      (aux_sym_8728 D.mem) (shift (aux_sym_1307 c v)) (aux_sym_1307 c w)
    have z' : ∀ x, aux_decl_12 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← complex_eq_lem_383, z, map_zero]
    rw [e2, L.eq_of_matrix_lem_759, complex_eq_lem_137, N.MatrixDetNs5.aux_eq_lem_10492 (aux_lem_24750 g.1), ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((aux_sym_352 c hc ce h f w).symm.trans p)]
    simp only [AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * G = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := aux_decl_369 c hc ce x
    rw [hG, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : G * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hG, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.aux_sym_68 D.y₀ * t.map ofReal * D.e2 (c.B *ᵥ v) * D.aux_sym_68 D.y₀ + (1 - D.aux_sym_68 D.y₀))ᵀ * aux_sym_9261 D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = aux_sym_9261 D.L ℂ := aux_lem_10768 fun u x => by
    have b : ∀ s w, aux_decl_12 D (D.aux_sym_68 D.y₀ *ᵥ s) (c.B *ᵥ w) = aux_decl_12 D s (c.B *ᵥ w) := fun s w => by
      rw [← eq_of_complex_lem_231, eq_of_complex_lem_754 (aux_sym_1307 c w)]
    have a := aux_sym_7858 _ (G *ᵥ x) (eq_of_complex_lem_411 D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← complex_eq_lem_137, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = aux_decl_12 D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, eq_of_complex_lem_231, aux_eq_lem_10497 (eq_of_complex_lem_411 D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [AuxStruct54.aux_sym_9256, aux_lem_31147 c h]
  exact mul_right_cancel₀ (det_ne_zero_lem_7 D.mem) (this.trans (one_mul _).symm)

omit g h in
theorem aux_sym_7148 : detComplexAnalyticDef_4 := fun _ c _ g _ h => ⟨complex_analytic_lem_14 c g h, by
  rw [mul_comm, ← det_linear_map_eq_lem_2 c g h, LinearMap.det_toMatrix']⟩

end aux_sym_6671.Z.aux_sym_4567
