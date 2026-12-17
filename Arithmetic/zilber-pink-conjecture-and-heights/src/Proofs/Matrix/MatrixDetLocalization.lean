import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169
import Proofs.Matrix.MatrixDetComplex32
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_3159
open Matrix Complex Filter Topology aux_sym_6671.L
variable {D D₁ : AuxStruct54} {c z : aux_sym_3583 D.n ℝ} {w : ℂ → aux_sym_3583 D.n ℝ}

theorem complex_deriv_of_dist_lem_3 {F} (h : D.aux_sym_8435 F) (m : ∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.X) (d : DifferentiableAt ℂ (fun t => D.co D.y₀ (w t)) 0) :
    DifferentiableAt ℂ (fun t => F (w t)) 0 :=
  let ⟨_, p, q⟩ := h
  have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  (((p _ ⟨_, m 0 o, rfl⟩).comp 0 (d.differentiableWithinAt (s := Metric.ball 0 1)) fun t u => Set.mem_image_of_mem _ (m t u)).congr
    (fun t u => q _ (m t u))
    (q _ (m 0 o))).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
theorem aux_lem_11520 (a : D.AuxNs4853 w) : DifferentiableAt ℂ (fun t => D.co D.y₀ (w t)) 0 :=
  (differentiableOn_pi.2 a.1).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
variable (ch : N.aux_sym_8136)
include ch
theorem aux_sym_7737 (aux_sym_1524 : N.auxDef_11238) (aux_sym_6407 : N.auxDef_13518) (a : D.AuxNs4853 w) : DifferentiableAt ℂ (fun t => D.co (w 0) (w t)) 0 := by
  have m0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h := a.2.1 0 (Metric.mem_ball_self one_pos)
  have k := ((ch D).1 _ m0).2
  have u : ∀ x ∈ D.X, N.AuxNs120 D (D.e2 (D.co D.y₀ x)) := fun x b => (aux_sym_1524 D).1 _ (((aux_sym_1524 D).2.2 _ m0).2.1 _ (k x b).1)
  obtain ⟨Φ, aux_sym_5420, -, ev⟩ := aux_sym_6407 D _ h _ h
  have i := mul_nonsing_inv _ (u _ h).1
  have i' := aux_sym_10576.aux_decl_130 (u _ h).2 i
  generalize (D.e2 (D.co D.y₀ (w 0)))⁻¹ = B at i i'
  have d : DifferentiableAt ℂ (fun t i j => (D.e2 (D.co D.y₀ (w t)) * B) i j) 0 := differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => by
    have := differentiableAt_pi.1 (aux_lem_11520 a)
    simp only [AuxStruct54.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  refine (DifferentiableAt.comp 0 (Eq.mpr (congrArg (DifferentiableAt ℂ Φ) i) aux_sym_5420.differentiableAt) d).congr_of_eventuallyEq ?_
  filter_upwards [d.continuousAt.tendsto.eventually (Eq.mpr (congrArg (Filter.Eventually _ <| 𝓝 ·) i) (ev _ self_mem_nhdsWithin)),
    Metric.ball_mem_nhds (0 : ℂ) one_pos] with t e b
  have g : N.AuxNs120 D (D.e2 (D.co D.y₀ (w t)) * B) := ⟨det_mul _ B ▸ (u _ (a.2.1 t b)).1.mul (isUnit_det_of_left_inverse i), aux_sym_10576.mul (u _ (a.2.1 t b)).2 i'⟩
  obtain ⟨y, -, e1, e2⟩ := e g
  rw [(((aux_sym_1524 D).2.2 _ h).2.2.2 _ y g e1).1 (w t) (((((aux_sym_1524 D).2.2 _ m0).2.2.2 _ _ (u _ h) (k _ h).2.1).2.1 _ _ g).2 (by
    rw [mul_assoc, mul_eq_one_comm.1 i, mul_one]; exact (k _ (a.2.1 t b)).2.1))]
  exact e2
theorem eq_of_matrix_lem_371 {α : Matrix (Fin D.n) (Fin D₁.n) ℚ} (l : Top.aux_sym_10258 D₁ D α z) {x y : aux_sym_3583 D₁.n ℝ} (hx : x ∈ D₁.X) (hy : y ∈ D₁.X) :
    D.co (aux_sym_4062 α *ᵥ x + z) (aux_sym_4062 α *ᵥ y + z) = (aux_sym_4062 α).map ofReal *ᵥ D₁.co x y := by
  have r : ∀ y, ad D.L ℝ (aux_sym_4062 α *ᵥ y) * aux_sym_4062 α = aux_sym_4062 α * ad D₁.L ℝ y := fun y => by
    have : ∀ i, ad D.L ℝ (aux_sym_4062 α *ᵥ Pi.single i 1) * aux_sym_4062 α = aux_sym_4062 α * ad D₁.L ℝ (Pi.single i 1) := fun i => by
      rw [show Pi.single i (1 : ℝ) = aux_sym_8218 (Pi.single i 1) from funext fun j => by simp [aux_sym_8218, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)],
        eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, ← aux_eq_lem_15563, l.lie]
    rw [pi_eq_sum_univ' y]
    simp only [mulVec_sum, mulVec_smul, sum_eq_of_finset_lem_161, aux_sym_8511, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, this]
  have a : ∀ y, D.aux_sym_905 (aux_sym_4062 α *ᵥ y + z) * (aux_sym_4062 α).map ofReal = (aux_sym_4062 α).map ofReal * D₁.aux_sym_905 y := fun y => by
    rw [AuxStruct54.aux_sym_905, AuxStruct54.aux_sym_905, complex_eq_lem_106, complex_eq_lem_106]
    refine (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (Matrix.map · ofReal) ?_).trans (Matrix.map_mul (f := ofRealHom)))
    rw [aux_sym_5935, Matrix.add_mul, r, l.aux_sym_5619.1, add_zero]
  have b : D.aux_sym_905 (aux_sym_4062 α *ᵥ y + z) *ᵥ aux_sym_135 z = 0 := by
    rw [AuxStruct54.aux_sym_905, complex_eq_lem_106, ← eq_of_matrix_lem_759, aux_sym_5935, add_mulVec, aux_sym_6513, aux_eq_lem_10312, mulVec_mulVec, l.aux_sym_5619.1]
    exact funext fun i => by simp [aux_sym_135]
  have s : aux_sym_135 (aux_sym_4062 α *ᵥ x + z) = (aux_sym_4062 α).map ofReal *ᵥ aux_sym_135 x + aux_sym_135 z := eq_of_matrix_lem_759 (aux_sym_4062 α) x ▸ funext fun i => ofReal_add _ _
  have d := (((ch D).1 _ (l.mem x hx)).2 _ (l.mem y hy)).2.2.1.isUnit
  have d₁ := (((ch D₁).1 _ hx).2 _ hy).2.2.1.isUnit
  generalize (aux_sym_4062 α).map ofReal = G at a s
  have p : ∀ y, D.pm (aux_sym_4062 α *ᵥ y + z) * G = G * D₁.pm y := fun y => by
    simp only [AuxStruct54.pm, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, a]
    rw [← Matrix.mul_assoc, a, Matrix.mul_assoc]
  have q : ∀ y, (1 - D.pm (aux_sym_4062 α *ᵥ y + z)) * G = G * (1 - D₁.pm y) := fun y => by
    rw [Matrix.mul_sub, Matrix.sub_mul, p, Matrix.mul_one, Matrix.one_mul]
  rw [AuxStruct54.co, AuxStruct54.co, s, mulVec_add, show D.pm (aux_sym_4062 α *ᵥ y + z) *ᵥ aux_sym_135 z = 0 by simp [AuxStruct54.pm, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, b], add_zero,
    mulVec_smul]
  simp only [mulVec_mulVec, p]
  have e : (D.pm (aux_sym_4062 α *ᵥ y + z) * D.pm (aux_sym_4062 α *ᵥ x + z) + (1 - D.pm (aux_sym_4062 α *ᵥ y + z)) * (1 - D.pm (aux_sym_4062 α *ᵥ x + z))) * G =
      G * (D₁.pm y * D₁.pm x + (1 - D₁.pm y) * (1 - D₁.pm x)) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, p, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p, q, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [← nonsing_inv_mul_cancel_left _ (G * (_ * _)) d, ← Matrix.mul_assoc _ G (_ * _), e, Matrix.mul_assoc G, mul_nonsing_inv_cancel_left _ _ d₁]
variable {𝔱 U : aux_sym_5898 D.n} {h_step_7904 : aux_sym_5898 D₁.n} {φ : Matrix (Fin D.n) (Fin D₁.n) ℤ}
omit ch in
theorem aux_sym_6928 : aux_sym_4062 (φ.map Int.cast) = φ.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem complex_deriv_eq_lem (aux_sym_1524 : N.auxDef_11238) (aux_sym_6407 : N.auxDef_13518) (l : AuxNs3273 c 𝔱 U D₁ h_step_7904 φ z) (a : D.AuxNs4853 w) (aux_sym_6643 : w 0 = c) (m : ∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.aux_sym_179 U c) :
    ∃ w₁ : ℂ → aux_sym_3583 D₁.n ℝ, w₁ 0 = D₁.y₀ ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, w₁ t ∈ D₁.X ∧ φ.map Int.cast *ᵥ w₁ t + z = w t) ∧
      ∀ F, D₁.aux_sym_8435 F → DifferentiableAt ℂ (fun t => F (w₁ t)) 0 := by
  rw [l.pt.2] at m
  choose! w₁ m1 aux_sym_1112 using m
  obtain ⟨ψ, e⟩ : ∃ ψ : Matrix (Fin D₁.n) (Fin D.n) ℝ, ψ * φ.map (Int.cast : ℤ → ℝ) = 1 := by
    have : (φᵀ * φ).det ≠ 0 := fun t => by
      obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 t
      exact a (l.aux_sym_4565.2.1 ((dotProduct_self_eq_zero.1 (by rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, b, zero_dotProduct])).trans
        (mulVec_zero φ).symm))
    refine ⟨((φᵀ * φ).map (Int.castRingHom ℝ))⁻¹ * φᵀ.map (Int.castRingHom ℝ), ?_⟩
    rw [Matrix.mul_assoc]
    exact (congrArg _ Matrix.map_mul.symm).trans (nonsing_inv_mul _ ((Int.castRingHom ℝ).map_det (φᵀ * φ) ▸ (Int.cast_ne_zero.2 this).isUnit))
  refine ⟨w₁, ?_, fun t b => ⟨m1 t b, aux_sym_1112 t b⟩, fun F h => complex_deriv_of_dist_lem_3 h m1 ?_⟩
  · simpa only [mulVec_mulVec, e, one_mulVec] using congrArg (ψ *ᵥ ·) (add_right_cancel ((aux_sym_1112 0 (Metric.mem_ball_self one_pos)).trans (aux_sym_6643.trans l.pt.1)))
  refine (((ψ.map ofReal).mulVecLin.toContinuousLinearMap.differentiableAt).comp 0 (aux_sym_7737 ch aux_sym_1524 aux_sym_6407 a)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with t b
  show _ = ψ.map ofReal *ᵥ D.co (w 0) (w t)
  rw [aux_sym_6643, l.pt.1, ← aux_sym_1112 t b, ← aux_sym_6928, eq_of_matrix_lem_371 ch l.aux_sym_4565.1 (mem_connectedComponentIn D₁.mem) (m1 t b), mulVec_mulVec, aux_sym_6928]
  exact ((congrArg (· *ᵥ _) ((Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (Matrix.map · ofReal) e).trans
    (Matrix.map_one _ ofReal_zero ofReal_one)))).trans (one_mulVec _)).symm
omit ch in
theorem aux_eq_lem_15992 (l : AuxNs3273 c 𝔱 U D₁ h_step_7904 φ z) {α : aux_sym_5046 D.n ℚ} (h : ∀ a ∈ D.aux_sym_5619 U, α *ᵥ a = a) : aux_sym_4062 α *ᵥ z = z := by
  refine (aux_lem_31391 (W := (aux_sym_4062 α).mulVecLin.eqLocus .id)).2 (fun a b => (eq_of_matrix_lem_481 α a).trans (congrArg aux_sym_8218 (h a b))) (aux_lem_33201.2 fun ψ => aux_iff_lem_1823.2 fun x b => ?_)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose x' e using hd
  replace e : aux_sym_7755 x' = (d.1 : ℚ) • x := funext fun i => (e i).trans (zsmul_eq_mul _ _)
  obtain ⟨x₁, rfl⟩ := (l.aux_sym_4565.2.2 x').1 (e ▸ U.smul_mem _ b)
  refine (smul_eq_zero_iff_right (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d.2) : (d.1 : ℚ) ≠ 0)).1 ?_
  rw [← smul_mulVec, ← aux_sym_8511, ← e, aux_eq_lem_10312, ← aux_eq_lem_3564, show aux_sym_7755 (φ *ᵥ x₁) = φ.map Int.cast *ᵥ aux_sym_7755 x₁ from funext ((Int.castRingHom ℚ).map_mulVec φ x₁),
    ← eq_of_matrix_lem_481, mulVec_mulVec, l.aux_sym_4565.1.aux_sym_5619.1, zero_mulVec]
  exact funext fun i => by simp

end aux_sym_6671.aux_sym_3000.aux_sym_3159
