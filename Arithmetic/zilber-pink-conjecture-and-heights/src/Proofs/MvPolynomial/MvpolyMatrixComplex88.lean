import Proofs.MvPolynomial.MvpolyPolyMatrixEq67
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinIndep17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.J
open Matrix Complex Filter Topology Metric aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.aux_sym_7103.P
open aux_sym_6671.W (aux_decl_266 aux_decl_190 Int AuxNs292 auxDef_194 aux_sym_8415 auxDef_2239 AuxStruct50 AuxNs79 aux_sym_2804 AuxNs5263 aux_sym_995 aux_sym_4831 aux_sym_10481 aux_sym_3402 aux_sym_816 aux_sym_1372 matrixDef_334)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230 aux_sym_911)
open aux_sym_6671.N.MatrixDetNs5 (subalgebraComplexAnalyticDef_2)
open MvPolynomial (eval aeval IsHomogeneous)
section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
end
variable {D : AuxStruct54} {M w : ℕ} {y : aux_sym_3583 D.n ℝ} (c : AuxStruct68 D)
omit c in
theorem aux_lem_31307 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (fr : Lie.auxDef_12162) (lv : F.aux_sym_3085) (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_1403 : aux_sym_298.auxDef_229)
    (aux_sym_6249 : aux_sym_4547) (aux_sym_3836 : AuxNs317.auxDef_7998) (aux_sym_4960 : auxDef_11178) (wz : aux_sym_2902.auxDef_628) (he : convexComplexSumDef) (aux_sym_10261 : auxDef_369) (dg : convexComplexAnalyticDef) (aux_sym_3644 : AuxNs3090) : AuxNs1509 := fun n => by
  obtain ⟨c₁, -, H⟩ := aux_sym_3644 n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d aux_sym_6643 fs h k hk y hy g aux_sym_9350 => ?_⟩
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (aux_sym_3038 aux_sym_10261 p d h hy)
  obtain ⟨μ, hμ⟩ := aux_lem_30349 c hc ce aux_sym_1403 aux_sym_10261 wz he p d aux_sym_6643 (fun i => (fs i).1.1) h hy n0
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩ := convex_mem_lem_3 c hy
  obtain ⟨G, g1, g2, aux_sym_8244⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ aux_sym_9003 aux_sym_6212 aux_sym_2337 aux_sym_4882 (by positivity) (fun i => by
    have f : D.AuxStruct153 M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(aux_sym_10006 D).sub_mem ((aux_sym_10006 D).smul_mem (fs i).1 _)
      ((aux_sym_10006 D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := aux_sym_6938 ch aux_sym_1524 cn aux_sym_6249 aux_sym_3836 aux_sym_4960 p d f
    exact of_norm_lem_43 c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (aux_sym_95 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := aux_lem_20123 c hy (aux_sym_298.aux_sym_3719.aux_sym_6549 c hc ce fr) g1
  have mG : aux_sym_8265 y c G ∈ aux_sym_10006 D := ⟨of_complex_deriv_lem_2 c g1.1, C, _, hC⟩
  have aux_sym_3888 := (aux_sym_9451 c aux_sym_1403 hy g1.1).differentiableAt
  have h_step_36976 := ((aux_sym_9451 c aux_sym_1403 hy (complex_deriv_lem_163 c aux_sym_9350)).differentiableAt.fun_mul ((aux_sym_3888.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => aux_sym_4565 y c g z * (G z ^ 2)⁻¹) 0 = a at h_step_36976
  have dA : Differentiable ℂ fun z => aux_sym_4565 y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := aux_sym_2337.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (aux_eq_lem_10926 c (x := x) (f := 0) m).1)
  have aux_sym_7235 : aux_sym_8265 y c (fun z => aux_sym_4565 y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ aux_sym_10006 D :=
    ⟨of_complex_deriv_lem_2 c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => eq_of_complex_lem_288 c (y := y) (G := fun z => aux_sym_4565 y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖aux_sym_8265 y c (fun z => aux_sym_4565 y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize aux_sym_8265 y c (fun z => aux_sym_4565 y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at aux_sym_7235 hA hC'
  have aux_sym_442 := mul_mem (_root_.pow_mem mG 2) aux_sym_7235
  obtain ⟨f1, f2, aux_sym_2616⟩ := H D hn M ((aux_decl_190 D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d aux_sym_442.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : aux_decl_190 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, aux_sym_9078.aux_sym_5591 (s x) (s y) → ∀ γ ∈ D.aux_sym_5807 M, aux_sym_47 γ x ≠ y → aux_sym_8265 y c G (aux_sym_47 γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 i) m
    refine aux_sym_8244 _ (aux_eq_lem_10926 c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(aux_eq_lem_10926 c m').2, show s (aux_sym_47 γ x) j = _ from (fs j).2 γ i x m, show s (aux_sym_47 γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have aux_sym_7014 : ∀ γ : D.aux_sym_5807 M, γ ≠ 1 → aux_sym_8265 y c G (aux_sym_47 γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (aux_decl_202 lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, aux_sym_10665.aux_sym_120 D 1 k f x = f x := fun f x m => by
    rw [aux_sym_10665.aux_sym_120, aux_sym_324, show aux_sym_364 D 1 = 1 from aux_eq_lem_9070, aux_eq_lem_13875 cn m, one_pow, div_one]
  have aux_sym_7933 : ∀ f, aux_sym_4565 y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (aux_eq_lem_10926 c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [aux_sym_7014 γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← aux_sym_7933 A, hA _ aux_sym_4882, aux_sym_8265, sub_self, map_zero, add_zero, aux_sym_7933]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ aux_sym_298.MatrixDetNs28.aux_decl_369 c hc ce v
    have aux_sym_10448 := fun γ : D.aux_sym_5807 M => fun f m => ((aux_lem_1976 cn aux_sym_1771 lv D).2.2 γ k f (aux_sym_298.aux_sym_9507.aux_lem_7335 γ.2)).1 m
    have fd : ∀ f, D.aux_sym_8435 f → aux_decl_266 D (c.B *ᵥ u) f y = fderiv ℂ (aux_sym_4565 y c f) 0 u := fun f o => by rw [aux_eq_lem_3546 c o hy, aux_lem_6283]
    have aux_sym_3724 := fun f (o : D.aux_sym_8435 f) => (aux_sym_9451 c aux_sym_1403 hy (complex_deriv_lem_163 c o)).differentiableAt.hasFDerivAt
    refine ((aux_sym_2616 y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (aux_sym_10448 γ _ aux_sym_442).1, (((aux_sym_3724 _ (aux_mem_lem_2071 c (aux_sym_298.aux_sym_9507.aux_lem_7335 γ.2) mG).1).pow 2).fun_mul (aux_sym_3724 _ (aux_sym_10448 γ _ aux_sym_7235).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (aux_sym_4565 y c (aux_sym_10665.aux_sym_120 D γ k (aux_sym_8265 y c G ^ 2 * A))) _ 0).fderiv,
        aux_sym_7933, aux_sym_7014 γ q]
      simp
    rw [fd _ (aux_sym_10448 1 _ aux_sym_442).1, fd _ aux_sym_9350, ((aux_sym_3888.hasFDerivAt.pow 2).fun_mul h_step_36976 |>.congr_of_eventuallyEq
      ((aux_sym_3888.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (aux_sym_4565 y c g) _ 0).fderiv,
      ((aux_sym_3888.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (aux_sym_4565 y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((aux_sym_9003.eventually_mem aux_sym_4882).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (eq_of_complex_lem_288 c m) (hA z m))) :
          HasFDerivAt (aux_sym_4565 y c (aux_sym_10665.aux_sym_120 D (1 : D.aux_sym_5807 M) k (aux_sym_8265 y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← aux_sym_10662, inv_mul_cancel, aux_sym_324]⟩]
end aux_sym_6671.aux_sym_10278.J
