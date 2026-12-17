import Proofs.Matrix.MatrixSubmoduleLinearMapEq35

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.S
open Matrix Complex aux_sym_6671 aux_sym_6671.L Set Filter Topology
open aux_sym_2832 (aux_sym_267)
variable {n m : ℕ} {D : aux_sym_2482 n} {y y₀ : aux_sym_3583 n ℝ} {ξ δ : aux_sym_3583 n ℂ}

def auxDef_11668 : Prop := ∀ n (D : aux_sym_2482 n) y₀, AuxNs94 D y₀ → ∃ (O : Set (aux_sym_3583 n ℂ)) (Ψ : aux_sym_3583 n ℂ → aux_sym_3583 n ℂ), Convex ℝ O ∧ 0 ∈ O ∧ Ψ 0 = m₀ D y₀ ∧
  (∀ ξ ∈ O, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ (∀ᶠ ζ in 𝓝 ξ, ad D.L ℂ (m₀ D y₀) *ᵥ ζ = -ζ → ζ ∈ O) ∧ AnalyticAt ℝ Ψ ξ ∧ aux_sym_1065 D (m₀ D y₀) ξ (Ψ ξ)) ∧
  Ψ '' O = {μ | ∃ y ∈ aux_sym_7783 D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = aux_sym_6220 D y v s}
section
variable {E F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {w : E}
theorem analytic_lem_2 (T : F →ₗ[ℝ] F') {f : E → F} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => T (f x)) w :=
  ((LinearMap.toContinuousLinearMap T).analyticAt _).comp h
theorem analytic_of_complex_lem_10 (c : ℂ) {f : E → aux_sym_3583 n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => c • f x) w :=
  analytic_lem_2 ((LinearMap.lsmul ℂ _ c).restrictScalars ℝ) h
theorem analytic_of_complex_lem_5 (A : Matrix (Fin m) (Fin n) ℂ) {f : E → aux_sym_3583 n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => A *ᵥ f x) w :=
  analytic_lem_2 (A.mulVecLin.restrictScalars ℝ) h
theorem complex_analytic_lem_68 {f g : E → aux_sym_3583 n ℂ} (h : AnalyticAt ℝ f w) (h' : AnalyticAt ℝ g w) : AnalyticAt ℝ (fun x => ad D.L ℂ (f x) *ᵥ g x) w :=
  analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ =>
    (analytic_lem_2 ((entryLinearMap ℂ ℂ i j ∘ₗ aux_sym_5248 D.L ℂ).restrictScalars ℝ) h).fun_mul (analyticAt_pi_iff.1 h' j)
theorem analytic_of_det_lem {k : E → aux_sym_5046 n ℝ} (h : ∀ p q, AnalyticAt ℝ (fun y => k y p q) w) (h0 : (k w).det ≠ 0) (p q) :
    AnalyticAt ℝ (fun y => (k y)⁻¹ p q) w := by
  let R : Subring (E → ℝ) :=
    { carrier := {f | AnalyticAt ℝ f w}
      mul_mem' := AnalyticAt.mul
      add_mem' := AnalyticAt.add
      neg_mem' := AnalyticAt.neg
      one_mem' := analyticAt_const
      zero_mem' := analyticAt_const }
  let H : aux_sym_5046 n R := Matrix.of fun p q => ⟨_, h p q⟩
  let e : E → R →+* ℝ := fun y => (Pi.evalRingHom (fun _ => ℝ) y).comp R.subtype
  have h1 : AnalyticAt ℝ (fun y => (k y).det) w := AnalyticAt.congr H.det.2 (Eventually.of_forall fun y => (e y).map_det H)
  refine ((h1.fun_inv h0).fun_mul (H.adjugate p q).2).congr (Eventually.of_forall fun y => ?_)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (congrFun ((e y).map_adjugate H) p) q)
end
theorem analytic_lem_3 {L : MatrixSumStruct n} {b : aux_sym_3583 n ℝ} (h : b ∈ aux_sym_3452 L y) : AnalyticAt ℝ (aux_sym_4184 L y) b := by
  have a : ∀ p q, AnalyticAt ℝ (fun x => ad L ℝ x p q) b := fun p q => analytic_lem_2 (entryLinearMap ℝ ℝ p q ∘ₗ aux_sym_5248 L ℝ) analyticAt_id
  exact analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ => (Finset.univ.analyticAt_fun_sum fun k _ =>
    (analytic_of_det_lem (k := fun x => 1 - ad L ℝ x) (fun p q => analyticAt_const.fun_sub (a p q)) (det_lem_37 h).ne_zero i k).fun_mul
      ((analyticAt_const (v := (1 : aux_sym_5046 n ℝ) k j)).fun_add (a k j))).fun_mul (analyticAt_const (v := y j))
theorem eq_of_complex_lem_187 {L : MatrixSumStruct n} (e : ad L ℂ (aux_sym_135 y) *ᵥ ξ = -I • ξ) : aux_sym_8204 L y (reLm ∘ ξ) ∧ Lie.aux_sym_6817 L y (reLm ∘ ξ) = ξ := by
  rw [complex_eq_lem_106] at e
  have a : ad L ℝ y *ᵥ (reLm ∘ ξ) = imLm ∘ ξ := (eq_of_matrix_linear_map_lem_6 reLm _ ξ).symm.trans ((congrArg (reLm ∘ ·) e).trans (funext fun i => by simp))
  have b : ad L ℝ y *ᵥ (imLm ∘ ξ) = -(reLm ∘ ξ) := (eq_of_matrix_linear_map_lem_6 imLm _ ξ).symm.trans ((congrArg (imLm ∘ ·) e).trans (funext fun i => by simp))
  exact ⟨aux_iff_lem_1984.2 (by rw [a, b]), by rw [Lie.aux_sym_6817, Lie.aux_sym_1028, a, ← eq_of_complex_lem_1115]⟩
theorem complex_eq_of_matrix_lem_42 (α : Matrix (Fin m) (Fin n) ℚ) (y : aux_sym_3583 n ℝ) : aux_sym_3042 ℂ α *ᵥ aux_sym_135 y = aux_sym_135 (aux_sym_3042 ℝ α *ᵥ y) := by
  rw [← eq_of_matrix_lem_338, ← eq_of_ring_hom_lem_161 ofRealHom]; rfl
namespace AuxStruct17
variable {L' : MatrixSumStruct m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : AuxStruct17 D L' α β) (h : AuxNs94 D y₀)
include A
theorem aux_decl_43 (y : aux_sym_3583 n ℝ) : aux_sym_3042 ℂ α *ᵥ m₀ D y = -I • aux_sym_135 (aux_sym_3042 ℝ α *ᵥ y) := by
  rw [m₀, mulVec_sub, mulVec_smul, mulVec_smul, A.aux_sym_7481, complex_eq_of_matrix_lem_42, smul_zero, sub_zero]
theorem aux_sym_7358 (e : ad D.L ℂ (m₀ D y) *ᵥ ξ = -ξ) : ad L' ℂ (aux_sym_135 (aux_sym_3042 ℝ α *ᵥ y)) *ᵥ aux_sym_3042 ℂ α *ᵥ ξ = -I • aux_sym_3042 ℂ α *ᵥ ξ := by
  have := congrArg (fun x => I • aux_sym_3042 ℂ α *ᵥ x) e
  simpa [A.aux_eq_lem_3631, A.aux_decl_43, aux_sym_8511, aux_eq_lem_14178, neg_mulVec, smul_mulVec, smul_smul, mulVec_neg, -mulVec_mulVec] using this
include h
theorem eq_zero_of_complex_lem_16 (d0 : δ ∈ G D ℂ 0) (q : aux_sym_3042 ℂ α *ᵥ δ = 0) (p : ∀ z ∈ G D ℝ 0, aux_sym_3042 ℝ α *ᵥ z = 0 → aux_sym_135 z ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ δ = 0) : δ = 0 :=
  aux_lem_11381 fun f => by
    have a : aux_sym_3042 ℝ α *ᵥ (f ∘ δ) = 0 := by
      rw [← eq_of_matrix_linear_map_lem_6, show aux_sym_267 (aux_sym_3042 ℝ α) = aux_sym_3042 ℂ α from eq_of_ring_hom_lem_161 ofRealHom α, q]; exact funext fun _ => f.map_zero
    have b : ∀ z ∈ G D ℝ 0, aux_sym_3042 ℝ α *ᵥ z = 0 → z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ (f ∘ δ) = 0 := fun z u v => by
      rw [← eq_of_matrix_linear_map_lem_6, ← f.map_zero, ← p z u v, complex_eq_lem_278]
      simp [dotProduct, aux_sym_135, aux_sym_267, ← real_smul]
    exact A.aux_sym_7755 h (mem_of_linear_map_complex_lem_5 f d0) a (b _ aux_sym_6643 A.aux_sym_7481) (b _ (mem_of_linear_map_complex_lem_5 f d0) a)
theorem aux_sym_8380 (hy : y ∈ aux_sym_7783 D y₀) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (b : reLm ∘ (aux_sym_3042 ℂ α *ᵥ ξ) ∈ aux_sym_3452 L' (aux_sym_3042 ℝ α *ᵥ y₀))
    (q : aux_sym_3042 ℝ α *ᵥ y = aux_sym_4184 L' (aux_sym_3042 ℝ α *ᵥ y₀) (reLm ∘ (aux_sym_3042 ℂ α *ᵥ ξ))) : aux_sym_1065 D (m₀ D y₀) ξ (m₀ D y) := by
  have a := complex_mem_lem_31 (aux_sym_7783.aux_lem_276 hy)
  have k := sub_mem a (add_mem (complex_mem_lem_31 h) x0)
  refine sub_eq_zero.1 (A.eq_zero_of_complex_lem_16 h (sub_mem (aux_sym_4026 a k) k) ?_ fun z z0 aux_sym_7014 => ?_)
  · have := aux_lem_750 (D := ⟨m, L', _, A.aux_sym_8060 h⟩) (A.aux_sym_8060 h) b
    rw [← q, (eq_of_complex_lem_187 (A.aux_sym_7358 e)).2, AuxStruct54.aux_sym_905] at this
    rw [mulVec_sub, A.aux_eq_lem_3631, show aux_sym_3042 ℂ α *ᵥ (m₀ D y - (m₀ D y₀ + ξ)) = -I • (aux_sym_135 (aux_sym_3042 ℝ α *ᵥ y) - (aux_sym_135 (aux_sym_3042 ℝ α *ᵥ y₀) + I • aux_sym_3042 ℂ α *ᵥ ξ)) by
      rw [mulVec_sub, mulVec_add, A.aux_decl_43, A.aux_decl_43, smul_sub, smul_add, smul_smul]; simp, A.aux_decl_43, aux_sym_8511, smul_mulVec, mulVec_smul, this,
      smul_smul (-I) I]
    simp
  · have c : ∀ a ∈ G D ℂ 0, ∀ b, aux_sym_135 z ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ ad D.L ℂ a *ᵥ b = 0 := fun a u b => by
      rw [← neg_eq_zero, ← aux_eq_lem_8861, aux_eq_lem_10312, (A.aux_sym_7989 (AuxNs378 z0)).1 (by rw [complex_eq_of_matrix_lem_42, aux_sym_7014, aux_eq_zero_lem_118]) a u]; simp
    rw [mulVec_sub, dotProduct_sub, c _ a, show m₀ D y - (m₀ D y₀ + ξ) = -I • aux_sym_135 (y - y₀) + ad D.L ℂ (m₀ D y₀) *ᵥ ξ by
      rw [e, m₀, m₀, show aux_sym_135 (y - y₀) = aux_sym_135 y - aux_sym_135 y₀ from map_sub (linearMapComplexDef_12 n) _ _]; module, mulVec_add, dotProduct_add, c _ (complex_mem_lem_31 h),
      mulVec_smul, dotProduct_smul, ← LT.A.complex_eq_lem_756, (A.aux_sym_3262 h hy).2 z z0 aux_sym_7014]
    simp
theorem aux_sym_4787 : ∃ γ : aux_sym_3583 m ℝ →ₗ[ℝ] aux_sym_3583 n ℝ, ∀ y ∈ aux_sym_7783 D y₀, y₀ + γ (aux_sym_3042 ℝ α *ᵥ y - aux_sym_3042 ℝ α *ᵥ y₀) = y := by
  let S : Submodule ℝ (aux_sym_3583 n ℝ) := G D ℝ 0 ⊓
    { carrier := {d | ∀ z ∈ G D ℝ 0, aux_sym_3042 ℝ α *ᵥ z = 0 → z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ d = 0}
      add_mem' := fun a b z u v => by rw [mulVec_add, dotProduct_add, a z u v, b z u v, add_zero]
      zero_mem' := fun _ _ _ => by simp
      smul_mem' := fun _ _ a z u v => by rw [mulVec_smul, dotProduct_smul, a z u v, smul_zero] }
  obtain ⟨γ, l⟩ := ((aux_sym_3042 ℝ α).mulVecLin ∘ₗ S.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun d q =>
    Subtype.ext (A.aux_sym_7755 h d.2.1 q (d.2.2 _ aux_sym_6643 A.aux_sym_7481) (d.2.2 _ d.2.1 q)))
  exact ⟨S.subtype ∘ₗ γ, fun y q => by
    rw [← mulVec_sub, ← eq_sub_iff_add_eq']
    exact congrArg Subtype.val (LinearMap.congr_fun l ⟨y - y₀, sub_mem (S := Submodule ℝ _) (aux_sym_7783.aux_lem_276 q).1 h.1, (A.aux_sym_3262 h q).2⟩)⟩
end AuxStruct17
def lift (D : aux_sym_2482 n) (y : aux_sym_3583 n ℝ) (ξ : aux_sym_3583 n ℂ) : aux_sym_3583 n ℂ :=
  let v := ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ aux_sym_918 D ℂ *ᵥ ξ)
  aux_sym_6220 D y v (aux_sym_3199 D ℂ *ᵥ ξ - (2 : ℂ)⁻¹ • ad D.L ℂ (aux_sym_135 v) *ᵥ aux_sym_918 D ℂ *ᵥ ξ)
theorem analytic_of_complex_lem_2 {f : aux_sym_3583 n ℂ → aux_sym_3583 n ℝ} (h : AnalyticAt ℝ f ξ) : AnalyticAt ℝ (fun x => lift D (f x) x) ξ := by
  have a : AnalyticAt ℝ (fun x => m₀ D (f x)) ξ := (analytic_of_complex_lem_10 _ (analytic_lem_2 (linearMapComplexDef_12 n) h)).fun_sub analyticAt_const
  have b := analytic_of_complex_lem_5 (aux_sym_918 D ℂ) (analyticAt_id (z := ξ))
  have c := analytic_lem_2 (linearMapComplexDef_12 n ∘ₗ ((-2 : ℝ) • reLm).compLeft _) (complex_analytic_lem_68 (D := D) a b)
  have d := (a.fun_add (complex_analytic_lem_68 (D := D) c a)).fun_add (analytic_of_complex_lem_10 2⁻¹ (complex_analytic_lem_68 (D := D) c (complex_analytic_lem_68 (D := D) c a)))
  simp only [lift, complex_eq_lem_252, e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact d.fun_add (complex_analytic_lem_68 ((analytic_of_complex_lem_5 _ analyticAt_id).fun_sub (analytic_of_complex_lem_10 _ (complex_analytic_lem_68 c b))) d)
theorem aux_sym_216 : auxDef_11668 := fun n D y₀ h => by
  obtain ⟨m, L', α, β, A⟩ := aux_decl_76 D
  obtain ⟨γ, g⟩ := A.aux_sym_4787 h
  obtain ⟨χ, p⟩ := h.2.2.1
  replace p : aux_sym_7951 D y₀ χ := fun v q => (p v q).2
  have P := A.aux_sym_8060 h
  let b : aux_sym_3583 n ℂ →ₗ[ℝ] aux_sym_3583 m ℝ := reLm.compLeft _ ∘ₗ (aux_sym_3042 ℂ α).mulVecLin.restrictScalars ℝ
  have aux_sym_3389 : ∀ ξ, reLm ∘ (aux_sym_3042 ℂ α *ᵥ AuxNs49 D ℂ *ᵥ ξ) = b ξ := fun ξ => by rw [mulVec_mulVec, A.aux_eq_lem_9396]; rfl
  have k : ∀ ξ, b ξ ∈ aux_sym_3452 L' (aux_sym_3042 ℝ α *ᵥ y₀) → ∃ y ∈ aux_sym_7783 D y₀, aux_sym_3042 ℝ α *ᵥ y = aux_sym_4184 L' (aux_sym_3042 ℝ α *ᵥ y₀) (b ξ) := fun ξ q =>
    (A.aux_lem_472 h).surjOn ((aux_lem_2630 P).1.ge ⟨_, q, rfl⟩)
  have aux_sym_6589 : ∀ y ∈ aux_sym_7783 D y₀, ∀ ξ, _ ∈ G D ℝ 1 := fun y q ξ => mem_of_linear_map_complex_lem_5 ((-2 : ℝ) • reLm) (aux_sym_4026 (complex_mem_lem_31 (aux_sym_7783.aux_lem_276 q)) (aux_sym_341 ξ))
  have hs := fun y q ξ => sub_mem (aux_sym_1112 ξ) (Submodule.smul_mem _ (2 : ℂ)⁻¹ (aux_sym_2047 (AuxNs378 (aux_sym_6589 y q ξ)) (aux_sym_341 ξ)))
  refine ⟨{ξ | ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ} ∩ b ⁻¹' aux_sym_3452 L' (aux_sym_3042 ℝ α *ᵥ y₀),
    fun ξ => lift D (y₀ + γ (aux_sym_4184 L' (aux_sym_3042 ℝ α *ᵥ y₀) (b ξ) - aux_sym_3042 ℝ α *ᵥ y₀)) ξ, Convex.inter (fun u a v c s t _ _ _ => ?_)
    (convex_lem_10.linear_preimage b), ⟨by simp, by simpa using (aux_lem_11511 P).1⟩, ?_, fun ξ q => ⟨q.1, ?_, analytic_of_complex_lem_2 (analyticAt_const.fun_add
      (analytic_lem_2 γ (((analytic_lem_3 q.2).comp (analytic_lem_2 b analyticAt_id)).fun_sub analyticAt_const))), ?_⟩, subset_antisymm ?_ ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_smul, mulVec_smul, a, c, smul_neg, smul_neg, neg_add]
  · simp only [map_zero, ← (aux_lem_11511 P).2, sub_self, add_zero, lift, mulVec_zero, smul_zero]
    rw [show _ ∘ (0 : aux_sym_3583 n ℂ) = 0 from funext fun _ => map_zero _, eq_of_complex_lem_99 h (zero_mem _), add_zero]
  · filter_upwards [b.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds (nhds_mem_lem_5 (D := ⟨m, L', _, P⟩) P q.2)]
      with ζ a e using ⟨e, a (eq_of_complex_lem_187 (A.aux_sym_7358 e)).1⟩
  · obtain ⟨y, a, e⟩ := k ξ q.2
    obtain ⟨e0, e1⟩ := aux_sym_8100 (complex_mem_lem_31 h) q.1
    have t := A.aux_sym_8380 h a (aux_lem_419 ξ) e0 (aux_sym_3389 ξ ▸ q.2) (aux_sym_3389 ξ ▸ e)
    have := aux_sym_1183 h (aux_sym_7783.aux_lem_276 a) (aux_lem_419 ξ) e0 t (aux_sym_6589 y a ξ) (hs y a ξ) (complex_aux_4 h (aux_sym_7783.aux_lem_276 a) (aux_lem_419 ξ) e0 t p ((A.aux_sym_3262 h a).1 χ p) (aux_sym_341 ξ) e1)
    rw [sub_add_cancel, aux_decl_456] at this
    simp only [← e, g y a]
    exact this
  · rintro _ ⟨ξ, q, rfl⟩
    obtain ⟨y, a, e⟩ := k ξ q.2
    exact ⟨y, a, _, aux_sym_6589 y a ξ, _, hs y a ξ, by simp only [← e, g y a]; rfl⟩
  rintro _ ⟨y, a, v, c, s, d, rfl⟩
  obtain ⟨u, u1, aux_sym_8753⟩ := (aux_lem_2630 P).1.le (A.aux_lem_221 h a)
  obtain ⟨ξ, x0, e, f⟩ : ∃ ξ ∈ G D ℂ 0, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ reLm ∘ (aux_sym_3042 ℂ α *ᵥ ξ) = u := by
    have z := aux_eq_lem_15311 (D := ⟨m, L', _, P⟩) u1.1
    have i := A.aux_mem_lem_1226 (Lie.aux_sym_6817 L' (aux_sym_3042 ℝ α *ᵥ y₀) u)
    refine ⟨complexDef_523 (ad D.L ℂ (m₀ D y₀)) *ᵥ aux_sym_3042 ℂ β *ᵥ Lie.aux_sym_6817 L' (aux_sym_3042 ℝ α *ᵥ y₀) u, ?_, by rw [mulVec_mulVec, aux_eq_lem_2701 (complex_eq_lem_536 h), neg_mulVec],
      .trans (congrArg (reLm ∘ ·) (?_ : _ = Lie.aux_sym_6817 L' (aux_sym_3042 ℝ α *ᵥ y₀) u)) (aux_eq_lem_8471 (D := ⟨m, L', _, P⟩) (aux_sym_3042 ℝ α *ᵥ y₀) u)⟩
    · rw [complexDef_523, smul_mulVec, sub_mulVec, ← mulVec_mulVec]
      exact Submodule.smul_mem _ _ (sub_mem (aux_sym_4026 (complex_mem_lem_31 h) (aux_sym_4026 (complex_mem_lem_31 h) i)) (aux_sym_4026 (complex_mem_lem_31 h) i))
    · simp only [AuxStruct54.aux_sym_905] at z
      simp only [complexDef_523, smul_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, A.aux_eq_lem_3631, A.aux_decl_43, A.aux_eq_lem_11462, aux_sym_8511, z]
      match_scalars; ring_nf; simp; norm_num
  obtain ⟨t1, t2, aux_sym_9222⟩ := AuxNs475 h (aux_sym_7783.aux_lem_276 a) x0 e (A.aux_sym_8380 h a x0 e (f ▸ u1) (f ▸ aux_sym_8753.symm)) (AuxNs378 c)
  have aux_sym_8421 := add_mem d (Submodule.smul_mem _ (2 : ℂ)⁻¹ (aux_sym_2047 (AuxNs378 c) t1))
  obtain ⟨p0, p1, p2⟩ := aux_lem_361 x0 t1 aux_sym_8421
  have aux_sym_9739 := (aux_sym_3389 _).symm.trans ((congrArg (fun x => reLm ∘ (aux_sym_3042 ℂ α *ᵥ x)) p0).trans f)
  refine ⟨_, ⟨?_, (congrArg (· ∈ _) aux_sym_9739).mpr u1⟩, ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_add _ ξ, e, t2, aux_decl_363 h aux_sym_8421]; abel
  · simp only [aux_sym_9739, aux_sym_8753, g y a, lift, p1, p2, aux_sym_9222, aux_sym_1548 (aux_sym_7783.aux_lem_276 a) c, add_sub_cancel_right]
end AuxNs1671.S
