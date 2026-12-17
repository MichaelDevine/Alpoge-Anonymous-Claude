import Proofs.MvPolynomial.MvpolyMatrixDet30

set_option autoImplicit false
noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
namespace AuxNs1065
variable {n N d : ℕ} {J : Type} {G₀ G : J → aux_sym_7951 N} {g g' : aux_sym_5046 N} {x : E N}
theorem aux_sym_4052 (h : x ≠ 0) : aux_sym_6129 x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem aux_sym_9551 (x : E N) : aux_sym_3763 x = (aux_sym_6129 x x)⁻¹ • vecMulVec x (star x) := Matrix.ext fun i j => by simp [aux_sym_3763, vecMulVec_apply, div_eq_inv_mul]
theorem aux_sym_47 (h : x ≠ 0) (h' : g *ᵥ x ≠ 0) : (g * aux_sym_3763 x * gᴴ).trace ≠ 0 ∧ (g * aux_sym_3763 x * gᴴ).trace⁻¹ • (g * aux_sym_3763 x * gᴴ) = aux_sym_3763 (g *ᵥ x) := by
  rw [aux_sym_9551 x, aux_sym_9551, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_smul, trace_vecMulVec, dotProduct_comm, smul_smul, smul_eq_mul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (inv_ne_zero (aux_sym_4052 h)), one_mul]
  exact ⟨mul_ne_zero (inv_ne_zero (aux_sym_4052 h)) (aux_sym_4052 h'), rfl⟩
theorem nz (e : ∀ x, g' *ᵥ g *ᵥ x = x) (h : x ≠ 0) : g *ᵥ x ≠ 0 := fun z => h (by rw [← e x, z, mulVec_zero])
theorem aux_decl_78 {M₀ M : Type} [TopologicalSpace M₀] [TopologicalSpace M] {ε₀ : M₀ → aux_sym_5046 N} {ε : M → aux_sym_5046 N} (h₀ : auxDef_11902 G₀ ε₀) (h : auxDef_11902 G ε) (e : ∀ x, g' *ᵥ g *ᵥ x = x)
    (c : ∀ x ∈ aux_decl_194 G₀, g *ᵥ x ∈ aux_decl_194 G) : ∃ φ : M₀ → M, Continuous φ ∧ ∀ m, ∀ x ≠ 0, aux_sym_3763 x = ε₀ m → aux_sym_3763 (g *ᵥ x) = ε (φ m) := by
  choose x m p using fun m => h₀.2.le ⟨m, rfl⟩
  choose φ q using fun i => h.2.ge ⟨_, c _ (m i), rfl⟩
  have a := fun i => aux_sym_47 (m i).1 (nz e (m i).1)
  simp only [p, ← q] at a
  have k : Continuous fun i => g * ε₀ i * gᴴ := (continuous_const.matrix_mul h₀.1.continuous).matrix_mul continuous_const
  exact ⟨φ, h.1.continuous_iff.2 (((k.matrix_trace.inv₀ fun i => (a i).1).smul k).congr fun i => (a i).2), fun i y o w => by rw [← (aux_sym_47 o (nz e o)).2, w, (a i).2]⟩
theorem aux_sym_7531 {p : E n → E N} {y : E n} (h : auxDef_8270 p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by simp [z])).1
theorem aux_sym_8220 (e : ∀ x, g' *ᵥ g *ᵥ x = x) {p : E n → E N} {y : E n} (h : auxDef_8270 p y) : auxDef_8270 (fun y => g *ᵥ p y) y := by
  let L := LinearMap.toContinuousLinearMap g.mulVecLin
  refine ⟨(L.analyticAt _).comp h.1, fun a w z => h.2 a w (not_not.1 fun o => nz e o ?_)⟩
  rw [show fderiv ℂ (fun y => g *ᵥ p y) y = _ from (L.hasFDerivAt.comp y h.1.differentiableAt.hasFDerivAt).fderiv] at z
  rw [mulVec_add, mulVec_smul]
  exact z
theorem up (t : complexAnalyticEventuallyDef_16) {Z : AuxNs6851 n} {ε : Z.M → aux_sym_5046 N} (h : AuxNs244 d G Z ε) (c : AuxStruct121 n Z.M) (p : E n → E N) (x : Z.M) : aux_sym_5591 G ε c p x ↔ eventuallyNhdsDef_5 ε c p x :=
  ⟨fun a => ((t n N d J _ G ε c c p p x).1 a).1, fun a => ((h.aux_sym_5811 _).1 (Z.aux_sym_5811 x) x (mem_chart_source _ x)).elim fun p' b =>
    ((t n N d J _ G ε c _ p p' x).2 a ((t n N d J _ G ε _ c p' p x).1 b).1).1 h.form b⟩
end AuxNs1065
open AuxNs1065
theorem aux_lem_15103 : complexAnalyticEventuallyDef_16 → auxDef_10248 → detDef_2 := fun t cl n N d J G₀ G Z₀ Z ε₀ ε g h₀ h dg c => by
  have e : ∀ x, g⁻¹ *ᵥ g *ᵥ x = x := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ dg.isUnit, one_mulVec]
  have e' : ∀ x, g *ᵥ g⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ dg.isUnit, one_mulVec]
  obtain ⟨φ, a, b⟩ := aux_decl_78 h₀.lines h.lines e fun x => (c x).1
  obtain ⟨ψ, a', b'⟩ := aux_decl_78 h.lines h₀.lines e' fun x m => (c _).2 ((e' x).symm ▸ m)
  let Φ : Z₀.M ≃ₜ Z.M := ⟨⟨φ, ψ, fun m => (h₀.lines.2.le ⟨m, rfl⟩).elim fun x w => h₀.lines.1.injective (by rw [← b' _ _ (nz e w.1.1) (b m x w.1.1 w.2), e, w.2]),
    fun m => (h.lines.2.le ⟨m, rfl⟩).elim fun x w => h.lines.1.injective (by rw [← b _ _ (nz e' w.1.1) (b' m x w.1.1 w.2), e', w.2])⟩, a, a'⟩
  have k : ∀ (c : AuxStruct121 n Z.M) p x, aux_sym_5591 G₀ ε₀ (aux_decl_16 Φ c) p x ↔ aux_sym_5591 G ε c (fun y => g *ᵥ p y) (Φ x) := fun c p x => by
    rw [up t h₀, up t h]
    refine ⟨fun w => ⟨w.1.2, w.2.mono fun y u => ⟨aux_sym_8220 e u.1, (b _ _ (aux_sym_7531 u.1) u.2).trans (congrArg ε (Φ.apply_symm_apply _))⟩⟩, fun w => ⟨⟨trivial, w.1⟩, w.2.mono fun y u => ?_⟩⟩
    have := And.intro (aux_sym_8220 e' u.1) (b' _ _ (aux_sym_7531 u.1) u.2)
    simp only [e] at this
    exact this
  have l : ∀ c : AuxStruct121 n Z.M, complexDerivDef_28 c ↔ complexDerivDef_28 (aux_decl_16 Φ c) := fun c => by
    rw [h.aux_sym_5811, h₀.aux_sym_5811]
    refine ⟨fun w x m => (w _ m.2).elim fun p u => ⟨fun y => g⁻¹ *ᵥ p y, (k c _ x).2 (by simp only [e']; exact u)⟩, fun w x m => ?_⟩
    obtain ⟨x, rfl⟩ := Φ.surjective x
    exact (w x ⟨trivial, m⟩).elim fun p u => ⟨_, (k c p x).1 u⟩
  refine ⟨Φ, fun z => (l _).1 (Z.aux_sym_5811 z), cl n N d J G₀ G Z₀ Z ε₀ ε Φ g h₀ h fun x => ?_, fun c => ⟨l c, k c⟩⟩
  have m := mem_chart_source (E n) (Φ x)
  have o := (l _).1 (Z.aux_sym_5811 (Φ x))
  obtain ⟨p, u⟩ := (h₀.aux_sym_5811 _).1 o x ⟨trivial, m⟩
  refine ⟨_, _, p, _, o, Z.aux_sym_5811 _, u, (k _ p x).1 u, aux_sym_4052 (nz e (aux_sym_7531 u.2.self_of_nhds.1)),
    (eventually_eventually_nhds.2 ((chartAt (E n) (Φ x)).eventually_right_inverse' m)).mono fun y w => contDiffAt_id.congr_of_eventuallyEq (w.mono fun z w => ?_)⟩
  exact (congrArg _ (Φ.apply_symm_apply _)).trans w
end aux_sym_7646.aux_sym_8701
