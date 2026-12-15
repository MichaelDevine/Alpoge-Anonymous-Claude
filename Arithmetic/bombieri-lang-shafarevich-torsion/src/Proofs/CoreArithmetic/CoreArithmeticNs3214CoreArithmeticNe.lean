import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126

set_option autoImplicit false
noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace CoreArithmeticNs560
variable {n N d : ℕ} {J : Type} {G₀ G : J → MatrixLinearNs2040 N} {g g' : CoreArithmeticNs1920 N} {x : E N}
theorem core_arithmetic_ne_zero_lem_282 (h : x ≠ 0) : tensorLiouvilleDef_126 x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem combinatorics_graph_eq_lem_5482 (x : E N) : matrix_linear_iff_of_submodule_lem_24 x = (tensorLiouvilleDef_126 x x)⁻¹ • vecMulVec x (star x) := Matrix.ext fun i j => by simp [matrix_linear_iff_of_submodule_lem_24, vecMulVec_apply, div_eq_inv_mul]
theorem arithmeticAction (h : x ≠ 0) (h' : g *ᵥ x ≠ 0) : (g * matrix_linear_iff_of_submodule_lem_24 x * gᴴ).trace ≠ 0 ∧ (g * matrix_linear_iff_of_submodule_lem_24 x * gᴴ).trace⁻¹ • (g * matrix_linear_iff_of_submodule_lem_24 x * gᴴ) = matrix_linear_iff_of_submodule_lem_24 (g *ᵥ x) := by
  rw [combinatorics_graph_eq_lem_5482 x, combinatorics_graph_eq_lem_5482, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_smul, trace_vecMulVec, dotProduct_comm, smul_smul, smul_eq_mul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (inv_ne_zero (core_arithmetic_ne_zero_lem_282 h)), one_mul]
  exact ⟨mul_ne_zero (inv_ne_zero (core_arithmetic_ne_zero_lem_282 h)) (core_arithmetic_ne_zero_lem_282 h'), rfl⟩
theorem nz (e : ∀ x, g' *ᵥ g *ᵥ x = x) (h : x ≠ 0) : g *ᵥ x ≠ 0 := fun z => h (by rw [← e x, z, mulVec_zero])
theorem witt_subspace_eq_lem_6 {M₀ M : Type} [TopologicalSpace M₀] [TopologicalSpace M] {ε₀ : M₀ → CoreArithmeticNs1920 N} {ε : M → CoreArithmeticNs1920 N} (h₀ : IsTensorLiouvilleEqPred68 G₀ ε₀) (h : IsTensorLiouvilleEqPred68 G ε) (e : ∀ x, g' *ᵥ g *ᵥ x = x)
    (c : ∀ x ∈ cone_2 G₀, g *ᵥ x ∈ cone_2 G) : ∃ φ : M₀ → M, Continuous φ ∧ ∀ m, ∀ x ≠ 0, matrix_linear_iff_of_submodule_lem_24 x = ε₀ m → matrix_linear_iff_of_submodule_lem_24 (g *ᵥ x) = ε (φ m) := by
  choose x m p using fun m => h₀.2.le ⟨m, rfl⟩
  choose φ q using fun i => h.2.ge ⟨_, c _ (m i), rfl⟩
  have a := fun i => arithmeticAction (m i).1 (nz e (m i).1)
  simp only [p, ← q] at a
  have k : Continuous fun i => g * ε₀ i * gᴴ := (continuous_const.matrix_mul h₀.1.continuous).matrix_mul continuous_const
  exact ⟨φ, h.1.continuous_iff.2 (((k.matrix_trace.inv₀ fun i => (a i).1).smul k).congr fun i => (a i).2), fun i y o w => by rw [← (arithmeticAction o (nz e o)).2, w, (a i).2]⟩
theorem core_arithmetic_ne_zero_lem_536 {p : E n → E N} {y : E n} (h : IsDerivEqZeroPred8 p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by simp [z])).1
theorem core_arithmetic_eq_lem_19028 (e : ∀ x, g' *ᵥ g *ᵥ x = x) {p : E n → E N} {y : E n} (h : IsDerivEqZeroPred8 p y) : IsDerivEqZeroPred8 (fun y => g *ᵥ p y) y := by
  let L := LinearMap.toContinuousLinearMap g.mulVecLin
  refine ⟨(L.analyticAt _).comp h.1, fun a w z => h.2 a w (not_not.1 fun o => nz e o ?_)⟩
  rw [show fderiv ℂ (fun y => g *ᵥ p y) y = _ from (L.hasFDerivAt.comp y h.1.differentiableAt.hasFDerivAt).fderiv] at z
  rw [mulVec_add, mulVec_smul]
  exact z
theorem up (t : IsTensorLiouvilleEventuallyPred8) {Z : MatrixLinearNs2890 n} {ε : Z.M → CoreArithmeticNs1920 N} (h : MatrixLinearNs80 d G Z ε) (c : ComplexAnalyticNs64 n Z.M) (p : E n → E N) (x : Z.M) : ConvexMeasureNs1122 G ε c p x ↔ IsTensorLiouvilleEventuallyPred4 ε c p x :=
  ⟨fun a => ((t n N d J _ G ε c c p p x).1 a).1, fun a => ((h.artin_galois_prop_lem_1672 _).1 (Z.artin_galois_prop_lem_1672 x) x (mem_chart_source _ x)).elim fun p' b =>
    ((t n N d J _ G ε c _ p p' x).2 a ((t n N d J _ G ε _ c p' p x).1 b).1).1 h.form b⟩
end CoreArithmeticNs560
open CoreArithmeticNs560
theorem core_arithmetic_eq_lem_11678 : IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleEventuallyPred6 → IsDetIffPred := fun t cl n N d J G₀ G Z₀ Z ε₀ ε g h₀ h dg c => by
  have e : ∀ x, g⁻¹ *ᵥ g *ᵥ x = x := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ dg.isUnit, one_mulVec]
  have e' : ∀ x, g *ᵥ g⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ dg.isUnit, one_mulVec]
  obtain ⟨φ, a, b⟩ := witt_subspace_eq_lem_6 h₀.lines h.lines e fun x => (c x).1
  obtain ⟨ψ, a', b'⟩ := witt_subspace_eq_lem_6 h.lines h₀.lines e' fun x m => (c _).2 ((e' x).symm ▸ m)
  let Φ : Z₀.M ≃ₜ Z.M := ⟨⟨φ, ψ, fun m => (h₀.lines.2.le ⟨m, rfl⟩).elim fun x w => h₀.lines.1.injective (by rw [← b' _ _ (nz e w.1.1) (b m x w.1.1 w.2), e, w.2]),
    fun m => (h.lines.2.le ⟨m, rfl⟩).elim fun x w => h.lines.1.injective (by rw [← b _ _ (nz e' w.1.1) (b' m x w.1.1 w.2), e', w.2])⟩, a, a'⟩
  have k : ∀ (c : ComplexAnalyticNs64 n Z.M) p x, ConvexMeasureNs1122 G₀ ε₀ (abs_le_of_sum_lem Φ c) p x ↔ ConvexMeasureNs1122 G ε c (fun y => g *ᵥ p y) (Φ x) := fun c p x => by
    rw [up t h₀, up t h]
    refine ⟨fun w => ⟨w.1.2, w.2.mono fun y u => ⟨core_arithmetic_eq_lem_19028 e u.1, (b _ _ (core_arithmetic_ne_zero_lem_536 u.1) u.2).trans (congrArg ε (Φ.apply_symm_apply _))⟩⟩, fun w => ⟨⟨trivial, w.1⟩, w.2.mono fun y u => ?_⟩⟩
    have := And.intro (core_arithmetic_eq_lem_19028 e' u.1) (b' _ _ (core_arithmetic_ne_zero_lem_536 u.1) u.2)
    simp only [e] at this
    exact this
  have l : ∀ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c ↔ IsDiffMemPred (abs_le_of_sum_lem Φ c) := fun c => by
    rw [h.artin_galois_prop_lem_1672, h₀.artin_galois_prop_lem_1672]
    refine ⟨fun w x m => (w _ m.2).elim fun p u => ⟨fun y => g⁻¹ *ᵥ p y, (k c _ x).2 (by simp only [e']; exact u)⟩, fun w x m => ?_⟩
    obtain ⟨x, rfl⟩ := Φ.surjective x
    exact (w x ⟨trivial, m⟩).elim fun p u => ⟨_, (k c p x).1 u⟩
  refine ⟨Φ, fun z => (l _).1 (Z.artin_galois_prop_lem_1672 z), cl n N d J G₀ G Z₀ Z ε₀ ε Φ g h₀ h fun x => ?_, fun c => ⟨l c, k c⟩⟩
  have m := mem_chart_source (E n) (Φ x)
  have o := (l _).1 (Z.artin_galois_prop_lem_1672 (Φ x))
  obtain ⟨p, u⟩ := (h₀.artin_galois_prop_lem_1672 _).1 o x ⟨trivial, m⟩
  refine ⟨_, _, p, _, o, Z.artin_galois_prop_lem_1672 _, u, (k _ p x).1 u, core_arithmetic_ne_zero_lem_282 (nz e (core_arithmetic_ne_zero_lem_536 u.2.self_of_nhds.1)),
    (eventually_eventually_nhds.2 ((chartAt (E n) (Φ x)).eventually_right_inverse' m)).mono fun y w => contDiffAt_id.congr_of_eventuallyEq (w.mono fun z w => ?_)⟩
  exact (congrArg _ (Φ.apply_symm_apply _)).trans w
end ProjectiveVarieties.CoreArithmeticNs3214
