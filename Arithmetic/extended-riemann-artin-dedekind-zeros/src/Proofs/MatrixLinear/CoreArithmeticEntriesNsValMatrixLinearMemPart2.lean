module
public import Proofs.CoreArithmetic.CoreArithmeticEntriesNsMatrixLinearEqPart2

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem matrix_linear_mem_of_submodule_lem_130 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ CoreArithmeticNs16 s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ cont_eventually_lem_24 s S := Submodule.subset_span ⟨r, x, core_arithmetic_iff_lem_306.1 hr, hx, rfl⟩

theorem matrix_linear_mem_of_submodule_lem_148 {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ CoreArithmeticNs16 s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ cont_eventually_lem_24 s S) : f w ∈ N :=
  Submodule.span_induction (fun w hw => by obtain ⟨r, x, hr, hx, rfl⟩ := hw; exact h r (core_arithmetic_iff_lem_306.2 hr) x hx)
    (by simp) (fun _ _ _ _ h₁ h₂ => by simpa using N.add_mem h₁ h₂)
    (fun a _ _ h₁ => by rw [LinearMap.map_smul_of_tower]; exact N.smul_mem a h₁) hw

theorem matrix_linear_mem_of_submodule_lem_194 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ CoreArithmeticNs16 s) {w}
    (hw : w ∈ cont_eventually_lem_24 s S) : r • w ∈ cont_eventually_lem_24 s S :=
  matrix_linear_mem_of_submodule_lem_148 (r • LinearMap.id) (cont_eventually_lem_24 s S) (fun r' hr' x hx => by
    simpa [TensorProduct.smul_tmul'] using matrix_linear_mem_of_submodule_lem_130 (mul_mem hr hr') hx) hw

theorem matrix_linear_mem_of_submodule_lem_50 {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ cont_eventually_lem_24 s S) : f.baseChange (RatFunc K) w ∈ cont_eventually_lem_24 s S' :=
  matrix_linear_mem_of_submodule_lem_148 _ _ (fun r hr x hx => by
    simpa [LinearMap.baseChange_tmul] using matrix_linear_mem_of_submodule_lem_130 hr (hf x hx)) hw

def co (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem submodule_mem_lem_410 (φ : Module.Dual K W) (r : RatFunc K) (x : W) : co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, LinearMap.liftBaseChange_tmul, Algebra.smul_def, mul_comm]
theorem matrix_linear_mem_of_submodule_matrix_lem_6 {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ cont_eventually_lem_24 s S) :
    co φ w ∈ CoreArithmeticNs16 s :=
  matrix_linear_mem_of_submodule_lem_148 (co φ) (Subalgebra.toSubmodule (CoreArithmeticNs16 s)) (fun r hr x _ => by
    rw [submodule_mem_lem_410]; exact Subalgebra.smul_mem _ hr _) hw
theorem sum_eq_lem_472 {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    co φ (∑ j, matrix_linear_eq_of_mvpoly_poly_lem_274 (f j) ⊗ₜ x j) = matrix_linear_eq_of_mvpoly_poly_lem_274 (∑ j, φ (x j) • f j) := by
  simp only [map_sum, submodule_mem_lem_410]
  exact Finset.sum_congr rfl fun j _ => by simp [Algebra.smul_def, RatFunc.algebraMap_C]

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem matrix_linear_eq_lem_3994 (c : K) : MatrixLinearNs1646 c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
theorem matrix_linear_eq_lem_4362 (h : MatrixLinearNs1646 c w x) (h' : MatrixLinearNs1646 c w' x') : MatrixLinearNs1646 c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [TensorProduct.tmul_add, smul_add]; abel⟩
theorem sum_mem_lem_466 {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, MatrixLinearNs1646 c (w j) (x j)) : MatrixLinearNs1646 c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_lem_3994 c
  | insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using matrix_linear_eq_lem_4362 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem submodule_mem_lem_264 (h : MatrixLinearNs1646 c w x) : w ∈ cont_eventually_lem_24 (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (matrix_linear_mem_of_submodule_lem_130 (one_mem _) Submodule.mem_top) (matrix_linear_mem_of_submodule_lem_194 (core_arithmetic_ne_zero_lem_488 c c) hu)
theorem matrix_linear_eq_lem_13282 (c : K) (p : K[X]) (x : W) : MatrixLinearNs1646 c (matrix_linear_eq_of_mvpoly_poly_lem_274 p ⊗ₜ[K] x) (p.eval c • x) := by
  refine ⟨matrix_linear_eq_of_mvpoly_poly_lem_274 (p /ₘ (X - C c)) ⊗ₜ x, matrix_linear_mem_of_submodule_lem_130 (core_arithmetic_mem_lem_1258 c _) Submodule.mem_top, ?_⟩
  conv_lhs => rw [← modByMonic_add_div p (X - C c), modByMonic_X_sub_C_eq_C_eval]
  rw [map_add, map_mul, core_arithmetic_ne_zero_lem_144, add_tmul, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  simp [RatFunc.algebraMap_C]
theorem matrix_linear_eq_of_submodule_lem_116 (hw : w ∈ cont_eventually_lem_24 (c : OnePoint K) (⊤ : Submodule K W)) : MatrixLinearNs1646 c (threeSiteGhzOrWittVar c • w) 0 :=
    ⟨w, hw, by simp⟩
theorem matrix_linear_eq_lem_2656 (p : K[X]) (h : MatrixLinearNs1646 c w x) : MatrixLinearNs1646 c (matrix_linear_eq_of_mvpoly_poly_lem_274 p • w) (p.eval c • x) := by
  obtain ⟨u, hu, rfl⟩ := h
  have h₁ := matrix_linear_eq_lem_4362 (matrix_linear_eq_lem_13282 c p x) (matrix_linear_eq_of_submodule_lem_116 (matrix_linear_mem_of_submodule_lem_194 (core_arithmetic_mem_lem_1258 c p) hu))
  rw [add_zero] at h₁
  rwa [smul_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_comm]
theorem matrix_linear_eq_lem_3204 (f : Module.End K W) (h : MatrixLinearNs1646 c w x) : MatrixLinearNs1646 c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨f.baseChange (RatFunc K) u, matrix_linear_mem_of_submodule_lem_50 f (fun _ _ => Submodule.mem_top) hu,
    by simp [LinearMap.baseChange_tmul]⟩
end Val

def MatrixLinearNs596 (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ CoreArithmeticNs16 (c : OnePoint K), ∃ x ∈ z a, w = threeSiteGhzOrWittVar c ^ (-a) • r ⊗ₜ x}

section MatrixLinearNs596
variable {c : K} {z z' : ℤ → Submodule K W}
theorem matrix_linear_mem_lem_784 (a : ℤ) {r : RatFunc K} (hr : r ∈ CoreArithmeticNs16 (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    threeSiteGhzOrWittVar c ^ (-a) • r ⊗ₜ x ∈ MatrixLinearNs596 c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem submodule_mem_lem_44 (a : ℤ) {u} (hu : u ∈ cont_eventually_lem_24 (c : OnePoint K) (z a)) : threeSiteGhzOrWittVar c ^ (-a) • u ∈ MatrixLinearNs596 c z :=
  matrix_linear_mem_of_submodule_lem_148 (threeSiteGhzOrWittVar c ^ (-a) • LinearMap.id) (MatrixLinearNs596 c z) (fun r hr x hx => by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using matrix_linear_mem_lem_784 a hr hx) hu
theorem matrix_linear_mem_of_submodule_lem_214 {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ CoreArithmeticNs16 (c : OnePoint K), ∀ x ∈ z a, threeSiteGhzOrWittVar c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ MatrixLinearNs596 c z) :
    f w ∈ N :=
  Submodule.span_induction (fun w hw => by obtain ⟨a, r, hr, x, hx, rfl⟩ := hw; rw [map_smul]; exact h a r hr x hx)
    (by simp) (fun _ _ _ _ h₁ h₂ => by simpa using N.add_mem h₁ h₂)
    (fun a _ _ h₁ => by rw [LinearMap.map_smul_of_tower]; exact N.smul_mem a h₁) hw
theorem matrix_linear_mem_lem_1328 (f : Module.End K W) (hf : ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw : w ∈ MatrixLinearNs596 c z) :
    f.baseChange (RatFunc K) w ∈ MatrixLinearNs596 c z' :=
  matrix_linear_mem_of_submodule_lem_214 _ _ (fun a r hr x hx => by
    simpa [LinearMap.baseChange_tmul] using matrix_linear_mem_lem_784 a hr (hf a x hx)) hw
theorem submodule_mem_lem_258 {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ MatrixLinearNs596 c z) :
    threeSiteGhzOrWittVar c ^ R • w ∈ cont_eventually_lem_24 (c : OnePoint K) (⊤ : Submodule K W) :=
  matrix_linear_mem_of_submodule_lem_214 (threeSiteGhzOrWittVar c ^ R • LinearMap.id) (cont_eventually_lem_24 (c : OnePoint K) ⊤) (fun a r hr x hx => by
    rcases le_or_gt a R with ha | ha
    · rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (core_arithmetic_ne_zero_lem_172 c)]
      exact matrix_linear_mem_of_submodule_lem_194 (core_arithmetic_mem_lem_42 c (by omega)) (matrix_linear_mem_of_submodule_lem_130 hr Submodule.mem_top)
    · rw [hz a ha, Submodule.mem_bot] at hx
      simp [hx]) hw
theorem matrix_linear_mem_lem_1894 (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ MatrixLinearNs596 c z) : threeSiteGhzOrWittVar c ^ (a - 1) * co φ w ∈ CoreArithmeticNs16 (c : OnePoint K) :=
  matrix_linear_mem_of_submodule_lem_214 (threeSiteGhzOrWittVar c ^ (a - 1) • co φ) (Subalgebra.toSubmodule (CoreArithmeticNs16 (c : OnePoint K))) (fun b r hr x hx => by
    rw [LinearMap.smul_apply, submodule_mem_lem_410, smul_smul, Subalgebra.mem_toSubmodule, smul_eq_mul]
    rcases le_or_gt a b with hb | hb
    · simp [hφ x (anti hb hx)]
    · rw [← zpow_add₀ (core_arithmetic_ne_zero_lem_172 c)]
      exact mul_mem (core_arithmetic_mem_lem_42 c (by omega)) (Subalgebra.smul_mem _ hr _)) hw
end MatrixLinearNs596

structure CoreArithmeticStepNs2 {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ MatrixLinearNs596 (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ cont_eventually_lem_24 (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ cont_eventually_lem_24 OnePoint.infty (⊤ : Submodule K W)

namespace CoreArithmeticStepNs2
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem norm_sum_le_lem (h : CoreArithmeticStepNs2 b z c w) (hc : c' ≤ c) : CoreArithmeticStepNs2 b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have h₁ := matrix_linear_mem_of_submodule_lem_194 (core_arithmetic_mem_lem_1054 (K := K) (a := c' - c) (by omega)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at h₁
theorem injDef (h : CoreArithmeticStepNs2 b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    CoreArithmeticStepNs2 b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => matrix_linear_mem_lem_1328 f (hf v) (h.node v),
    fun s hs => matrix_linear_mem_of_submodule_lem_50 f (fun _ _ => Submodule.mem_top) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact matrix_linear_mem_of_submodule_lem_50 f (fun _ _ => Submodule.mem_top) h.infty
end CoreArithmeticStepNs2
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | CoreArithmeticStepNs2 b z c w}

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
