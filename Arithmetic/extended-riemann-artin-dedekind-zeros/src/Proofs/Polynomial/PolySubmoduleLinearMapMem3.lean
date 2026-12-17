module
public import Proofs.Polynomial.PolyRingHomAlgHom19

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem mem_of_submodule_lem_70 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ AuxStruct4 s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ aux_decl_951 s S := Submodule.subset_span ⟨r, x, aux_lem_8092.1 hr, hx, rfl⟩

theorem mem_of_submodule_linear_map_lem_12 {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ AuxStruct4 s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ aux_decl_951 s S) : f w ∈ N :=
  Submodule.span_induction (fun w hw => by obtain ⟨r, x, hr, hx, rfl⟩ := hw; exact h r (aux_lem_8092.2 hr) x hx)
    (by simp) (fun _ _ _ _ h₁ h₂ => by simpa using N.add_mem h₁ h₂)
    (fun a _ _ h₁ => by rw [LinearMap.map_smul_of_tower]; exact N.smul_mem a h₁) hw

theorem mem_of_submodule_lem_105 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ AuxStruct4 s) {w}
    (hw : w ∈ aux_decl_951 s S) : r • w ∈ aux_decl_951 s S :=
  mem_of_submodule_linear_map_lem_12 (r • LinearMap.id) (aux_decl_951 s S) (fun r' hr' x hx => by
    simpa [TensorProduct.smul_tmul'] using mem_of_submodule_lem_70 (mul_mem hr hr') hx) hw

theorem mem_of_submodule_lem_25 {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ aux_decl_951 s S) : f.baseChange (RatFunc K) w ∈ aux_decl_951 s S' :=
  mem_of_submodule_linear_map_lem_12 _ _ (fun r hr x hx => by
    simpa [LinearMap.baseChange_tmul] using mem_of_submodule_lem_70 hr (hf x hx)) hw

def co (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem aux_eq_lem_15481 (φ : Module.Dual K W) (r : RatFunc K) (x : W) : co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, LinearMap.liftBaseChange_tmul, Algebra.smul_def, mul_comm]
theorem aux_lem_6079 {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ aux_decl_951 s S) :
    co φ w ∈ AuxStruct4 s :=
  mem_of_submodule_linear_map_lem_12 (co φ) (Subalgebra.toSubmodule (AuxStruct4 s)) (fun r hr x _ => by
    rw [aux_eq_lem_15481]; exact Subalgebra.smul_mem _ hr _) hw
theorem sum_eq_lem_158 {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    co φ (∑ j, aux_sym_5331 (f j) ⊗ₜ x j) = aux_sym_5331 (∑ j, φ (x j) • f j) := by
  simp only [map_sum, aux_eq_lem_15481]
  exact Finset.sum_congr rfl fun j _ => by simp [Algebra.smul_def, RatFunc.algebraMap_C]

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem aux_lem_9465 (c : K) : AuxNs4091 c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
theorem aux_lem_10385 (h : AuxNs4091 c w x) (h' : AuxNs4091 c w' x') : AuxNs4091 c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [TensorProduct.tmul_add, smul_add]; abel⟩
theorem sum_mem_of_finset_lem_20 {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, AuxNs4091 c (w j) (x j)) : AuxNs4091 c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_9465 c
  | insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using aux_lem_10385 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem submodule_mem_lem_34 (h : AuxNs4091 c w x) : w ∈ aux_decl_951 (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (mem_of_submodule_lem_70 (one_mem _) Submodule.mem_top) (mem_of_submodule_lem_105 (aux_mem_lem_1623 c c) hu)
theorem eval_of_poly_lem_11 (c : K) (p : K[X]) (x : W) : AuxNs4091 c (aux_sym_5331 p ⊗ₜ[K] x) (p.eval c • x) := by
  refine ⟨aux_sym_5331 (p /ₘ (X - C c)) ⊗ₜ x, mem_of_submodule_lem_70 (mem_of_poly_lem_28 c _) Submodule.mem_top, ?_⟩
  conv_lhs => rw [← modByMonic_add_div p (X - C c), modByMonic_X_sub_C_eq_C_eval]
  rw [map_add, map_mul, aux_eq_lem_2693, add_tmul, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  simp [RatFunc.algebraMap_C]
theorem of_submodule_lem_35 (hw : w ∈ aux_decl_951 (c : OnePoint K) (⊤ : Submodule K W)) : AuxNs4091 c (aux_sym_3790 c • w) 0 :=
    ⟨w, hw, by simp⟩
theorem eval_of_poly_lem_3 (p : K[X]) (h : AuxNs4091 c w x) : AuxNs4091 c (aux_sym_5331 p • w) (p.eval c • x) := by
  obtain ⟨u, hu, rfl⟩ := h
  have h₁ := aux_lem_10385 (eval_of_poly_lem_11 c p x) (of_submodule_lem_35 (mem_of_submodule_lem_105 (mem_of_poly_lem_28 c p) hu))
  rw [add_zero] at h₁
  rwa [smul_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_comm]
theorem aux_lem_7682 (f : Module.End K W) (h : AuxNs4091 c w x) : AuxNs4091 c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨f.baseChange (RatFunc K) u, mem_of_submodule_lem_25 f (fun _ _ => Submodule.mem_top) hu,
    by simp [LinearMap.baseChange_tmul]⟩
end Val

def aux_sym_2064 (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ AuxStruct4 (c : OnePoint K), ∃ x ∈ z a, w = aux_sym_3790 c ^ (-a) • r ⊗ₜ x}

section aux_sym_2064
variable {c : K} {z z' : ℤ → Submodule K W}
theorem aux_mem_lem_782 (a : ℤ) {r : RatFunc K} (hr : r ∈ AuxStruct4 (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    aux_sym_3790 c ^ (-a) • r ⊗ₜ x ∈ aux_sym_2064 c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem aux_mem_lem_259 (a : ℤ) {u} (hu : u ∈ aux_decl_951 (c : OnePoint K) (z a)) : aux_sym_3790 c ^ (-a) • u ∈ aux_sym_2064 c z :=
  mem_of_submodule_linear_map_lem_12 (aux_sym_3790 c ^ (-a) • LinearMap.id) (aux_sym_2064 c z) (fun r hr x hx => by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using aux_mem_lem_782 a hr hx) hu
theorem mem_of_submodule_linear_map_lem_16 {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ AuxStruct4 (c : OnePoint K), ∀ x ∈ z a, aux_sym_3790 c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ aux_sym_2064 c z) :
    f w ∈ N :=
  Submodule.span_induction (fun w hw => by obtain ⟨a, r, hr, x, hx, rfl⟩ := hw; rw [map_smul]; exact h a r hr x hx)
    (by simp) (fun _ _ _ _ h₁ h₂ => by simpa using N.add_mem h₁ h₂)
    (fun a _ _ h₁ => by rw [LinearMap.map_smul_of_tower]; exact N.smul_mem a h₁) hw
theorem aux_mem_lem_1342 (f : Module.End K W) (hf : ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw : w ∈ aux_sym_2064 c z) :
    f.baseChange (RatFunc K) w ∈ aux_sym_2064 c z' :=
  mem_of_submodule_linear_map_lem_16 _ _ (fun a r hr x hx => by
    simpa [LinearMap.baseChange_tmul] using aux_mem_lem_782 a hr (hf a x hx)) hw
theorem submodule_mem_lem_32 {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ aux_sym_2064 c z) :
    aux_sym_3790 c ^ R • w ∈ aux_decl_951 (c : OnePoint K) (⊤ : Submodule K W) :=
  mem_of_submodule_linear_map_lem_16 (aux_sym_3790 c ^ R • LinearMap.id) (aux_decl_951 (c : OnePoint K) ⊤) (fun a r hr x hx => by
    rcases le_or_gt a R with ha | ha
    · rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (aux_ne_zero_lem_234 c)]
      exact mem_of_submodule_lem_105 (aux_mem_lem_41 c (by omega)) (mem_of_submodule_lem_70 hr Submodule.mem_top)
    · rw [hz a ha, Submodule.mem_bot] at hx
      simp [hx]) hw
theorem aux_mem_lem_1867 (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ aux_sym_2064 c z) : aux_sym_3790 c ^ (a - 1) * co φ w ∈ AuxStruct4 (c : OnePoint K) :=
  mem_of_submodule_linear_map_lem_16 (aux_sym_3790 c ^ (a - 1) • co φ) (Subalgebra.toSubmodule (AuxStruct4 (c : OnePoint K))) (fun b r hr x hx => by
    rw [LinearMap.smul_apply, aux_eq_lem_15481, smul_smul, Subalgebra.mem_toSubmodule, smul_eq_mul]
    rcases le_or_gt a b with hb | hb
    · simp [hφ x (anti hb hx)]
    · rw [← zpow_add₀ (aux_ne_zero_lem_234 c)]
      exact mul_mem (aux_mem_lem_41 c (by omega)) (Subalgebra.smul_mem _ hr _)) hw
end aux_sym_2064

structure aux_sym_4509 {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ aux_sym_2064 (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ aux_decl_951 (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ aux_decl_951 OnePoint.infty (⊤ : Submodule K W)

namespace aux_sym_4509
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem aux_sym_19 (h : aux_sym_4509 b z c w) (hc : c' ≤ c) : aux_sym_4509 b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have h₁ := mem_of_submodule_lem_105 (aux_mem_lem_2197 (K := K) (a := c' - c) (by omega)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at h₁
theorem aux_sym_125 (h : aux_sym_4509 b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    aux_sym_4509 b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => aux_mem_lem_1342 f (hf v) (h.node v),
    fun s hs => mem_of_submodule_lem_25 f (fun _ _ => Submodule.mem_top) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact mem_of_submodule_lem_25 f (fun _ _ => Submodule.mem_top) h.infty
end aux_sym_4509
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | aux_sym_4509 b z c w}

end aux_sym_4249.aux_sym_1256.AuxNs5370
