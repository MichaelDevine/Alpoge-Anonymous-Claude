module

public import Proofs.Polynomial.PolyRingHomAlgHom3

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem mem_of_submodule_lem_70 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ AuxStruct4 s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ aux_decl_951 s S := Submodule.subset_span ⟨r, x, hr, hx, rfl⟩

theorem mem_of_submodule_linear_map_lem_12 {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ AuxStruct4 s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ aux_decl_951 s S) : f w ∈ N := by
  have : aux_decl_951 s S ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨r, x, hr, hx, rfl⟩
    exact h r hr x hx
  exact this hw

theorem mem_of_submodule_lem_105 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ AuxStruct4 s) {w}
    (hw : w ∈ aux_decl_951 s S) : r • w ∈ aux_decl_951 s S :=
  mem_of_submodule_linear_map_lem_12 (r • LinearMap.id) _ (fun _ hr' _ hx => mem_of_submodule_lem_70 (mul_mem hr hr') hx) hw

theorem mem_of_submodule_lem_25 {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ aux_decl_951 s S) : f.baseChange (RatFunc K) w ∈ aux_decl_951 s S' :=
  mem_of_submodule_linear_map_lem_12 _ _ (fun _ hr x hx => mem_of_submodule_lem_70 hr (hf x hx)) hw

def co (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem aux_eq_lem_15481 (φ : Module.Dual K W) (r : RatFunc K) (x : W) : co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, RatFunc.smul_eq_C_mul, mul_comm]
theorem aux_lem_6079 {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ aux_decl_951 s S) :
    co φ w ∈ AuxStruct4 s :=
  mem_of_submodule_linear_map_lem_12 (co φ) (Subalgebra.toSubmodule (AuxStruct4 s))
    (fun r hr x _ => aux_eq_lem_15481 φ r x ▸ Submodule.smul_mem _ _ hr) hw
theorem sum_eq_lem_158 {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    co φ (∑ j, aux_sym_5331 (f j) ⊗ₜ x j) = aux_sym_5331 (∑ j, φ (x j) • f j) := by
  simp only [map_sum, aux_eq_lem_15481, Algebra.smul_def, map_mul]
  rfl

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem aux_lem_9465 (c : K) : AuxNs4091 c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
theorem aux_lem_10385 (h : AuxNs4091 c w x) (h' : AuxNs4091 c w' x') : AuxNs4091 c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
theorem sum_mem_of_finset_lem_20 {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, AuxNs4091 c (w j) (x j)) : AuxNs4091 c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_9465 c
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact aux_lem_10385 (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem submodule_mem_lem_34 (h : AuxNs4091 c w x) : w ∈ aux_decl_951 (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (mem_of_submodule_lem_70 (one_mem _) trivial) (mem_of_submodule_lem_105 (aux_mem_lem_1623 c c) hu)
theorem eval_of_poly_lem_3 (p : K[X]) (h : AuxNs4091 c w x) : AuxNs4091 c (aux_sym_5331 p • w) (p.eval c • x) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := p)
  have hp : aux_sym_5331 p = RatFunc.C (p.eval c) + aux_sym_3790 c * aux_sym_5331 q := by
    rw [← aux_eq_lem_2693, ← map_mul, ← hq, map_sub, RatFunc.algebraMap_C]; ring
  have hw := submodule_mem_lem_34 h
  obtain ⟨u, hu, e⟩ := h
  refine ⟨p.eval c • u + aux_sym_5331 q • w, add_mem (Submodule.smul_mem _ _ hu) (mem_of_submodule_lem_105 (mem_of_poly_lem_28 c q) hw), ?_⟩
  have hC : RatFunc.C (p.eval c) • w = p.eval c • w := algebraMap_smul (RatFunc K) (p.eval c) w
  rw [hp, add_smul, mul_smul, hC, smul_add, tmul_smul, ← add_assoc, smul_comm (aux_sym_3790 c) (p.eval c), ← smul_add, ← e]
theorem eval_of_poly_lem_11 (c : K) (p : K[X]) (x : W) : AuxNs4091 c (aux_sym_5331 p ⊗ₜ[K] x) (p.eval c • x) := by
  have := eval_of_poly_lem_3 p (⟨0, zero_mem _, by simp⟩ : AuxNs4091 c ((1 : RatFunc K) ⊗ₜ[K] x) x)
  rwa [smul_tmul', smul_eq_mul, mul_one] at this
theorem of_submodule_lem_35 (hw : w ∈ aux_decl_951 (c : OnePoint K) (⊤ : Submodule K W)) : AuxNs4091 c (aux_sym_3790 c • w) 0 :=
  ⟨w, hw, by simp⟩
theorem aux_lem_7682 (f : Module.End K W) (h : AuxNs4091 c w x) : AuxNs4091 c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨_, mem_of_submodule_lem_25 (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) hu,
    by rw [map_add, map_smul, LinearMap.baseChange_tmul]⟩
end Val

def aux_sym_2064 (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ AuxStruct4 (c : OnePoint K), ∃ x ∈ z a, w = aux_sym_3790 c ^ (-a) • r ⊗ₜ x}

section aux_sym_2064
variable {c : K} {z z' : ℤ → Submodule K W}
theorem aux_mem_lem_782 (a : ℤ) {r : RatFunc K} (hr : r ∈ AuxStruct4 (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    aux_sym_3790 c ^ (-a) • r ⊗ₜ x ∈ aux_sym_2064 c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem aux_mem_lem_259 (a : ℤ) {u} (hu : u ∈ aux_decl_951 (c : OnePoint K) (z a)) : aux_sym_3790 c ^ (-a) • u ∈ aux_sym_2064 c z :=
  mem_of_submodule_linear_map_lem_12 (aux_sym_3790 c ^ (-a) • LinearMap.id) _ (fun _ hr _ hx => aux_mem_lem_782 a hr hx) hu
theorem mem_of_submodule_linear_map_lem_16 {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ AuxStruct4 (c : OnePoint K), ∀ x ∈ z a, aux_sym_3790 c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ aux_sym_2064 c z) :
    f w ∈ N := by
  have : aux_sym_2064 c z ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨a, r, hr, x, hx, rfl⟩
    simpa using h a r hr x hx
  exact this hw
theorem aux_mem_lem_1342 (f : Module.End K W) (hf : ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw : w ∈ aux_sym_2064 c z) :
    f.baseChange (RatFunc K) w ∈ aux_sym_2064 c z' :=
  mem_of_submodule_linear_map_lem_16 _ _ (fun a _ hr x hx => aux_mem_lem_782 a hr (hf a x hx)) hw
theorem submodule_mem_lem_32 {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ aux_sym_2064 c z) :
    aux_sym_3790 c ^ R • w ∈ aux_decl_951 (c : OnePoint K) (⊤ : Submodule K W) := by
  refine mem_of_submodule_linear_map_lem_16 (aux_sym_3790 c ^ R • LinearMap.id) _ (fun a r hr x hx => ?_) hw
  rcases lt_or_ge (R : ℤ) a with ha | ha
  · obtain rfl : x = 0 := by simpa [hz a ha] using hx
    simp
  · rw [LinearMap.smul_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (aux_ne_zero_lem_234 c)]
    exact mem_of_submodule_lem_105 (aux_mem_lem_41 c (by omega)) (mem_of_submodule_lem_70 hr trivial)
theorem aux_mem_lem_1867 (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ aux_sym_2064 c z) : aux_sym_3790 c ^ (a - 1) * co φ w ∈ AuxStruct4 (c : OnePoint K) := by
  refine mem_of_submodule_linear_map_lem_16 (aux_sym_3790 c ^ (a - 1) • co φ) (Subalgebra.toSubmodule (AuxStruct4 c)) (fun a' r hr x hx => ?_) hw
  rw [LinearMap.smul_apply, smul_smul, ← zpow_add₀ (aux_ne_zero_lem_234 c), aux_eq_lem_15481]
  rcases le_or_gt a a' with ha | ha
  · simp [hφ x (anti ha hx)]
  · exact (AuxStruct4 _).mul_mem (aux_mem_lem_41 c (by omega)) ((AuxStruct4 _).smul_mem hr _)
end aux_sym_2064

structure aux_sym_4509 {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ aux_sym_2064 (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ aux_decl_951 (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ aux_decl_951 OnePoint.infty (⊤ : Submodule K W)

namespace aux_sym_4509
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem aux_sym_19 (h : aux_sym_4509 b z c w) (hc : c' ≤ c) : aux_sym_4509 b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have := mem_of_submodule_lem_105 (aux_mem_lem_2197 (sub_nonpos.2 hc)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at this
theorem aux_sym_125 (h : aux_sym_4509 b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    aux_sym_4509 b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => aux_mem_lem_1342 f (hf v) (h.node v),
    fun s hs => mem_of_submodule_lem_25 (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact mem_of_submodule_lem_25 (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) h.infty
end aux_sym_4509
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | aux_sym_4509 b z c w}

end aux_sym_4249.aux_sym_1256.AuxNs5370
