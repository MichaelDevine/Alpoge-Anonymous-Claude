import Proofs.LinearMap.LinearMapSubgroupComplexEq
import Proofs.Matrix.MatrixDetSubmoduleLe6
import Proofs.IntermediateField.IntermediateFieldNumberFieldTraceIff

namespace AuxNs4304

open AuxNs2092.K

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : aux_sym_280 g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

namespace aux_sym_280

private theorem AuxNs431.add (h : X.AuxNs431 F) (h' : X.AuxNs431 G) : X.AuxNs431 (F + G) :=
  ⟨h.1.add h'.1, fun l hl => funext fun a => by
    have e := congrFun (h.2 l hl) a
    have e' := congrFun (h'.2 l hl) a
    simp only [AuxNs2092.K.aux_sym_79, Pi.add_apply] at e e' ⊢
    rw [mul_add, e, e']⟩

private theorem AuxNs2408.add (h : X.AuxNs2408 σ F F') (h' : X.AuxNs2408 σ G G') :
    X.AuxNs2408 σ (F + G) (F' + G') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.add_apply, Pi.add_apply, map_add, h n a a' h₀ h₁ h₂, h' n a a' h₀ h₁ h₂]

private theorem AuxNs2408.smul (h : X.AuxNs2408 σ F F') (c : ℂ) :
    X.AuxNs2408 σ (c • F) (σ.1 c • F') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h n a a' h₀ h₁ h₂]

private theorem AuxNs2408.symm (h : X.AuxNs2408 σ F F') : X.AuxNs2408 σ⁻¹ F' F :=
  fun n a' a h₀ h₁ h₂ => by
    have e₁ : X.map (n ^ 2 • a) = 0 := by rw [map_nsmul, ← h₂, ← map_nsmul, ← map_nsmul, h₁, map_zero]
    have e₂ : X.action σ (X.map a) = X.map a' := by
      rw [← h₂, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← h n a a' h₀ e₁ e₂]
    exact σ.1.symm_apply_apply _

private theorem AuxNs431.ext (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.AuxNs431 F) (h' : X.AuxNs431 G)
    (e : ∀ x, X.map (M • x) = 0 → F x = G x) : F = G := by
  have z := aux_eq_zero_lem_1783 (h.add (h'.smul (-1))).aux_lem_157 M₀ (by rwa [mul_one]) fun x hx => by
    simp [e x hx]
  rwa [neg_one_smul, add_neg_eq_zero] at z

private theorem AuxNs2408.aux_lem_392 (h : X.AuxNs2408 σ F F') (h' : X.AuxNs2408 σ F F'')
    (t : X.AuxNs431 F') (t' : X.AuxNs431 F'') : F' = F'' := by
  have M₀ : 16 * k * k ≠ 0 := by simp [X.ne_zero]
  refine t.ext M₀ dvd_rfl t' fun x hx => ?_
  obtain ⟨y, -, e⟩ := aux_lem_25906 σ M₀ hx
  rw [e _ _ h, e _ _ h']

variable (X) in
def submoduleComplexDef_21 : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | X.AuxNs431 F ∧ ∀ σ : Γ, ∃ F', X.AuxNs431 F' ∧ X.AuxNs2408 σ F F'}
  add_mem' := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t.add t', fun σ =>
    let ⟨_, u, v⟩ := h σ
    let ⟨_, u', v'⟩ := h' σ
    ⟨_, u.add u', v.add v'⟩⟩
  zero_mem' := by
    have t : X.AuxNs431 0 := ⟨by simpa using X.aux_sym_5808.aux_sym_5811.smul 0, fun l _ => funext fun a => by simp [aux_sym_79]⟩
    exact ⟨t, fun σ => ⟨0, t, fun _ _ _ _ _ _ => by simp⟩⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨t.smul c, fun σ =>
    let ⟨_, u, v⟩ := h σ
    ⟨_, u.smul _, v.smul c⟩⟩

theorem aux_exists_lem_429 (σ : Γ) (w : X.submoduleComplexDef_21) :
    ∃ w' : X.submoduleComplexDef_21, X.AuxNs2408 σ w.1 w'.1 := by
  obtain ⟨F, t, h⟩ := w.2.2 σ
  refine ⟨⟨F, t, fun τ => ?_⟩, h⟩
  obtain ⟨G, u, v⟩ := w.2.2 (τ * σ)
  exact ⟨G, u, by simpa using h.symm.trans v⟩

theorem complex_eq_lem_703 : ∃ a : Γ → X.submoduleComplexDef_21 →+ X.submoduleComplexDef_21, (∀ σ w, X.AuxNs2408 σ w.1 (a σ w).1) ∧
    (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) ∧ ∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w := by
  choose a ha using aux_exists_lem_429 (X := X)
  have u : ∀ σ (w w' : X.submoduleComplexDef_21), X.AuxNs2408 σ w.1 w'.1 → a σ w = w' := fun σ w w' h =>
    Subtype.ext ((ha σ w).aux_lem_392 h (a σ w).2.1 w'.2.1)
  exact ⟨fun σ => AddMonoidHom.mk' (a σ) fun w w' => u _ _ _ ((ha σ w).add (ha σ w')), ha,
    fun σ τ w => u _ _ _ ((ha τ w).trans (ha σ _)), fun σ c w => u _ _ _ ((ha σ w).smul c)⟩

private theorem AuxNs5471.aux_sym_114 (M₀ : M ≠ 0) (h : X.AuxNs5471 M B F) (e : X.AuxNs2408 σ F F') :
    X.AuxNs5471 M B F' where
  aux_sym_4310 n x n₀ hx := by
    obtain ⟨y, hy, e'⟩ := aux_lem_25906 σ n₀ hx
    rw [e' _ _ e]
    exact (h.aux_sym_4310 n y n₀ hy).algHom σ.1.toRingHom.toRatAlgHom
  low x hx := by
    obtain ⟨y, hy, e'⟩ := aux_lem_25906 σ M₀ hx
    rw [e' _ _ e]
    exact (h.low y hy).map _

end aux_sym_280

theorem aux_sym_280.complex_le_lem_25 (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.AuxNs55 M B ω) {c : ℂ} (c₀ : c ≠ 0)
    (low : ∀ b, X.AuxNs5471 M B (c • X.aux_decl_183 b))
    (fixed : ∀ b (σ : Γ), σ.1 ω = ω → ∀ x, X.map (M • x) = 0 → σ.1 (c * X.aux_decl_183 b x) = c * X.aux_decl_183 b x) :
    ∃ m ≤ (16 * k) ^ (2 * g) * B, ∃ ψ : Fin m → V (Fin g) → ℂ, X.AuxNs3886 ψ ∧
      ∀ i, X.AuxNs5471 M (aux_decl_888 B B) (ψ i) := by
  obtain ⟨r, hr, s, hs⟩ := submodule_complex_le_of_subgroup_lem h.orbit
  obtain ⟨a, ha, mul, lin⟩ := complex_eq_lem_703 (X := X)
  let w : aux_sym_6119 (Fin g) (16 * k) → X.submoduleComplexDef_21 := fun b =>
    c • ⟨X.aux_decl_183 b, aux_lem_14317 b, fun σ => aux_exists_lem_503 σ b⟩
  have hw : ∀ b (σ : Γ), σ.1 ω = ω → a σ (w b) = w b := fun b σ e =>
    Subtype.ext ((a σ (w b)).2.1.ext M₀ hM (w b).2.1 fun x hx =>
      ((ha σ (w b)).aux_sym_3559 M₀ (h.fixed σ e) hx).trans (fixed b σ e x hx))
  let φ : aux_sym_6119 (Fin g) (16 * k) × Fin r → X.submoduleComplexDef_21 := fun p =>
    ∑ j, (s j).1 ω ^ (p.2 : ℕ) • a (s j) (w p.1)
  let e := (Fintype.equivFin (aux_sym_6119 (Fin g) (16 * k) × Fin r)).symm
  have lw : ∀ b j, X.AuxNs5471 M B (a (s j) (w b)).1 := fun b j => (low b).aux_sym_114 M₀ (ha (s j) (w b))
  have val : ∀ p x, (φ p).1 x = ∑ j, (s j).1 ω ^ (p.2 : ℕ) * (a (s j) (w p.1)).1 x := fun p x => by
    simp [φ]
  refine ⟨_, ?_, fun i => (φ (e i)).1, ⟨fun i => (φ (e i)).2.1, fun σ i => ?_, fun b => ?_⟩,
    fun i => ⟨fun n x n₀ hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [← pow_add, ← two_mul]
    exact Nat.mul_le_mul_left _ hr
  · have k₁ := ha σ (φ (e i))
    rwa [show a σ (φ (e i)) = φ (e i) from (hs _ a mul lin _ (hw _)).1 _ σ] at k₁
  · have k₁ := Submodule.mem_map_of_mem (f := X.submoduleComplexDef_21.subtype) (hs _ a mul lin _ (hw b)).2
    rw [Submodule.map_span] at k₁
    have k₂ : X.aux_decl_183 b = c⁻¹ • X.submoduleComplexDef_21.subtype (w b) := (inv_smul_smul₀ c₀ _).symm
    rw [k₂]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ k₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm (b, i), by simp only [Equiv.apply_symm_apply]; rfl⟩
  · beta_reduce
    rw [val]
    exact Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((h.low.map _).aux_lem_21.pow _).mul ((lw _ j).aux_sym_4310 n x n₀ hx)
  · beta_reduce
    rw [val]
    exact AuxNs4488.trace hr ((e i).2.2.le.trans hr) (fun j => h.low.map _) fun j => (lw _ j).low x hx

end AuxNs4304
