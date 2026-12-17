import Proofs.Matrix.MatrixComplexFilterDefs3
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
theorem aux_lem_28813 {f : A → ℂ} (hf : f ∈ F.aux_sym_4243 θ) {a b : A} (h : aux_sym_5591 (θ a) (θ b)) : f b = 0 ↔ f a = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, e⟩ := h
  have : eval (θ b) P = s ^ k * eval (θ a) P := by rw [e]; exact aux_sym_918.of_mvpoly_lem_378 hP (RingHom.id ℂ) s (θ a)
  simp [this, hs]
omit [Fintype κ] in
theorem aux_sym_840 {𝓕 : Set (A → ℂ)} {W : Set A} (h : F.aux_sym_223 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1
theorem aux_lem_14402 {W : Set A} (h : F.aux_sym_223 X (F.aux_sym_4243 θ) W) {a b : A} (ha : a ∈ X) (hb : b ∈ X) (p : aux_sym_5591 (θ a) (θ b)) :
    b ∈ W ↔ a ∈ W := by
  obtain ⟨T, hT, rfl⟩ := h
  simp only [Set.mem_ofPred_eq, ha, hb, true_and]
  exact forall₂_congr fun f hf => aux_lem_28813 (hT hf) p
omit [Fintype κ] in
theorem aux_sym_10057 (x : κ → ℂ) : aux_sym_5591 x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
omit [Fintype κ] in
theorem aux_lem_6636 {𝓕 : Set (A → ℂ)} {W : Set A} (s : W ⊆ X)
    (h : ∀ p ∈ X, p ∉ W → ∃ f ∈ 𝓕, (∀ q ∈ W, f q = 0) ∧ f p ≠ 0) : F.aux_sym_223 X 𝓕 W :=
  ⟨{f ∈ 𝓕 | ∀ q ∈ W, f q = 0}, fun _ h => h.1, Set.ext fun p => ⟨fun m => ⟨s m, fun _ hf => hf.2 p m⟩, fun m =>
    by_contra fun n => let ⟨f, a, b, c⟩ := h p m.1 n; c (m.2 f ⟨a, b⟩)⟩⟩
omit [Fintype κ] in
theorem ne_zero_of_complex_lem_74 {𝓕 : Set (A → ℂ)} {W : Set A} (h : F.aux_sym_223 X 𝓕 W) {p : A} (hp : p ∈ X) (n : p ∉ W) :
    ∃ f ∈ 𝓕, (∀ q ∈ W, f q = 0) ∧ f p ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := h
  by_contra c
  exact n ⟨hp, fun f hf => by_contra fun z => c ⟨f, hT hf, fun q hq => hq.2 f hf, z⟩⟩
theorem aux_sym_124 (ne : ∀ p ∈ X, θ p ≠ 0) {p : A} (hp : p ∈ X) : F.aux_sym_223 X (F.aux_sym_4243 θ) {q ∈ X | aux_sym_5591 (θ p) (θ q)} := by
  refine aux_lem_6636 (fun _ h => h.1) fun q hq n => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne p hp)
  have : ∃ j, θ p i * θ q j - θ p j * θ q i ≠ 0 := by
    by_contra c
    push Not at c
    have e : θ q = (θ q i / θ p i) • θ p := funext fun j => by
      have h0 : θ p i ≠ 0 := hi
      rw [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination c j
    exact n ⟨hq, _, fun z => ne q hq (by rw [e, z, zero_smul]), e⟩
  obtain ⟨j, hj⟩ := this
  refine ⟨_, ⟨1, C (θ p i) * MvPolynomial.X j - C (θ p j) * MvPolynomial.X i,
    (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), fun _ => trivial, rfl⟩, ?_, by simpa using hj⟩
  rintro t ⟨-, s, -, e⟩
  simp [e]; ring
theorem mem_of_complex_lem_154 {a : A → A} (m : ∀ p ∈ X, a p ∈ X) (ζ : κ → ℂ) (π : κ → κ)
    (h : ∀ p ∈ X, aux_sym_5591 (fun k => ζ k * θ p (π k)) (θ (a p))) {W : Set A} (c : F.aux_sym_223 X (F.aux_sym_4243 θ) W) :
    F.aux_sym_223 X (F.aux_sym_4243 θ) {p ∈ X | a p ∈ W} := by
  refine aux_lem_6636 (fun _ h => h.1) fun p hp n => ?_
  obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := ne_zero_of_complex_lem_74 c (m p hp) fun h => n ⟨hp, h⟩
  have e : ∀ q ∈ X, eval (θ (a q)) P = 0 ↔ eval (θ q) (eval₂ C (fun c => C (ζ c) * MvPolynomial.X (π c)) P) = 0 := by
    intro q hq
    obtain ⟨s, hs, e⟩ := h q hq
    have e1 : eval (θ (a q)) P = s ^ k * eval (fun k => ζ k * θ q (π k)) P := by
      rw [e]; exact aux_sym_918.of_mvpoly_lem_378 hP (RingHom.id ℂ) s _
    have e2 : eval (θ q) (eval₂ C (fun c => C (ζ c) * MvPolynomial.X (π c)) P) = eval (fun k => ζ k * θ q (π k)) P := by
      rw [eval₂_comp_left, eval, coe_eval₂Hom]
      congr 1
      · ext r; simp
      · funext c; simp
    simp [e1, e2, hs]
  exact ⟨_, ⟨1 * k, _, hP.eval₂ _ _ (fun r => isHomogeneous_C _ _) fun c => isHomogeneous_C_mul_X _ _,
    fun _ => trivial, rfl⟩, fun q hq => (e q hq.1).1 (z _ hq.2), fun h => nz ((e p hp).2 h)⟩
end

section
variable {A A' κ : Type} [Fintype κ] {X : Set A} (X' : Set A') (θ : A' → κ → ℂ) (σ : A → A')
def up (W : Set A) : Set A' := {T ∈ X' | ∃ p ∈ W, aux_sym_5591 (θ (σ p)) (θ T)}
variable {X' θ σ}
omit [Fintype κ] in
theorem aux_decl_44 (m : ∀ p ∈ X, σ p ∈ X') {W' : Set A'} (c : F.aux_sym_223 X' (F.aux_sym_4243 θ) W') :
    F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) {p ∈ X | σ p ∈ W'} := by
  refine aux_lem_6636 (fun _ h => h.1) fun p hp n => ?_
  obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := ne_zero_of_complex_lem_74 c (m p hp) fun h => n ⟨hp, h⟩
  exact ⟨_, ⟨k, P, hP, fun _ => trivial, rfl⟩, fun q hq => z _ hq.2, nz⟩
theorem aux_lem_25174 (m : ∀ p ∈ X, σ p ∈ X') {W : Set A} (c : F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) W) {p : A} (hp : p ∈ X) :
    σ p ∈ up X' θ σ W ↔ p ∈ W :=
  ⟨fun ⟨_, _, hq, h⟩ => (aux_lem_14402 c (aux_sym_840 c hq) hp h).2 hq, fun h => ⟨m p hp, p, h, aux_sym_10057 _⟩⟩
theorem aux_eq_lem_127 (m : ∀ p ∈ X, σ p ∈ X') {W' : Set A'} (c : F.aux_sym_223 X' (F.aux_sym_4243 θ) W') (s : W' ⊆ up X' θ σ X) :
    up X' θ σ {p ∈ X | σ p ∈ W'} = W' :=
  Set.ext fun T => ⟨fun ⟨a, p, hp, h⟩ => (aux_lem_14402 c (m p hp.1) a h).2 hp.2, fun h =>
    let ⟨a, p, hp, e⟩ := s h; ⟨a, p, ⟨hp, (aux_lem_14402 c (m p hp) a e).1 h⟩, e⟩⟩
theorem aux_lem_20289 (aux_sym_2906 : F.aux_sym_223 X' (F.aux_sym_4243 θ) (up X' θ σ X)) {W : Set A}
    (c : F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) W) : F.aux_sym_223 X' (F.aux_sym_4243 θ) (up X' θ σ W) := by
  refine aux_lem_6636 (fun _ h => h.1) fun T hT n => ?_
  by_cases h : T ∈ up X' θ σ X
  · obtain ⟨-, p, hp, e⟩ := h
    obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := ne_zero_of_complex_lem_74 c hp fun h => n ⟨hT, p, h, e⟩
    have m : (fun T => eval (θ T) P) ∈ F.aux_sym_4243 θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
    exact ⟨_, m, fun _ ⟨_, q, hq, e⟩ => (aux_lem_28813 m e).2 (z q hq), fun h => nz ((aux_lem_28813 m e).1 h)⟩
  · obtain ⟨f, hf, z, nz⟩ := ne_zero_of_complex_lem_74 aux_sym_2906 hT h
    exact ⟨f, hf, fun q ⟨a, p, hp, e⟩ => z q ⟨a, p, aux_sym_840 c hp, e⟩, nz⟩

theorem fin (n1 : F.aux_sym_10678) (aux_sym_6544 : F.AuxNs197) (aux_sym_3657 : F.aux_sym_5953) (aux_sym_7971 : F.subgroupComplexDef_8) (tr : auxDef_13267) {G : Type} [Group G] {a : G → A → A}
    {Γ : Subgroup G} {h_step_11405 : Set A' → Prop} {h_step_15256 : Set (A → ℂ)} {h_step_34394 : Set A → Prop} {R : A → A → Prop} {N : ℕ}
    (no : F.AuxStruct322 X' (F.aux_sym_4243 θ)) (aux_sym_4919 : F.auxDef_10868 X' (F.aux_sym_4243 θ) h_step_11405) (op : F.auxDef_7149 X' (F.aux_sym_4243 θ) h_step_11405)
    (ne : ∀ T ∈ X', θ T ≠ 0) (m : ∀ p ∈ X, σ p ∈ X') (sY : h_step_11405 (up X' θ σ X))
    (aux_sym_5730 : F.dim X' (F.aux_sym_4243 θ) (up X' θ σ X) = N)
    (ac : ∀ p ∈ X, a 1 p = p ∧ ∀ γ ∈ Γ, a γ p ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) p = a δ (a γ p))
    (hR : ∀ p ∈ X, ∀ q, R p q ↔ ∃ γ ∈ Γ, q = a γ p)
    (mv : ∀ γ ∈ Γ, ∀ W, F.aux_sym_223 X' (F.aux_sym_4243 θ) W → F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) {p ∈ X | σ (a γ p) ∈ W})
    (aux_sym_4494 : ∃ G₀ : Set G, G₀.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G₀, γ' ∈ Γ ∧ ∀ p ∈ X, aux_sym_5591 (θ (σ p)) (θ (σ (a (γ'⁻¹ * γ) p))))
    (sep : ∀ p ∈ X, ∀ q ∈ X, aux_sym_5591 (θ (σ p)) (θ (σ q)) → ∃ γ ∈ Γ, q = a γ p)
    (f1 : ∀ f ∈ h_step_15256, F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) {p ∈ X | f p = 0} ∧
      ∀ γ ∈ Γ, ∀ p ∈ X, f p = 0 → f (a γ p) = 0)
    (f2 : ∀ h ∈ F.aux_sym_4243 θ, ∃ f ∈ h_step_15256, ∀ p ∈ X, f p = 0 ↔ ∃ γ ∈ Γ, h (σ (a γ p)) = 0)
    (𝒟 : Set (Set A)) (dX : ∀ D ∈ 𝒟, D ⊆ X ∧ ∀ γ ∈ Γ, a γ '' D ∈ 𝒟)
    (s0 : ∀ S, h_step_34394 S ↔ ∃ D ∈ 𝒟, S = aux_decl_443 R D)
    (s1 : ∀ S' ⊆ up X' θ σ X, h_step_11405 S' ↔ ∃ D ∈ 𝒟, S' = up X' θ σ D) :
    AuxNs6434 X h_step_15256 h_step_34394 R N := by
  classical
  have nm : ∀ γ ∈ Γ, ∀ p ∈ X, ∀ q ∈ X, aux_sym_5591 (θ (σ p)) (θ (σ q)) → aux_sym_5591 (θ (σ (a γ p))) (θ (σ (a γ q))) :=
    fun γ hγ p hp q hq e => by
      have u := m _ ((ac p hp).2 γ hγ).1
      exact ((aux_lem_14402 (mv γ hγ _ (aux_sym_124 ne u)) hp hq e).2 ⟨hp, u, aux_sym_10057 _⟩).2.2
  have aux_sym_2906 := (aux_sym_4919.1 _ sY).1
  have aux_sym_8599 : ∀ 𝓕 : Set (A → ℂ), F.aux_sym_223 X 𝓕 X := fun _ => ⟨∅, by simp, by simp⟩
  have aux_sym_1904 : ∀ W, F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) W → {p ∈ X | σ p ∈ up X' θ σ W} = W := fun W c =>
    Set.ext fun p => ⟨fun h => (aux_lem_25174 m c h.1).1 h.2, fun h => ⟨aux_sym_840 c h, (aux_lem_25174 m c (aux_sym_840 c h)).2 h⟩⟩
  have aux_sym_2578 : ∀ W ⊆ X, up X' θ σ W ⊆ up X' θ σ X := fun W s T ⟨a, p, hp, e⟩ => ⟨a, p, s hp, e⟩
  obtain ⟨h_step_34903, h_step_7787, h_step_5983, op₁⟩ := tr A A' X (F.aux_sym_4243 fun p => θ (σ p))
    (fun S => F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) S ∧ h_step_11405 (up X' θ σ S)) X' _ h_step_11405 (up X' θ σ) no aux_sym_4919 ⟨aux_sym_8599 _, sY⟩
    (fun W W₁ => by ext T; simp only [up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [up]) ⟨fun W c => ⟨aux_lem_20289 aux_sym_2906 c, aux_sym_2578 W (aux_sym_840 c)⟩, fun W c W₁ c₁ e => by rw [← aux_sym_1904 W c, e, aux_sym_1904 W₁ c₁],
      fun W' c => ⟨_, aux_decl_44 m c.1, aux_eq_lem_127 m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := aux_decl_44 m (no.union _ _ (aux_lem_20289 aux_sym_2906 c) (aux_lem_20289 aux_sym_2906 c₁))
      simp only [Set.mem_union, and_or_left, Set.ofPred_or] at this
      rwa [aux_sym_1904 W c, aux_sym_1904 W₁ c₁] at this)
    (by simpa using aux_decl_44 m no.empty) (fun _ => Iff.rfl)
  have aux_sym_1850 : ∀ γ ∈ Γ, ∀ p ∈ X, a γ⁻¹ (a γ p) = p ∧ a γ (a γ⁻¹ p) = p := fun γ hγ p hp =>
    ⟨by rw [← ((ac p hp).2 γ hγ).2 _ (Γ.inv_mem hγ), inv_mul_cancel, (ac p hp).1],
      by rw [← ((ac p hp).2 _ (Γ.inv_mem hγ)).2 _ hγ, mul_inv_cancel, (ac p hp).1]⟩
  have am : ∀ γ ∈ Γ, ∀ p ∈ X, a γ p ∈ X := fun γ hγ p hp => ((ac p hp).2 γ hγ).1
  have hs : ∀ W ⊆ X, aux_decl_443 R W = F.aux_decl_279 a Γ W := fun W s => Set.ext fun q =>
    ⟨fun ⟨p, hp, h⟩ => let ⟨γ, x, y⟩ := (hR p (s hp) q).1 h; ⟨γ, x, p, hp, y⟩,
      fun ⟨γ, x, p, hp, y⟩ => ⟨p, hp, (hR p (s hp) q).2 ⟨γ, x, y⟩⟩⟩
  have aux_sym_9323 : ∀ W ⊆ X, W ⊆ F.aux_decl_279 a Γ W := fun W s p hp => ⟨1, Γ.one_mem, p, hp, (ac p (s hp)).1.symm⟩
  obtain ⟨G₀, aux_sym_6904, aux_sym_4494⟩ := aux_sym_4494
  have aux_sym_4070 : ∀ W, F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧
      ∀ γ ∈ Γ, F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) (a γ '' W) := fun W c => by
    refine ⟨(aux_sym_6904.image fun γ => a γ '' W).subset ?_, fun γ hγ => ?_⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨γ', x, y, z⟩ := aux_sym_4494 γ hγ
      have he := Γ.mul_mem (Γ.inv_mem y) hγ
      have k : ∀ p ∈ X, a γ' (a (γ'⁻¹ * γ) p) = a γ p := fun p hp => by
        rw [← ((ac p hp).2 _ he).2 _ y, mul_inv_cancel_left]
      refine ⟨γ', x, Set.Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        have u := am _ (Γ.inv_mem he) p (aux_sym_840 c hp)
        have v := (aux_sym_1850 _ he p (aux_sym_840 c hp)).2
        exact ⟨_, (aux_lem_14402 c u (am _ he _ u) (z _ u)).1 (by rwa [v]), by rw [← k _ u, v]⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, (aux_lem_14402 c (aux_sym_840 c hp) (am _ he _ (aux_sym_840 c hp)) (z _ (aux_sym_840 c hp))).2 hp, k p (aux_sym_840 c hp)⟩
    · convert mv _ (Γ.inv_mem hγ) _ (aux_lem_20289 aux_sym_2906 c) using 1
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨am γ hγ q (aux_sym_840 c hq), by rw [(aux_sym_1850 γ hγ q (aux_sym_840 c hq)).1]; exact (aux_lem_25174 m c (aux_sym_840 c hq)).2 hq⟩
      · exact fun h => ⟨_, (aux_lem_25174 m c (am _ (Γ.inv_mem hγ) p h.1)).1 h.2, (aux_sym_1850 γ hγ p h.1).2⟩
  have aux_sym_7086 : ∀ W, F.aux_sym_223 X h_step_15256 W ↔ F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) W ∧ F.aux_decl_279 a Γ W = W := fun W => by
    constructor
    · intro c
      refine ⟨aux_lem_6636 (aux_sym_840 c) fun p hp n => ?_, Set.Subset.antisymm ?_ (aux_sym_9323 W (aux_sym_840 c))⟩
      · obtain ⟨f, hf, z, nz⟩ := ne_zero_of_complex_lem_74 c hp n
        obtain ⟨h, x, y, w⟩ := ne_zero_of_complex_lem_74 (f1 f hf).1 hp fun h => nz h.2
        exact ⟨h, x, fun q hq => y q ⟨aux_sym_840 c hq, z q hq⟩, w⟩
      · obtain ⟨T, hT, rfl⟩ := c
        rintro _ ⟨γ, hγ, p, hp, rfl⟩
        exact ⟨am γ hγ p hp.1, fun f hf => (f1 f (hT hf)).2 γ hγ p hp.1 (hp.2 f hf)⟩
    · rintro ⟨c, st⟩
      refine aux_lem_6636 (aux_sym_840 c) fun p hp n => ?_
      obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := ((aux_sym_3657 A κ X _).1 W c).2.2
        (((aux_sym_6904.inter_of_left Γ).image fun γ => a γ⁻¹ p).toFinset) (by
          simp only [Set.Finite.mem_toFinset]
          rintro _ ⟨γ, hγ, rfl⟩
          exact ⟨am _ (Γ.inv_mem hγ.2) p hp, fun h => n (st.subset ⟨γ, hγ.2, _, h, (aux_sym_1850 γ hγ.2 p hp).2.symm⟩)⟩)
      have mm : (fun T => eval (θ T) P) ∈ F.aux_sym_4243 θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
      obtain ⟨f, hf, e⟩ := f2 _ mm
      refine ⟨f, hf, fun q hq => (e q (aux_sym_840 c hq)).2 ⟨1, Γ.one_mem, by rw [(ac q (aux_sym_840 c hq)).1]; exact z q hq⟩,
        fun h => ?_⟩
      obtain ⟨γ, hγ, h⟩ := (e p hp).1 h
      obtain ⟨γ', x, y, w⟩ := aux_sym_4494 _ (Γ.inv_mem hγ)
      have := (aux_lem_28813 mm (w _ (am γ hγ p hp))).2 h
      rw [← ((ac p hp).2 γ hγ).2 _ (Γ.mul_mem (Γ.inv_mem y) (Γ.inv_mem hγ)), inv_mul_cancel_right] at this
      exact nz _ ((Set.Finite.mem_toFinset _).2 ⟨γ', ⟨x, y⟩, rfl⟩) this
  have aux_sym_6198 : ∀ D ⊆ X, F.aux_decl_279 a Γ {p ∈ X | σ p ∈ up X' θ σ D} = F.aux_decl_279 a Γ D := fun D s => by
    refine Set.Subset.antisymm ?_ fun q ⟨γ, x, p, hp, e⟩ => ⟨γ, x, p, ⟨s hp, m p (s hp), p, hp, aux_sym_10057 _⟩, e⟩
    rintro _ ⟨γ, hγ, q, ⟨hq, -, p, hp, e⟩, rfl⟩
    obtain ⟨δ, hδ, rfl⟩ := sep p (s hp) q hq e
    exact ⟨γ * δ, Γ.mul_mem hγ hδ, p, hp, (((ac p (s hp)).2 δ hδ).2 γ hγ).symm⟩
  obtain ⟨h_step_43869, -, h_step_7786, h_step_22312, h_step_19175⟩ := aux_sym_7971 A G a Γ X _ h_step_15256
    (fun S => F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) S ∧ h_step_11405 (up X' θ σ S)) h_step_34394 h_step_34903 ac aux_sym_4070 aux_sym_7086
    (fun S ⟨c, s⟩ γ hγ => by
      obtain ⟨D, hD, e⟩ := (s1 _ (aux_sym_2578 S (aux_sym_840 c))).1 s
      have c' := (aux_sym_4070 S c).2 γ hγ
      refine ⟨c', (s1 _ (aux_sym_2578 _ (aux_sym_840 c'))).2 ⟨_, (dX D hD).2 γ hγ, Set.Subset.antisymm ?_ ?_⟩⟩
      · rintro T ⟨x, _, ⟨q, hq, rfl⟩, t, ht, y⟩
        obtain ⟨-, p, hp, z⟩ := e.subset ((aux_lem_25174 m c (aux_sym_840 c hq)).2 hq)
        obtain ⟨u, hu, w⟩ := nm γ hγ p ((dX D hD).1 hp) q (aux_sym_840 c hq) z
        exact ⟨x, _, ⟨p, hp, rfl⟩, t * u, mul_ne_zero ht hu, by rw [y, w, mul_smul]⟩
      · rintro T ⟨x, _, ⟨p, hp, rfl⟩, y⟩
        have u := (dX D hD).1 hp
        exact ⟨x, _, ⟨p, (aux_lem_25174 m c u).1 (e.symm.subset ⟨m p u, p, hp, aux_sym_10057 _⟩), rfl⟩, y⟩)
    (fun S' => (s0 S').trans ⟨fun ⟨D, hD, e⟩ => by
        have s := (s1 _ (aux_sym_2578 D (dX D hD).1)).2 ⟨D, hD, rfl⟩
        refine ⟨_, ⟨aux_decl_44 m (aux_sym_4919.1 _ s).1, by rwa [aux_eq_lem_127 m (aux_sym_4919.1 _ s).1 (aux_sym_2578 D (dX D hD).1)]⟩, ?_⟩
        rw [e, hs D (dX D hD).1, aux_sym_6198 D (dX D hD).1],
      fun ⟨S, ⟨c, s⟩, e⟩ => by
        obtain ⟨D, hD, e'⟩ := (s1 _ (aux_sym_2578 S (aux_sym_840 c))).1 s
        exact ⟨D, hD, by rw [e, hs D (dX D hD).1, ← aux_sym_6198 D (dX D hD).1, ← e', aux_sym_1904 S c]⟩⟩) h_step_7787
  have h_step_41578 := h_step_19175 (op₁ fun V h _ => op V h)
  refine ⟨⟨fun p hp => ?_, fun W c => (hs W (aux_sym_840 c)).trans ((aux_sym_7086 W).1 c).2, h_step_22312.1, ?_, h_step_22312.2⟩, h_step_41578,
    aux_sym_6544 A X h_step_15256 h_step_34394 h_step_43869 h_step_22312 h_step_41578⟩
  · have sp := Set.singleton_subset_iff.2 hp
    rw [hs _ sp]
    have c := aux_sym_124 (θ := fun p => θ (σ p)) (fun q h => ne _ (m q h)) hp
    refine ⟨(aux_sym_7086 _).2 ⟨?_, Set.Subset.antisymm ?_ (aux_sym_9323 _ ?_)⟩, ⟨p, aux_sym_9323 _ sp rfl⟩, fun Y Z aux_sym_1371 aux_sym_7755 h => ?_⟩
    · convert ((n1 A X _ h_step_34903).2.2.1 _ (aux_sym_4070 _ c).1 (by rintro _ ⟨γ, x, rfl⟩; exact (aux_sym_4070 _ c).2 γ x)).1 using 1
      rw [← aux_sym_6198 _ sp]
      ext q
      constructor
      · rintro ⟨γ, x, t, ⟨y, -, _, rfl, z⟩, e⟩
        exact ⟨_, ⟨γ, x, rfl⟩, t, ⟨y, z⟩, e.symm⟩
      · rintro ⟨_, ⟨γ, x, rfl⟩, t, ⟨y, z⟩, e⟩
        exact ⟨γ, x, t, ⟨y, m t y, p, rfl, z⟩, e.symm⟩
    · rintro _ ⟨γ, x, _, ⟨δ, y, _, rfl, rfl⟩, rfl⟩
      exact ⟨γ * δ, Γ.mul_mem x y, _, rfl, (((ac _ hp).2 δ y).2 γ x).symm⟩
    · rintro _ ⟨γ, x, _, rfl, rfl⟩; exact am γ x _ hp
    · have k : ∀ Y, F.aux_sym_223 X h_step_15256 Y → p ∈ Y → F.aux_decl_279 a Γ {p} ⊆ Y := fun Y c h q ⟨γ, x, t, y, e⟩ =>
        ((aux_sym_7086 Y).1 c).2.subset ⟨γ, x, t, y ▸ h, e⟩
      exact (h (aux_sym_9323 _ sp rfl)).imp (k Y aux_sym_1371) (k Z aux_sym_7755)
  · have := ((n1 A' X' _ no).2.2.2.2 _ (aux_sym_4919.1 _ sY)).1
    rw [aux_sym_5730, ← h_step_5983, ← h_step_7786] at this
    exact this
end

end aux_sym_2832.aux_sym_220
