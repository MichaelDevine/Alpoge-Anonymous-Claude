import Proofs.MvPolynomial.MvpolyMatrixRingHomIff4
import Proofs.Complex.ComplexSubset2
import Proofs.Complex.SubgroupComplexIUnion2

set_option autoImplicit false
noncomputable section
namespace AuxNs893.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial aux_sym_2832 aux_sym_2832.aux_sym_220
variable {A A' κ : Type} [Fintype κ] {X : Set A} {X' : Set A'} {θ : A' → κ → ℂ} {σ : A → A'}

section
variable {𝓕 : Set (A → ℂ)} {𝓕' : Set (A' → ℂ)} {φ : Set A → Set A'} (h : K.ComplexNs2.AuxNs327 X 𝓕 X' 𝓕' φ) {h_step_11405 : Set A' → Prop}
include h
theorem aux_subset_lem_174 {W S : Set A} (aux_sym_3954 : F.aux_sym_223 X 𝓕 W) (cS : F.aux_sym_223 X 𝓕 S)
    (l : IsLeast {S' | h_step_11405 S' ∧ φ W ⊆ S'} (φ S)) : IsLeast {S | (F.aux_sym_223 X 𝓕 S ∧ h_step_11405 (φ S)) ∧ W ⊆ S} S :=
  ⟨⟨⟨cS, l.1.1⟩, K.ComplexNs2.aux_sym_169 h aux_sym_3954 cS l.1.2⟩, fun _ x => K.ComplexNs2.aux_sym_169 h cS x.1.1 (l.2 ⟨x.1.2, K.ComplexNs2.mono h x.2⟩)⟩
theorem aux_lem_26232 (no : F.AuxStruct322 X' 𝓕') (aux_sym_4919 : F.auxDef_10868 X' 𝓕' h_step_11405) (h_step_34903 : F.AuxStruct322 X 𝓕)
    (h_step_7787 : F.auxDef_10868 X 𝓕 fun S => F.aux_sym_223 X 𝓕 S ∧ h_step_11405 (φ S)) (sY : h_step_11405 (φ X)) {V W : Set A} (aux_sym_3048 : F.aux_sym_223 X 𝓕 V)
    (o : F.auxDef_1201 X 𝓕 (fun S => F.aux_sym_223 X 𝓕 S ∧ h_step_11405 (φ S)) V W) : F.auxDef_1201 X' 𝓕' h_step_11405 (φ V) (φ W) := by
  have aux_sym_3724 : ∀ W, F.auxDef_14139 X 𝓕 W →
      F.aux_sym_3781 X' 𝓕' h_step_11405 (φ W) = F.aux_sym_3781 X 𝓕 (fun S => F.aux_sym_223 X 𝓕 S ∧ h_step_11405 (φ S)) W := fun W s => by
    obtain ⟨S', l⟩ := aux_sym_4919.2 _ ((K.ComplexNs2.aux_iff_lem_26 h s.1).1 s)
    obtain ⟨S, c, rfl⟩ := K.ComplexNs2.aux_lem_245 h (aux_sym_4919.1 _ l.1.1).1 (l.2 ⟨sY, (K.ComplexNs2.aux_sym_4418 h s.1).2⟩)
    unfold F.aux_sym_3781
    rw [K.ComplexNs2.aux_eq_lem_13040 no.bdd aux_sym_4919.1 l, K.ComplexNs2.aux_eq_lem_13040 h_step_34903.bdd h_step_7787.1 (aux_subset_lem_174 h s.1 c l), K.ComplexNs2.aux_lem_552 h c,
      K.ComplexNs2.aux_lem_552 h s.1]
  refine ⟨(K.ComplexNs2.aux_iff_lem_26 h o.1.1).1 o.1, K.ComplexNs2.mono h o.2.1, fun W' x y z => ?_⟩
  obtain ⟨W₁, c, rfl⟩ := K.ComplexNs2.aux_lem_245 h x.1 (z.trans (K.ComplexNs2.aux_sym_4418 h aux_sym_3048).2)
  have s := (K.ComplexNs2.aux_iff_lem_26 h c).2 x
  rw [aux_sym_3724 W o.1, aux_sym_3724 W₁ s]
  exact o.2.2 W₁ s ((K.ComplexNs2.aux_sym_10564 h o.1.1 c).2 y) (K.ComplexNs2.aux_sym_169 h c aux_sym_3048 z)
end

def complexDef_509 (X : Set A) (X' : Set A') (θ : A' → κ → ℂ) (σ : A → A') (h_step_11405 : Set A' → Prop) (h_step_15256 : Set (A → ℂ))
    (h_step_34394 : Set A → Prop) (R : A → A → Prop) (𝒟 : Set (Set A)) : Prop := ∀ V, F.aux_sym_223 X h_step_15256 V →
  F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) V ∧ ∀ W₀, F.auxDef_1201 X h_step_15256 h_step_34394 V W₀ →
    (∃ W', F.auxDef_1201 X' (F.aux_sym_4243 θ) h_step_11405 (up X' θ σ V) W' ∧ W₀ = aux_decl_443 R {p ∈ X | σ p ∈ W'} ∧ ∀ D ∈ 𝒟,
      IsLeast {S | h_step_11405 S ∧ W' ⊆ S} (up X' θ σ D) → IsLeast {S | h_step_34394 S ∧ W₀ ⊆ S} (aux_decl_443 R D)) ∧
    ∀ p ∈ W₀, ∃ W', F.auxDef_1201 X' (F.aux_sym_4243 θ) h_step_11405 (up X' θ σ V) W' ∧ σ p ∈ W' ∧ F.dim X' (F.aux_sym_4243 θ) W' = F.dim X h_step_15256 W₀

theorem aux_sym_2314 (n1 : F.aux_sym_10678) (aux_sym_3657 : F.aux_sym_5953) (tr : auxDef_13267) {G : Type} [Group G] {a : G → A → A}
    {Γ : Subgroup G} {h_step_11405 : Set A' → Prop} {h_step_15256 : Set (A → ℂ)} {h_step_34394 : Set A → Prop} {R : A → A → Prop}
    (no : F.AuxStruct322 X' (F.aux_sym_4243 θ)) (aux_sym_4919 : F.auxDef_10868 X' (F.aux_sym_4243 θ) h_step_11405)
    (ne : ∀ T ∈ X', θ T ≠ 0) (m : ∀ p ∈ X, σ p ∈ X') (sY : h_step_11405 (up X' θ σ X))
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
    complexDef_509 X X' θ σ h_step_11405 h_step_15256 h_step_34394 R 𝒟 := by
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
  have hy : K.ComplexNs2.AuxNs327 X (F.aux_sym_4243 fun p => θ (σ p)) X' (F.aux_sym_4243 θ) (up X' θ σ) := K.ComplexNs2.AuxNs327.mk
    (fun W W₁ => by ext T; simp only [up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [up]) ⟨fun W c => ⟨aux_lem_20289 aux_sym_2906 c, aux_sym_2578 W (aux_sym_840 c)⟩, fun W c W₁ c₁ e => by rw [← aux_sym_1904 W c, e, aux_sym_1904 W₁ c₁],
      fun W' c => ⟨_, aux_decl_44 m c.1, aux_eq_lem_127 m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := aux_decl_44 m (no.union _ _ (aux_lem_20289 aux_sym_2906 c) (aux_lem_20289 aux_sym_2906 c₁))
      simp only [Set.mem_union, and_or_left, Set.ofPred_or] at this
      rwa [aux_sym_1904 W c, aux_sym_1904 W₁ c₁] at this)
    (by simpa using aux_decl_44 m no.empty) (aux_sym_8599 _)
  obtain ⟨h_step_34903, h_step_7787, -, -⟩ := tr A A' X (F.aux_sym_4243 fun p => θ (σ p))
    (fun S => F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) S ∧ h_step_11405 (up X' θ σ S)) X' _ h_step_11405 (up X' θ σ) no aux_sym_4919 ⟨aux_sym_8599 _, sY⟩
    hy.U hy.e hy.B hy.Uc hy.c0 fun _ => Iff.rfl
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
  intro V aux_sym_3048
  refine ⟨((aux_sym_7086 V).1 aux_sym_3048).1, fun W₀ o => ?_⟩
  obtain ⟨⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩, aux_sym_4648⟩ := aux_sym_3620.aux_sym_779.aux_eq_lem_1774
    (aux_sym_1043 := fun S => F.aux_sym_223 X (F.aux_sym_4243 fun p => θ (σ p)) S ∧ h_step_11405 (up X' θ σ S)) (h_step_11405 := h_step_34394) aux_sym_7086 n1 h_step_34903 ac aux_sym_4070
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
        exact ⟨D, hD, by rw [e, hs D (dX D hD).1, ← aux_sym_6198 D (dX D hD).1, ← e', aux_sym_1904 S c]⟩⟩) h_step_7787 aux_sym_3048 o
  have tr := fun W => aux_lem_26232 hy no aux_sym_4919 h_step_34903 h_step_7787 sY ((aux_sym_7086 V).1 aux_sym_3048).1 (W := W)
  refine ⟨⟨_, tr W aux_sym_3055, by rw [aux_sym_1904 W aux_sym_3055.1.1, hs W (aux_sym_840 aux_sym_3055.1.1), aux_sym_2416], fun D hD h => ?_⟩, fun p hp => ?_⟩
  · have c := (aux_sym_4919.1 _ h.1.1).1
    have e := aux_eq_lem_127 m c (aux_sym_2578 D (dX D hD).1)
    rw [hs D (dX D hD).1, ← aux_sym_6198 D (dX D hD).1]
    exact aux_sym_9490 _ (aux_subset_lem_174 hy aux_sym_3055.1.1 (aux_decl_44 m c) (by rwa [e]))
  · obtain ⟨W, x, y, z⟩ := aux_sym_4648 p hp
    exact ⟨_, tr W x, (aux_lem_25174 m x.1.1 (aux_sym_840 x.1.1 y)).2 y, (K.ComplexNs2.aux_lem_552 hy x.1.1).symm.trans z⟩
end AuxNs893.aux_sym_220
