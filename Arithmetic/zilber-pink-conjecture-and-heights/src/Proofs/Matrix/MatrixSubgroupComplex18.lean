import Proofs.Matrix.MatrixDetSubgroup7

set_option autoImplicit false
namespace AuxNs383.aux_sym_5538
open Matrix AuxNs383.AuxNs4960 Set
open aux_sym_9078 hiding aux_sym_223 auxDef_14139 aux_decl_20 dim aux_sym_3781 auxDef_1201 auxDef_7149 auxDef_13087 aux_sym_4531 AuxNs5216 AuxNs2025 aux_sym_8435
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → aux_sym_3628 g → aux_sym_3628 g} {j : G → aux_sym_3628 g → ℂ} {w : ℕ}

theorem aux_decl_282 (l1 : AuxNs382) (d : aux_sym_2482 𝔥 a j w) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_108 𝔥) : aux_sym_7570 𝔥 τ :=
  ⟨h.1, d.sp, h.2.elim fun Y u => (((l1 g).1 τ h.1).2.2.2.2 Y).1 u.2 ▸ u.1⟩

theorem aux_iff_lem_658 {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} :
    aux_sym_223 X 𝓕 W ↔ W ⊆ X ∧ ∀ τ ∈ X, τ ∉ W → ∃ f ∈ 𝓕, f τ ≠ 0 ∧ ∀ σ ∈ W, f σ = 0 :=
  ⟨fun ⟨T, t, e⟩ => ⟨fun _ u => (e.subset u).1, fun τ h n => by_contra fun c => n (e.superset ⟨h, fun f hf =>
    by_contra fun u => c ⟨f, t hf, u, fun σ v => (e.subset v).2 f hf⟩⟩)⟩,
  fun ⟨h1, h2⟩ => ⟨{f ∈ 𝓕 | ∀ σ ∈ W, f σ = 0}, fun _ u => u.1, Set.ext fun τ => ⟨fun u => ⟨h1 u, fun f v => v.2 τ u⟩,
    fun u => by_contra fun n => (h2 τ u.1 n).elim fun f v => v.2.1 (u.2 f ⟨v.1, v.2.2⟩)⟩⟩⟩

theorem aux_lem_16729 (d : aux_sym_2482 𝔥 a j w) (δ γ : G) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_108 𝔥) : a (δ * γ) τ = a δ (a γ τ) :=
  (((d.mul τ h).2 γ).2 δ).1
theorem aux_sym_2764 (d : aux_sym_2482 𝔥 a j w) (γ : G) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_108 𝔥) : a γ τ ∈ aux_sym_108 𝔥 := ((d.mul τ h).2 γ).1
theorem aux_lem_19507 (d : aux_sym_2482 𝔥 a j w) (γ : G) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_108 𝔥) : a γ⁻¹ (a γ τ) = τ := by
  rw [← aux_lem_16729 d _ _ h, inv_mul_cancel, (d.mul τ h).1]
theorem aux_eq_lem_10896 (d : aux_sym_2482 𝔥 a j w) (γ : G) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_108 𝔥) : a γ (a γ⁻¹ τ) = τ := by
  rw [← aux_lem_16729 d _ _ h, mul_inv_cancel, (d.mul τ h).1]
theorem aux_lem_24490 (d : aux_sym_2482 𝔥 a j w) {Γ : Subgroup G} {W : Set (aux_sym_3628 g)} (h : W ⊆ aux_sym_108 𝔥) :
    aux_decl_279 a Γ W = W ↔ ∀ γ ∈ Γ, ∀ τ ∈ W, a γ τ ∈ W :=
  ⟨fun e γ u τ v => e.subset ⟨γ, u, τ, v, rfl⟩, fun e => Subset.antisymm (fun _ ⟨γ, u, τ, v, x⟩ => x ▸ e γ u τ v)
    fun τ v => ⟨1, Γ.one_mem, τ, v, (d.mul τ (h v)).1.symm⟩⟩

theorem aux_lem_4905 (l1 : AuxNs382) (aux_sym_9088 : AuxNs5361) (aux_sym_3657 : F.aux_sym_5953) : auxDef_5578 := by
  intro aux_sym_8374 aux_sym_554 aux_sym_772 aux_sym_2804 g 𝔥 G _ a j w G₀ M 𝒯 st Γ hΓ W
  classical
  have d := st.aux_sym_10990
  refine ⟨fun h => ?_, fun ⟨h, hs⟩ => ?_⟩ <;> obtain ⟨h1, h2⟩ := aux_iff_lem_658.1 h
  · refine ⟨aux_iff_lem_658.2 ⟨h1, fun τ hτ n => ?_⟩, (aux_lem_24490 d h1).2 fun γ u τ v => by_contra fun n => ?_⟩
    · obtain ⟨f, ⟨k, f1⟩, f2, aux_sym_2616⟩ := h2 τ hτ n
      obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := st.aux_sym_5190
      obtain ⟨T, t1, t2⟩ := hB.aux_sym_4076 τ hτ.1
      obtain ⟨e, b, e0, r⟩ := aux_sym_554 g 𝔥 G a j w G₀ M 𝒯 st f ⟨k, f1.holo, fun γ u => f1.inv γ (hΓ u), f1.aux_sym_6938⟩ T t1
      obtain ⟨aux_sym_10648, e1, -⟩ := (aux_sym_9088 g τ).2.1 𝔥 (aux_decl_282 l1 d hτ)
      have c := aux_sym_8374 g M 𝒯 st.aux_sym_5190 𝔥 τ aux_sym_10648 b _ (e1 ▸ r)
      rw [← e1] at c
      obtain ⟨f', u1, aux_sym_8753, aux_sym_10939⟩ := (aux_iff_lem_658.1 c).2 τ hτ fun u => mul_ne_zero t2 (pow_ne_zero e f2) u.2
      exact ⟨f', u1, aux_sym_8753, fun σ v => aux_sym_10939 σ ⟨h1 v, mul_eq_zero_of_right _ ((pow_eq_zero_iff e0.ne').2 (aux_sym_2616 σ v))⟩⟩
    · obtain ⟨f, ⟨k, f1⟩, f2, aux_sym_2616⟩ := h2 _ (aux_sym_2764 d γ (h1 v)) n
      exact f2 ((f1.inv γ u τ (h1 v)).trans (mul_eq_zero_of_right _ (aux_sym_2616 τ v)))
  refine aux_iff_lem_658.2 ⟨h1, fun τ hτ n => ?_⟩
  obtain ⟨Λ, aux_sym_4494, -, hΛ⟩ := aux_sym_772 g 𝔥 G a j w G₀ M 𝒯 st
  obtain ⟨s, hq⟩ : ∃ s : Finset Γ, ∀ γ : Γ, ∃ γ' ∈ s, (QuotientGroup.mk γ'.1⁻¹ : G ⧸ Λ) = QuotientGroup.mk γ.1⁻¹ :=
    ⟨(toFinite (univ : Set (G ⧸ Λ))).toFinset.image (Function.invFun fun γ : Γ => (QuotientGroup.mk γ.1⁻¹ : G ⧸ Λ)),
      fun γ => ⟨_, Finset.mem_image_of_mem _ ((Finite.mem_toFinset _).2 (mem_univ _)), Function.invFun_eq
        (f := fun γ : Γ => (QuotientGroup.mk γ.1⁻¹ : G ⧸ Λ)) ⟨γ, rfl⟩⟩⟩
  obtain ⟨h, u1, aux_sym_8753, aux_sym_10939⟩ := ((aux_sym_3657 _ _ (aux_sym_108 𝔥) (aux_sym_9136 M)).1 W h).2.2 (s.image fun γ => a γ.1 τ) fun σ v => by
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 v
    exact ⟨aux_sym_2764 d _ hτ, fun u => n (aux_lem_19507 d γ.1 hτ ▸ (aux_lem_24490 d h1).1 hs _ (Γ.inv_mem γ.2) _ u)⟩
  obtain ⟨f, ⟨k, f1⟩, f2⟩ := hΛ h u1
  obtain ⟨f', v1, v2⟩ := (aux_sym_2804 g 𝔥 G a j w d Λ f ⟨k, f1⟩).2 aux_sym_4494 Γ
  refine ⟨f', v1, fun z => ?_, fun σ v => (v2 σ (h1 v)).2 ⟨1, Γ.one_mem, by
    rw [(d.mul σ (h1 v)).1]; exact (f2 σ (h1 v)).2 (aux_sym_8753 σ v)⟩⟩
  obtain ⟨γ, x1, aux_sym_9368⟩ := (v2 τ hτ).1 z
  obtain ⟨γ', aux_sym_2778, y2⟩ := hq ⟨γ, x1⟩
  have := f1.inv _ (QuotientGroup.eq.1 y2) _ (aux_sym_2764 d γ hτ)
  rw [aux_sym_9368, mul_zero, ← aux_lem_16729 d _ _ hτ, inv_inv, inv_mul_cancel_right] at this
  exact aux_sym_10939 _ (Finset.mem_image_of_mem _ aux_sym_2778) ((f2 _ (aux_sym_2764 d _ hτ)).1 this)

end AuxNs383.aux_sym_5538
