import Proofs.IntermediateField.IntermediateFieldValuationDerivationDefs3

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

section

variable {F F' W W' : Type} [Field F] [Field F'] [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F' W']
  {V : ValuationSubring F} {V' : ValuationSubring F'} {S S' : Set W} {a a' c : F} {s w : W}

theorem aux_sym_1381 (a : F) (h : s ∈ S) : a • s ∈ aux_sym_251 V a S := Submodule.subset_span ⟨s, h, rfl⟩

theorem mem_of_submodule_lem_78 {U : Submodule V W} (ha : a ≠ 0) (hc : c / a ∈ V) (h : a • s ∈ U) : c • s ∈ U := by
  have := aux_lem_24988 hc h
  rwa [smul_smul, div_mul_cancel₀ _ ha] at this

theorem aux_mem_lem_2274 (ha : a ≠ 0) (hc : c / a ∈ V) (h : s ∈ S) : c • s ∈ aux_sym_251 V a S := mem_of_submodule_lem_78 ha hc (aux_sym_1381 a h)

theorem aux_sym_2810 {U : Submodule V W} (h : ∀ s ∈ S, a • s ∈ U) : aux_sym_251 V a S ≤ U :=
  Submodule.span_le.2 <| by
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs

theorem aux_lem_29261 (h : S ⊆ S') : aux_sym_251 V a S ≤ aux_sym_251 V a S' := aux_sym_2810 fun _ hs => aux_sym_1381 a (h hs)

theorem aux_le_lem_4439 (ha : a' ≠ 0) (hc : a / a' ∈ V) : aux_sym_251 V a S ≤ aux_sym_251 V a' S := aux_sym_2810 fun _ hs => aux_mem_lem_2274 ha hc hs

theorem aux_lem_15438 : aux_sym_251 V 1 S = .span V S := by simp [aux_sym_251]

theorem aux_eq_lem_14453 : aux_sym_251 V a (insert s S) = aux_sym_251 V a {s} ⊔ aux_sym_251 V a S := by
  rw [aux_sym_251, aux_sym_251, aux_sym_251, ← Submodule.span_union, ← Set.image_union, Set.singleton_union]

theorem aux_mem_lem_23 (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    {U : Submodule V' W'} (h : ∀ s ∈ S, T s ∈ U) (hw : w ∈ Submodule.span V S) : T w ∈ U := by
  induction hw using Submodule.span_induction with
  | mem s hs => exact h s hs
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
  | smul e x _ hx => exact (hT e x).symm ▸ aux_lem_24988 (hV e e.2) hx

theorem aux_mem_lem_1601 [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, T s ∈ U)
    (hw : w ∈ Submodule.span V S) : T w ∈ U :=
  aux_mem_lem_23 (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul h hw

theorem mem_of_submodule_linear_map_lem_17 [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, a • T s ∈ U)
    (hw : w ∈ aux_sym_251 V a S) : T w ∈ U :=
  aux_mem_lem_1601 T (by rintro _ ⟨s, hs, rfl⟩; exact (T.map_smul a s).symm ▸ h s hs) hw

theorem mem_of_submodule_lem_11 {U : Submodule V W} (c : F) (h : ∀ s ∈ S, c • s ∈ U) (hw : w ∈ Submodule.span V S) : c • w ∈ U :=
  aux_mem_lem_1601 (c • (LinearMap.id : W →ₗ[F] W)) h hw

theorem mem_of_submodule_lem_21 {U : Submodule V W} (c : F) (h : ∀ s ∈ S, (c * a) • s ∈ U) (hw : w ∈ aux_sym_251 V a S) : c • w ∈ U :=
  mem_of_submodule_lem_11 c (by rintro _ ⟨s, hs, rfl⟩; exact (smul_smul c a s).symm ▸ h s hs) hw

theorem mem_of_ring_hom_lem_34 (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    (c : F') {S' : Set W'} (h : ∀ s ∈ S, T s ∈ S') (hw : w ∈ aux_sym_251 V a S) : c • T w ∈ aux_sym_251 V' (c * σ a) S' :=
  mem_of_submodule_lem_21 c (a := σ a) (fun _ hs => aux_sym_1381 _ hs) <| aux_mem_lem_23 σ hV T hT
    (by rintro _ ⟨s, hs, rfl⟩; exact (hT a s).symm ▸ aux_sym_1381 _ (h s hs)) hw

end

theorem Loc.map {Ω F F' : Type} [Field Ω] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] {ρ ρ' N : ℕ}
    {V : ValuationSubring F} {V' : ValuationSubring F'} {κ : Fin ρ → Ω} {κ' : Fin ρ' → Ω} {E G G' : Set (aux_sym_5458 F ρ)}
    {E₁ H H' : Set (aux_sym_5458 F' ρ')} {Λ : Set (F × F)} {Λ' : Set (F' × F')} {p l : aux_sym_5458 F ρ} {u ξ z m : F}
    (h : Loc V N κ E G G' Λ p l u ξ z m) (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : aux_sym_5458 F ρ →+ aux_sym_5458 F' ρ')
    (hT : ∀ (a : F) w, T (a • w) = σ a • T w) (h2 : ∀ g, (T g).2 = σ g.2)
    (hκ : ∀ g, aux_sym_7793 κ' (T g) = Prod.map σ σ (aux_sym_7793 κ g)) (c : F') (hE : ∀ e ∈ E, T e ∈ E₁)
    (hΛ : ∀ ω ∈ Λ, Prod.map σ σ ω ∈ Λ') (hG : ∀ g ∈ H, g ∈ aux_sym_251 V' c (T '' G))
    (hG' : Submodule.span V' H' = aux_sym_251 V' c (T '' G')) :
    Loc V' N κ' E₁ H H' Λ' (T p) (T l) (c * σ u) (σ ξ) (σ z) (σ m) := by
  have pr : ∀ (c : F') (a : F) ω, ω ∈ aux_sym_251 V a Λ → c • Prod.map σ σ ω ∈ aux_sym_251 V' (c * σ a) Λ' := fun c a ω hω =>
    mem_of_ring_hom_lem_34 σ hV (σ.toAddMonoidHom.prodMap σ.toAddMonoidHom) (fun a w => by ext <;> simp) c hΛ hω
  have e : c * σ u * σ ξ = c * σ (u * ξ) := by rw [map_mul, mul_assoc]
  refine ⟨hV _ h.aux_sym_6817, by simpa using hV _ h.aux_sym_5578, by simpa using hV _ h.mm, by rw [h2, h.one, map_one],
    fun g hg => ?_, fun g hg => ?_, by simpa [hκ] using pr 1 _ _ h.aux_sym_5854, fun v aux_sym_6589 => ?_, ?_⟩
  · refine mem_of_submodule_linear_map_lem_17 (LinearMap.id - (LinearMap.snd F' _ _).smulRight (T l)) ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    have := mem_of_ring_hom_lem_34 σ hV T hT c (S' := insert (σ z • T p) E₁) ?_ (h.sec g hg)
    · simpa [e, hT, h2] using this
    · rintro _ (rfl | hs)
      · exact Or.inl (hT _ _)
      · exact Or.inr (hE _ hs)
  · refine mem_of_submodule_linear_map_lem_17 (linearMapFinsetDef_5 κ') ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    rw [aux_eq_lem_9958, hκ, e]
    exact pr _ _ _ (h.log g hg)
  · refine aux_sym_2810 ?_ (hG' ▸ Submodule.subset_span aux_sym_6589)
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub g hg)
    rw [map_add, smul_add, e]
    exact Submodule.add_mem_sup (mem_of_ring_hom_lem_34 σ hV T hT c (by simp) hy) (mem_of_ring_hom_lem_34 σ hV T hT c hE hy')
  · obtain ⟨y, hy, y', hy', hp⟩ := Submodule.mem_sup.1 h.gen
    rw [mul_smul, ← hT, ← hp, map_add, smul_add, e, hG']
    refine Submodule.add_mem_sup ?_ (mem_of_ring_hom_lem_34 σ hV T hT c hE hy')
    simpa using mem_of_ring_hom_lem_34 σ hV T hT c (a := 1) (fun s hs => Set.mem_image_of_mem T hs) (aux_lem_15438.ge hy)

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
