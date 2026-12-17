import Proofs.MvPolynomial.MvpolyMatrixDet28

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace aux_sym_7646.aux_sym_8701

namespace AuxNs794
variable {n : ℕ} {Z₀ Z Y₀ Y : AuxNs6851 n}

def up (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (h_step_49064 : AuxStruct121 n Y₀.M) (c₀ : AuxStruct121 n Z₀.M) (c : AuxStruct121 n Z.M) : AuxStruct121 n Y.M :=
  Ψ.symm.toOpenPartialHomeomorph.trans (h_step_49064.trans (c₀.symm.trans (Φ.toOpenPartialHomeomorph.trans c)))

theorem aux_eq_lem_5247 (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (h_step_49064 : AuxStruct121 n Y₀.M) (c₀ : AuxStruct121 n Z₀.M) (c : AuxStruct121 n Z.M) (y : Y.M) :
    up Φ Ψ h_step_49064 c₀ c y = c (Φ (c₀.symm (h_step_49064 (Ψ.symm y)))) := rfl

theorem aux_iff_lem_945 (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (h_step_49064 : AuxStruct121 n Y₀.M) (c₀ : AuxStruct121 n Z₀.M) (c : AuxStruct121 n Z.M) (y : Y.M) :
    y ∈ (up Φ Ψ h_step_49064 c₀ c).source ↔ Ψ.symm y ∈ h_step_49064.source ∧ h_step_49064 (Ψ.symm y) ∈ c₀.target ∧
      Φ (c₀.symm (h_step_49064 (Ψ.symm y))) ∈ c.source :=
  ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩, fun h => ⟨trivial, h.1, h.2.1, trivial, h.2.2⟩⟩

theorem aux_lem_7278 {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} {h_step_49064 : AuxStruct121 n Y₀.M} {c₀ : AuxStruct121 n Z₀.M} (c : AuxStruct121 n Z.M)
    {π₀ : Y₀.M → Z₀.M} {π : Y.M → Z.M} (h₀ : aux_sym_10408 π₀ h_step_49064 c₀) (h : ∀ y, π (Ψ y) = Φ (π₀ y)) : aux_sym_10408 π (up Φ Ψ h_step_49064 c₀ c) c := by
  intro y hy
  obtain ⟨h1, -, h3⟩ := (aux_iff_lem_945 Φ Ψ h_step_49064 c₀ c y).1 hy
  have e : Φ (c₀.symm (h_step_49064 (Ψ.symm y))) = π y := by
    rw [(h₀ _ h1).2, c₀.left_inv (h₀ _ h1).1, ← h, Ψ.apply_symm_apply]
  rw [aux_eq_lem_5247, e]
  exact ⟨e ▸ h3, rfl⟩

end AuxNs794

theorem aux_lem_6963 : AuxStruct12 → AuxNs6112 → auxDef_10383 → complexDef_252 := by
  intro _ aux_sym_2416 aux_sym_4648 n Z₀ B _ _ _ O Z Φ μ hm
  refine ⟨fun O' h h_step_27837 => ⟨h_step_27837, fun x s hs => ?_, fun t => hm.cls _, fun _ h_step_54887 => absurd h_step_54887 (Set.notMem_empty _)⟩, ?_⟩
  · obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc x s (h hs)
    obtain ⟨γ, hγ, hγ'⟩ := L.metric
    exact ⟨D ∩ Prod.snd ⁻¹' O', c₀, fun t => c ⟨t.1, h t.2⟩, φ,
      ⟨L.isOpen.inter (h_step_27837.preimage continuous_snd), fun q hq => ⟨(L.sub hq.1).1, hq.2⟩, L.fld_224, fun t => L.aux_sym_5811 _,
        L.smooth.mono Set.inter_subset_left, fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1,
        fun t y hq => L.eq ⟨t.1, h t.2⟩ y hq.1,
        ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => hγ' ⟨t.1, h t.2⟩ y hq.1⟩,
        fun t y v hq => L.aux_sym_2737 ⟨t.1, h t.2⟩ y v hq.1, fun _ h_step_54887 => absurd h_step_54887 (Set.notMem_empty _)⟩, hx, hD, hs⟩
  intro a Γ₀ Y₀ π₀ Ω₀ Γ Y π Ω Ψ h_step_9248 aux_sym_5928 hΨ
  refine ⟨hm.isOpen, fun y₀ s hs => ?_,
    fun t => (aux_sym_4648 n a (Z t) (Γ t) (Y t) (π t) (Ω t) (aux_sym_5928 t t.2) Z₀ Γ₀ Y₀ π₀ Ω₀ (Φ t) (Ψ t) h_step_9248 (hΨ t)).2.1 (hm.cls t),
    fun _ h_step_54887 => absurd h_step_54887 (Set.notMem_empty _)⟩
  obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc (π₀ y₀) s hs
  obtain ⟨γ, hγ, hγ'⟩ := L.metric
  have l₀ := aux_sym_2416 n a Z₀ Γ₀ Y₀ π₀ Ω₀ h_step_9248
  obtain ⟨h_step_49064, hy₀, u₀⟩ := l₀.2.2.1 c₀ y₀ hx
  have l := fun t : O => (aux_sym_2416 n a (Z t) (Γ t) (Y t) (π t) (Ω t) (aux_sym_5928 t t.2)).2.2.2.1 _ _ (AuxNs794.aux_lem_7278 (c t) u₀ (hΨ t))
  have eq : ∀ (t : O) y, (y, t.1) ∈ D ∩ Prod.fst ⁻¹' h_step_49064.target →
      Ψ t (h_step_49064.symm y) ∈ (AuxNs794.up (Φ t) (Ψ t) h_step_49064 c₀ (c t)).source ∧
        AuxNs794.up (Φ t) (Ψ t) h_step_49064 c₀ (c t) (Ψ t (h_step_49064.symm y)) = φ (y, t) := by
    intro t y hq
    have hy : y ∈ h_step_49064.target := hq.2
    rw [AuxNs794.aux_iff_lem_945, AuxNs794.aux_eq_lem_5247, (Ψ t).symm_apply_apply, h_step_49064.right_inv hy]
    exact ⟨⟨h_step_49064.map_target hy, (L.sub hq.1).1, (L.eq t y hq.1).1⟩, (L.eq t y hq.1).2⟩
  have tg := fun (t : O) y (hq : (y, t.1) ∈ D ∩ Prod.fst ⁻¹' h_step_49064.target) => (l t).2.1 (φ (y, t))
    ((eq t y hq).2 ▸ (AuxNs794.up (Φ t) (Ψ t) h_step_49064 c₀ (c t)).map_source (eq t y hq).1)
  refine ⟨D ∩ Prod.fst ⁻¹' h_step_49064.target, h_step_49064, fun t => AuxNs794.up (Φ t) (Ψ t) h_step_49064 c₀ (c t), φ,
    ⟨L.isOpen.inter (h_step_49064.open_target.preimage continuous_fst), fun q hq => ⟨hq.2, (L.sub hq.1).2⟩,
      (l₀.2.2.2.1 _ _ u₀).1 L.fld_224, fun t => (l t).1 (L.aux_sym_5811 t), L.smooth.mono Set.inter_subset_left,
      fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1, eq, ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => ?_⟩,
      fun t y v hq => ?_, fun _ h_step_54887 => absurd h_step_54887 (Set.notMem_empty _)⟩, hy₀, (u₀ y₀ hy₀).2 ▸ hD, h_step_49064.map_source hy₀⟩
  · obtain ⟨-, h1, h2, -⟩ := tg t y hq
    rw [← hγ' t y hq.1]
    unfold auxDef_9352
    rw [h2, (aux_sym_5928 t t.2).g, h1]
  · obtain ⟨-, h1, h2, h3⟩ := tg t y hq
    obtain ⟨X, hX, hX'⟩ := L.aux_sym_2737 t y v hq.1
    refine ⟨X, ?_, hX'⟩
    rw [hX]
    unfold auxDef_3530
    rw [h2, h3, Function.comp_apply, h1]

end aux_sym_7646.aux_sym_8701
