import Proofs.TensorLiouville.CoreArithmeticNs3214Det6

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace ProjectiveVarieties.CoreArithmeticNs3214

namespace CoreArithmeticNs416
variable {n : ℕ} {Z₀ Z Y₀ Y : MatrixLinearNs2890 n}

def up (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (h_step_hyp_55408 : ComplexAnalyticNs64 n Y₀.M) (c₀ : ComplexAnalyticNs64 n Z₀.M) (c : ComplexAnalyticNs64 n Z.M) : ComplexAnalyticNs64 n Y.M :=
  Ψ.symm.toOpenPartialHomeomorph.trans (h_step_hyp_55408.trans (c₀.symm.trans (Φ.toOpenPartialHomeomorph.trans c)))

theorem abs_eq_zero_of_inj_lem (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (h_step_hyp_55408 : ComplexAnalyticNs64 n Y₀.M) (c₀ : ComplexAnalyticNs64 n Z₀.M) (c : ComplexAnalyticNs64 n Z.M) (y : Y.M) :
    up Φ Ψ h_step_hyp_55408 c₀ c y = c (Φ (c₀.symm (h_step_hyp_55408 (Ψ.symm y)))) := rfl

theorem core_arithmetic_iff_lem_500 (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (h_step_hyp_55408 : ComplexAnalyticNs64 n Y₀.M) (c₀ : ComplexAnalyticNs64 n Z₀.M) (c : ComplexAnalyticNs64 n Z.M) (y : Y.M) :
    y ∈ (up Φ Ψ h_step_hyp_55408 c₀ c).source ↔ Ψ.symm y ∈ h_step_hyp_55408.source ∧ h_step_hyp_55408 (Ψ.symm y) ∈ c₀.target ∧
      Φ (c₀.symm (h_step_hyp_55408 (Ψ.symm y))) ∈ c.source :=
  ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩, fun h => ⟨trivial, h.1, h.2.1, trivial, h.2.2⟩⟩

theorem core_arithmetic_eq_lem_5634 {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} {h_step_hyp_55408 : ComplexAnalyticNs64 n Y₀.M} {c₀ : ComplexAnalyticNs64 n Z₀.M} (c : ComplexAnalyticNs64 n Z.M)
    {π₀ : Y₀.M → Z₀.M} {π : Y.M → Z.M} (h₀ : CoreArithmeticNs3786 π₀ h_step_hyp_55408 c₀) (h : ∀ y, π (Ψ y) = Φ (π₀ y)) : CoreArithmeticNs3786 π (up Φ Ψ h_step_hyp_55408 c₀ c) c := by
  intro y hy
  obtain ⟨h1, -, h3⟩ := (core_arithmetic_iff_lem_500 Φ Ψ h_step_hyp_55408 c₀ c y).1 hy
  have e : Φ (c₀.symm (h_step_hyp_55408 (Ψ.symm y))) = π y := by
    rw [(h₀ _ h1).2, c₀.left_inv (h₀ _ h1).1, ← h, Ψ.apply_symm_apply]
  rw [abs_eq_zero_of_inj_lem, e]
  exact ⟨e ▸ h3, rfl⟩

end CoreArithmeticNs416

theorem core_arithmetic_eq_lem_5370 : PolynomialRingsNs32 → CoreArithmeticNs3562 → IsTensorLiouvilleExistsPred58 → IsTensorLiouvilleMemPred6 := by
  intro _ complexAnalyticDef_38 complexAnalyticDef_66 n Z₀ B _ _ _ O Z Φ μ hm
  refine ⟨fun O' h h_eq_hyp_4800 => ⟨h_eq_hyp_4800, fun x s hs => ?_, fun t => hm.cls _, fun _ h_step_hyp_61992 => absurd h_step_hyp_61992 (Set.notMem_empty _)⟩, ?_⟩
  · obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc x s (h hs)
    obtain ⟨γ, hγ, hγ'⟩ := L.metric
    exact ⟨D ∩ Prod.snd ⁻¹' O', c₀, fun t => c ⟨t.1, h t.2⟩, φ,
      ⟨L.isOpen.inter (h_eq_hyp_4800.preimage continuous_snd), fun q hq => ⟨(L.sub hq.1).1, hq.2⟩, L.val_fld_474, fun t => L.artin_galois_prop_lem_1672 _,
        L.smooth.mono Set.inter_subset_left, fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1,
        fun t y hq => L.eq ⟨t.1, h t.2⟩ y hq.1,
        ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => hγ' ⟨t.1, h t.2⟩ y hq.1⟩,
        fun t y v hq => L.derivCoeffSumDef ⟨t.1, h t.2⟩ y v hq.1, fun _ h_step_hyp_61992 => absurd h_step_hyp_61992 (Set.notMem_empty _)⟩, hx, hD, hs⟩
  intro a Γ₀ Y₀ π₀ Ω₀ Γ Y π Ω Ψ h_step_hyp_10518 polynomial_rings_iff_lem_290 hΨ
  refine ⟨hm.isOpen, fun y₀ s hs => ?_,
    fun t => (complexAnalyticDef_66 n a (Z t) (Γ t) (Y t) (π t) (Ω t) (polynomial_rings_iff_lem_290 t t.2) Z₀ Γ₀ Y₀ π₀ Ω₀ (Φ t) (Ψ t) h_step_hyp_10518 (hΨ t)).2.1 (hm.cls t),
    fun _ h_step_hyp_61992 => absurd h_step_hyp_61992 (Set.notMem_empty _)⟩
  obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc (π₀ y₀) s hs
  obtain ⟨γ, hγ, hγ'⟩ := L.metric
  have l₀ := complexAnalyticDef_38 n a Z₀ Γ₀ Y₀ π₀ Ω₀ h_step_hyp_10518
  obtain ⟨h_step_hyp_55408, hy₀, u₀⟩ := l₀.2.2.1 c₀ y₀ hx
  have l := fun t : O => (complexAnalyticDef_38 n a (Z t) (Γ t) (Y t) (π t) (Ω t) (polynomial_rings_iff_lem_290 t t.2)).2.2.2.1 _ _ (CoreArithmeticNs416.core_arithmetic_eq_lem_5634 (c t) u₀ (hΨ t))
  have eq : ∀ (t : O) y, (y, t.1) ∈ D ∩ Prod.fst ⁻¹' h_step_hyp_55408.target →
      Ψ t (h_step_hyp_55408.symm y) ∈ (CoreArithmeticNs416.up (Φ t) (Ψ t) h_step_hyp_55408 c₀ (c t)).source ∧
        CoreArithmeticNs416.up (Φ t) (Ψ t) h_step_hyp_55408 c₀ (c t) (Ψ t (h_step_hyp_55408.symm y)) = φ (y, t) := by
    intro t y hq
    have hy : y ∈ h_step_hyp_55408.target := hq.2
    rw [CoreArithmeticNs416.core_arithmetic_iff_lem_500, CoreArithmeticNs416.abs_eq_zero_of_inj_lem, (Ψ t).symm_apply_apply, h_step_hyp_55408.right_inv hy]
    exact ⟨⟨h_step_hyp_55408.map_target hy, (L.sub hq.1).1, (L.eq t y hq.1).1⟩, (L.eq t y hq.1).2⟩
  have tg := fun (t : O) y (hq : (y, t.1) ∈ D ∩ Prod.fst ⁻¹' h_step_hyp_55408.target) => (l t).2.1 (φ (y, t))
    ((eq t y hq).2 ▸ (CoreArithmeticNs416.up (Φ t) (Ψ t) h_step_hyp_55408 c₀ (c t)).map_source (eq t y hq).1)
  refine ⟨D ∩ Prod.fst ⁻¹' h_step_hyp_55408.target, h_step_hyp_55408, fun t => CoreArithmeticNs416.up (Φ t) (Ψ t) h_step_hyp_55408 c₀ (c t), φ,
    ⟨L.isOpen.inter (h_step_hyp_55408.open_target.preimage continuous_fst), fun q hq => ⟨hq.2, (L.sub hq.1).2⟩,
      (l₀.2.2.2.1 _ _ u₀).1 L.val_fld_474, fun t => (l t).1 (L.artin_galois_prop_lem_1672 t), L.smooth.mono Set.inter_subset_left,
      fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1, eq, ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => ?_⟩,
      fun t y v hq => ?_, fun _ h_step_hyp_61992 => absurd h_step_hyp_61992 (Set.notMem_empty _)⟩, hy₀, (u₀ y₀ hy₀).2 ▸ hD, h_step_hyp_55408.map_source hy₀⟩
  · obtain ⟨-, h1, h2, -⟩ := tg t y hq
    rw [← hγ' t y hq.1]
    unfold convexMeasureDef_610
    rw [h2, (polynomial_rings_iff_lem_290 t t.2).g, h1]
  · obtain ⟨-, h1, h2, h3⟩ := tg t y hq
    obtain ⟨X, hX, hX'⟩ := L.derivCoeffSumDef t y v hq.1
    refine ⟨X, ?_, hX'⟩
    rw [hX]
    unfold convexMeasureDef_224
    rw [h2, h3, Function.comp_apply, h1]

end ProjectiveVarieties.CoreArithmeticNs3214
