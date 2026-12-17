module
public import Proofs.General.AuxLemmas259
public import Proofs.Prime.RingHomAlgHomSubfieldLe

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open Filter

theorem aux_lem_27185 : auxDef_2842 := by
  intro hG _ hL hN hV _ g M hM τ he hτ E _ _ x hx Θ hΘ
  obtain ⟨_, gen⟩ := hN g M hM τ he hτ E x hx
  have V := hV g M hM τ he hτ E x hx
  have aux_sym_7333 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (M : ℂ) ^ 2 := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ pow_ne_zero _ aux_sym_7333
  have hs : Tendsto (fun z : Unit → Fin g → ℂ => c • z) (residual _) (residual _) :=
    tendsto_residual_of_isOpenMap (continuous_const_smul c) (isOpenMap_smul₀ hc0)
  obtain ⟨z, ⟨ev, aux_sym_398, -⟩, aux_sym_6025, h_step_33668, -⟩ :=
    (dense_of_mem_residual ((gen Unit).and (hs.eventually (gen Unit)))).nonempty
  replace aux_sym_398 : AuxNs1041 τ x (z ()) (ev ()) := aux_sym_398 ()
  replace h_step_33668 : AuxNs1041 τ x (c • z ()) (aux_sym_6025 ()) := h_step_33668 ()
  have h_step_28744 : ∀ {w : Fin g → ℂ}, AuxNs5872 τ M w → AuxNs5872 τ M (c • w) := by
    rintro w ⟨n, rfl⟩
    refine ⟨fun j => (M : ℤ) ^ 2 * n j, ?_⟩
    rw [aux_sym_5201, aux_sym_5201, ← Matrix.mulVec_smul]
    congr 1
    ext j
    simp [hc]
    ring
  obtain ⟨T, hT⟩ : ∃ T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ y, T y = c • y () :=
    ⟨{ toFun := fun y => c • y ()
       map_add' := fun y y' => smul_add _ _ _
       map_smul' := fun a y => by
         simp only [Pi.smul_apply, RingHom.id_apply]
         exact smul_comm _ _ _ }, fun _ => rfl⟩
  have hper : ∀ y : Unit → Fin g → ℂ, (∀ j, AuxNs5872 τ M (y j)) → AuxNs5872 τ M (T y) := fun y hy => by
    rw [hT]
    exact h_step_28744 (hy ())
  have scale : ∀ {σ : ℂ ≃ₐ[aux_sym_7787] ℂ} {w w' : Fin g → ℂ}, AuxNs3684 τ M σ w w' → AuxNs3684 τ M σ (c • w) (c • w') := by
    intro σ w w' hm
    have key := hL g M hM τ he hτ g M τ Unit T hM he hτ hper σ (fun _ => w) (fun _ => w') fun _ => hm
    rwa [hT, hT] at key
  have hrange : ∀ y, aux_sym_6025 () y ∈ Set.range (ev ()) := fun y =>
    ((V _ _ aux_sym_398).2.2.2 _).2 fun σ hm => by
      have h1 := ((V _ _ h_step_33668).2.1 σ _).1 (scale hm)
      have h2 := (V _ _ h_step_33668).1 _ h1
      exact congrArg (fun f : E →ₐ[aux_sym_7787] ℂ => f y) h2
  obtain ⟨ν, hν⟩ := alg_hom_eq_lem_23 (ev ()) (aux_sym_6025 ()) hrange
  refine ⟨ν, fun a y => ?_⟩
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  obtain ⟨n, rfl⟩ : ∃ n : Fin g ⊕ Fin g → ℤ, (fun j => (n j : ZMod (M ^ 2))) = a :=
    ⟨fun j => (a j).val, funext fun j => by simp⟩
  have hva := hΘ.value n (z ()) (ev ()) aux_sym_398
  obtain ⟨σ, hσ⟩ := (hG E (ev ())).2 ((ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  have h_step_44511 : (σ : ℂ →ₐ[aux_sym_7787] ℂ).comp (ev ()) = (ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))) :=
    AlgHom.ext hσ
  have hm : AuxNs3684 τ M σ (z ()) (z () + aux_sym_5201 τ fun j => n j / M) := by
    refine ((V _ _ aux_sym_398).2.1 σ _).2 ?_
    rw [h_step_44511]
    exact hva
  have h1 := ((V _ _ h_step_33668).2.1 σ _).1 (scale hm)
  have h2 : AuxNs1041 τ x (c • (z () + aux_sym_5201 τ fun j => n j / M)) (aux_sym_6025 ()) := by
    refine ((V _ _ h_step_33668).2.2.1 _).2 ⟨fun j => -n j, ?_⟩
    have hsub : c • z () - c • (z () + aux_sym_5201 τ fun j => n j / M) = -(c • aux_sym_5201 τ fun j => n j / M) := by
      rw [smul_add]
      abel
    rw [hsub, aux_sym_5201, aux_sym_5201, ← Matrix.mulVec_smul, ← Matrix.mulVec_neg]
    congr 1
    ext j
    simp [hc]
    field_simp
  have h3 := (V _ _ h2).1 _ h1
  apply (ev ()).injective
  calc (ev ()) (Θ.t _ (ν y)) = σ (ev () (ν y)) := (hσ (ν y)).symm
    _ = σ (aux_sym_6025 () y) := by rw [hν]
    _ = aux_sym_6025 () y := congrArg (fun f : E →ₐ[aux_sym_7787] ℂ => f y) h3
    _ = ev () (ν y) := (hν y).symm

end aux_sym_5167.aux_sym_6953.Dual
