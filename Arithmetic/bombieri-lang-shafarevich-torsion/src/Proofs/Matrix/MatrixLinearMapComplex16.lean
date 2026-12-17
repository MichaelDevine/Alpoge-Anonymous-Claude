import Proofs.Measure.MeasurableMeasureIntegral32
import Proofs.Matrix.MatrixLinearMapComplexEq5

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_13802 : AuxStruct228 → continuousDef_5 → complexDef_235 → matrixLinearMapComplexDef_2 → auxDef_7346 := by
  intro h v2 v3 h_step_13632 n V _ _ _ G Z₀ B _ _ _ O Z Φ μ 𝓢 hm t₀ ht₀ K₁ r b₁ h_step_38398 v₀
  classical
  obtain ⟨K₀⟩ := (h.aux_sym_3143 n V G Z₀).1
  obtain ⟨K, rfl⟩ : ∃ K : ∀ t, AuxNs400 G (Z t), K t₀ = K₁ :=
    ⟨Function.update (fun t => (h.aux_sym_3143 n V G (Z t)).1.some) t₀ K₁, Function.update_self ..⟩
  have hV := h.aux_sym_9435 n Z₀ B O Z Φ μ 𝓢 hm
  have he : ∀ t, ∃ e : (K t).S →L[ℂ] K₀.S, ∀ ht : t ∈ O, auxDef_10329 K₀ (K t) (Φ ⟨t, ht⟩) e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.aux_sym_3199 n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  have aux_sym_7719 : ∀ t, ∃ e : K₀.S →L[ℂ] (K t).S, ∀ ht : t ∈ O, auxDef_10329 (K t) K₀ (Φ ⟨t, ht⟩).symm e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.aux_sym_3199 n V G Z₀ K₀ (Z t) (K t) (Φ ⟨t, ht⟩).symm
        ((h.aux_sym_918 n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 (hV ⟨t, ht⟩).1).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose e he using he
  choose e' aux_sym_7719 using aux_sym_7719
  have hp : ∀ t : O, auxDef_10329 K₀ (K t) (Φ t) (e t) ∧ auxDef_10329 (K t) K₀ (Φ t).symm (e' t) := fun t => ⟨he t t.2, aux_sym_7719 t t.2⟩
  have aux_sym_8905 : ∀ t, (K t).P.auxDef_9438 := fun t => ((h.aux_sym_3143 n V G (Z t)).2 (K t)).1
  obtain ⟨h_step_39611, b₀, h_step_35887⟩ := (h.aux_sym_3143 n V G Z₀).2 K₀
  have iso : ∀ t ∈ O, (K t).P.ComplexStruct K₀.P (e t) (e' t) := fun t ht =>
    (h.aux_sym_7320 n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (aux_sym_7719 t ht)).1
  have tr := fun t (ht : t ∈ O) (r : ℕ) (b : Fin r → Completion (K t).S) (fr : (K t).P.AuxNs564 b) =>
    h.aux_sym_5200 (K t).S (K t).P K₀.S K₀.P (e t) (e' t) r K₀.aux_sym_332 b b₀ (aux_sym_8905 t) h_step_39611 (iso t ht) fr h_step_35887
  have aux_sym_1211 := fun t (ht : t ∈ O) v => h.K1 n V G (Z t) (K t) (μ t v) ((hV ⟨t, ht⟩).2.1 v)
  obtain rfl : r = K₀.aux_sym_332 := (tr t₀ ht₀ r b₁ h_step_38398).1
  have hb : ∀ t, ∃ b : Fin K₀.aux_sym_332 → Completion (K t).S, t ∈ O → (K t).P.AuxNs564 b := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨-, b, fr⟩ := (h.aux_sym_3143 n V G (Z t)).2 (K t)
      have e1 := (tr t ht _ b fr).1
      generalize (K t).aux_sym_332 = k at b fr e1
      subst e1
      exact ⟨b, fun _ => fr⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose b' fr' using hb
  obtain ⟨b, rfl, fr⟩ : ∃ b : ∀ t, Fin K₀.aux_sym_332 → Completion (K t).S, b t₀ = b₁ ∧ ∀ t ∈ O, (K t).P.AuxNs564 (b t) := by
    refine ⟨Function.update b' t₀ b₁, Function.update_self .., fun t ht => ?_⟩
    by_cases q : t = t₀
    · subst q
      rw [Function.update_self]
      exact h_step_38398
    · rw [Function.update_of_ne q]
      exact fr' t ht
  have hx : ∀ t, ∃ l : B →ₗ[ℂ] (K t).S →L[ℂ] (K t).S, t ∈ O → ∀ v, l v = (K t).aux_sym_1211 (μ t v) := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨l, hl⟩ := AuxNs713.aux_lem_3363 (fun v => (K t).aux_sym_1211 (μ t v)) fun a v w => by
        refine (h.AuxNs4719 n V G (Z t) (K t)).2.1 _ _ fun s x => ?_
        have h1 := (aux_sym_1211 t ht v).1 s x
        have h2 := (aux_sym_1211 t ht w).1 s x
        have h3 := AuxNs713.eq_of_complex_norm_lem_5 G a _ _ _ ((hV ⟨t, ht⟩).2.2 a v w x)
        dsimp only at h1 h2 h3 ⊢
        rw [h3, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, Pi.add_apply,
          Pi.smul_apply, h1, h2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose l hl using hx
  have hθ : ∀ t ∈ O, ∀ v, (auxDef_10385 (b t) ∘ₗ l t) v = auxDef_10385 (b t) ((K t).aux_sym_1211 (μ t v)) := fun t ht v => by
    rw [LinearMap.comp_apply, hl t ht v]
  have aux_sym_425 : ComplexInnerProdDerivStruct O (fun t => (K t).P) (fun t v => (K t).aux_sym_1211 (μ t v)) (fun t v => (K t).complexDef_100 (μ t v)) K₀.P e e' :=
    ⟨hm.isOpen, h_step_39611, fun t _ => aux_sym_8905 t, iso,
      fun t ht => h.aux_sym_2948 n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (aux_sym_7719 t ht) (hm.cls ⟨t, ht⟩),
      v2 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp, fun t ht v => (aux_sym_1211 t ht v).2.2.2.1, fun t ht v => (aux_sym_1211 t ht v).2.2.2.2.1,
      v3 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp⟩
  have aux_sym_5201 := h.AuxNs6644 B K₀.S K₀.P O (fun t => (K t).S) (fun t => (K t).P) (fun t v => (K t).aux_sym_1211 (μ t v))
    (fun t v => (K t).complexDef_100 (μ t v)) e e' K₀.aux_sym_332 b b₀ aux_sym_425 fr h_step_35887 (fun t => auxDef_10385 (b t) ∘ₗ l t) hθ fun s hs =>
      ⟨‖LinearMap.toContinuousLinearMap (l s)‖, fun v => by
        have := (LinearMap.toContinuousLinearMap (l s)).le_opNorm v
        rwa [LinearMap.coe_toContinuousLinearMap', hl s hs v] at this⟩
  have w := aux_sym_5201.wt t₀ ht₀ v₀
  rw [hθ t₀ ht₀ v₀] at w
  exact w

end aux_sym_7646.aux_sym_8701
