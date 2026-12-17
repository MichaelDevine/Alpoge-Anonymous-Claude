import Proofs.Polynomial.PolyRingHomComplexEq3
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open V.aux_sym_956 AuxNs5782 Encodable PolyRingHomNs

theorem aux_sym_9154 : auxDef_3898 := by
  intro _T S L aux_sym_3033 D Γ R hR
  obtain ⟨G, aux_sym_987, aux_sym_3033⟩ := aux_sym_3033
  obtain ⟨W, aux_sym_8043, hL⟩ := L
  obtain ⟨B, aux_sym_519, aux_sym_8287, hB⟩ := aux_sym_8043
  have hT : AuxNs3931 (Γ.aux_sym_373 fun _ => Unit) fun _ x => x.2 () := (D.var (Γ := Γ) fun _ => Unit).aux_lem_373 (Hom.aux_sym_169 (Γ.aux_sym_373 fun _ => Unit)) fun _ => ()
  obtain ⟨c, aux_sym_6077, hc⟩ := hR _ (Hom.auxDef_9289 Γ fun _ => Unit) _ hT
  refine ⟨fun π => B (G (c π)), (AuxNs5212.of_computable_lem_20 aux_sym_519).comp (aux_sym_987.comp aux_sym_6077), fun π x h_step_40890 => ?_⟩
  obtain ⟨R', ⟨E, v, hE, hRE⟩, hR'⟩ := hc π
  obtain ⟨y, hy⟩ := Γ.ex π x
  let w : ℕ → Option ℕ := fun i => match v i with
    | none => none
    | some (Sum.inl _) => some (i + 1)
    | some (Sum.inr _) => some 0
  obtain ⟨E', h_step_42058, hO⟩ := aux_sym_3033.order ℕ (fun z => auxDef_258 E fun i => (w i).elim 0 z) (fun k => min k (c π)) (c π)
    ⟨E, w, hE, fun _ => Iff.rfl⟩ fun k => min_le_right k (c π)
  let x' : ℕ → ℂ := fun k => match v k with
    | some (Sum.inl u) => y u
    | _ => 0
  have key : ∀ t, R π x t ↔ auxDef_258 E' (aux_decl_83 t x') := by
    intro t
    refine (hR' (x, fun _ => t) (Sum.elim y fun _ => t) ⟨by rw [Sum.elim_comp_inl]; exact hy, by
      rw [Sum.elim_comp_inr]⟩).trans ?_
    rw [hRE, ← hO]
    refine iff_of_complex_list_lem_2 S fun i hi => ?_
    rcases h_step_41242 : v i with _ | u | u
    · simp [w, h_step_41242]
    · have h1 : min (i + 1) (c π) = i + 1 := min_eq_left (by omega)
      simp [w, x', h_step_41242, h1, aux_eq_lem_2928]
    · simp [w, h_step_41242, aux_eq_lem_15480]
  obtain ⟨p, hp, aux_sym_8036, h_step_49023⟩ := hL E' x'
  have h_step_21788 : encode p ≤ B (G (c π)) := hp.trans ((hB _ : W _ ≤ B _).trans (aux_sym_8287 h_step_42058))
  obtain ⟨hfin, hcard⟩ := eq_zero_of_complex_lem_108 S p x' aux_sym_8036
  rcases h_step_49023 with h1 | h1
  · have hsub : {t | R π x t} ⊆ {t | p.val (aux_decl_83 t x') = 0} := fun t ht => h1 t ((key t).1 ht)
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans (hcard.trans h_step_21788)⟩
  · have hsub : {t | R π x t}ᶜ ⊆ {t | p.val (aux_decl_83 t x') = 0} := fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using h_step_40890.union (hfin.subset hsub).countable) not_countable_complex

end aux_sym_5167.aux_sym_7037
