import Proofs.MvPolynomial.MvpolyPolyRingHomEq26
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open V.aux_sym_956 AuxNs5782 Encodable MvpolyPolyNs29

theorem aux_sym_3916 : auxDef_6894 := by
  intro _T S L aux_sym_3033 h_step_52147 h_step_2778 P _ V κ a R hκ hR
  obtain ⟨G, aux_sym_987, aux_sym_3033⟩ := aux_sym_3033
  obtain ⟨W, aux_sym_8043, hL⟩ := L
  obtain ⟨B, aux_sym_519, aux_sym_8287, hB⟩ := aux_sym_8043
  obtain ⟨c, aux_sym_6077, hc⟩ := hR
  have aux_sym_5630 := hκ.2
  have aux_sym_1948 := AuxNs5212.of_computable_lem_20 aux_sym_519
  refine ⟨fun π => 2 * B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode auxDef_10454)) + G (2 * encode auxDef_10454) + 3))
    + Nat.card (κ π))), by fun_prop, fun π y v hy h_step_40890 => ?_⟩
  have := hκ.1 π
  obtain ⟨R', hd, hR'⟩ := hc π
  have h_step_9160 : ∀ y' : V π → ℂ, R π y' ↔ R' (Sum.elim Empty.elim y') := fun y' =>
    hR' (PUnit.unit, y') (Sum.elim Empty.elim y') ⟨trivial, by rw [Sum.elim_comp_inr]⟩
  have hA : AuxNs680 (c π) fun z : Option (κ π) ⊕ V π → ℂ => R π (z ∘ Sum.inr) := by
    refine AuxNs680.congr' (AuxNs680.aux_sym_9758 hd (Sum.elim Empty.elim Sum.inr : Empty ⊕ V π → Option (κ π) ⊕ V π)) fun z => ?_
    rw [h_step_9160]
    have : (Sum.elim Empty.elim (z ∘ Sum.inr) : Empty ⊕ V π → ℂ) = z ∘ Sum.elim Empty.elim Sum.inr :=
      funext fun o => by rcases o with e | u; exact e.elim; rfl
    rw [this]
  have h_step_12015 : AuxNs680 (G (Nat.card (κ π) + G (2 * encode auxDef_10454)))
      fun z : Option (κ π) ⊕ V π → ℂ => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)) :=
    aux_sym_3033.all _ (κ π) (fun k z => z (Sum.inr (a π k)) = z (Sum.inl (some k))) _ (by omega)
      fun k => AuxNs680.mono' (complex_eq_lem_516 S aux_sym_3033 _ _) (by omega)
  have hV : AuxNs680 (G (2 * encode auxDef_10454)) fun z : Option (κ π) ⊕ V π → ℂ => z (Sum.inr v) = z (Sum.inl none) :=
    complex_eq_lem_516 S aux_sym_3033 _ _
  let aux_sym_5292 : Fin 3 → (Option (κ π) ⊕ V π → ℂ) → Prop := ![fun z => R π (z ∘ Sum.inr),
    fun z => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)), fun z => z (Sum.inr v) = z (Sum.inl none)]
  have h3 := aux_sym_3033.all _ (Fin 3) aux_sym_5292 (c π + G (Nat.card (κ π) + G (2 * encode auxDef_10454)) + G (2 * encode auxDef_10454) + 3)
    (by simp) fun j => by
      fin_cases j
      · exact AuxNs680.mono' hA (by omega)
      · exact AuxNs680.mono' h_step_12015 (by omega)
      · exact AuxNs680.mono' hV (by omega)
  have hQ := aux_sym_3033.ex (Option (κ π)) (V π) (fun z => ∀ j, aux_sym_5292 j z) _ h3
  let enum : κ π ≃ Fin (Nat.card (κ π)) := Finite.equivFin (κ π)
  let e : Option (κ π) → ℕ := fun o => o.elim 0 fun k => (enum k : ℕ) + 1
  obtain ⟨E', h_step_42058, hO⟩ := aux_sym_3033.order (Option (κ π)) _ e (G (G (c π + G (Nat.card (κ π) + G (2 * encode auxDef_10454)) + G (2 * encode auxDef_10454) + 3)) + Nat.card (κ π))
    (AuxNs680.mono' hQ (Nat.le_add_right _ (Nat.card (κ π))))
    fun o => by rcases o with _ | k <;> simp [e]; have := (enum k).2; omega
  let x' : ℕ → ℂ := fun k => if h : k < Nat.card (κ π) then y (a π (enum.symm ⟨k, h⟩)) else 0
  have hce : ∀ t, aux_decl_83 t x' ∘ e = fun o => o.elim t (y ∘ a π) := fun t => funext fun o => by
    rcases o with _ | k
    · rfl
    · simp [e, x', aux_eq_lem_2928]
  have key : ∀ t, (∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t) ↔ auxDef_258 E' (aux_decl_83 t x') := by
    intro t
    rw [← hO, hce]
    constructor
    · rintro ⟨y', h1, h2, h3⟩
      refine ⟨y', fun j => ?_⟩
      fin_cases j
      · exact h1
      · exact fun k => congrFun h2 k
      · exact h3
    · rintro ⟨y', h⟩
      exact ⟨y', h 0, funext fun k => h 1 k, h 2⟩
  obtain ⟨p, hp, aux_sym_8036, h_step_49023⟩ := hL E' x'
  have h_step_21788 : encode p ≤ B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode auxDef_10454)) + G (2 * encode auxDef_10454) + 3))
      + Nat.card (κ π))) := hp.trans ((hB _ : W _ ≤ B _).trans (aux_sym_8287 h_step_42058))
  obtain ⟨hfin, -⟩ := eq_zero_of_complex_lem_108 S p x' aux_sym_8036
  rcases h_step_49023 with h1 | h1
  · let v₀ : ℕ → Option (Option (κ π)) := aux_decl_83 (some none) fun k =>
      if h : k < Nat.card (κ π) then some (some (enum.symm ⟨k, h⟩)) else none
    have aux_sym_398 : ∀ t : ℂ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))
        (AuxNs44.val (fun i => (v₀ i).elim 0 (MvPolynomial.X : Option (κ π) → MvPolynomial (Option (κ π)) ℤ)) p) =
          p.val (aux_decl_83 t x') := by
      intro t
      rw [show ∀ q : MvPolynomial (Option (κ π)) ℤ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) q =
        (MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))).toRingHom q from fun _ => rfl, aux_eq_lem_13763]
      congr 1
      funext i
      rcases i with _ | k
      · simp [v₀, aux_eq_lem_15480]
      · simp only [Function.comp, v₀, x', aux_eq_lem_2928]
        split_ifs <;> simp
    refine ⟨_, (S.aux_sym_5460 _ p v₀).trans (by beta_reduce; omega), ?_, ?_⟩
    · rw [aux_sym_398]
      exact h1 _ ((key _).1 ⟨y, hy, rfl, rfl⟩)
    · obtain ⟨t, ht⟩ := aux_sym_8036
      exact ⟨t, by rw [aux_sym_398]; exact ht⟩
  · have hsub : {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}ᶜ ⊆ {t | p.val (aux_decl_83 t x') = 0} :=
      fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using h_step_40890.union (hfin.subset hsub).countable) not_countable_complex

end aux_sym_5167.aux_sym_7037
