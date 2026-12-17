import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs4594

theorem aux_sym_213 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ}
    {D : Fin n → Derivation L K K} {z : Fin n → K} (hD : AuxNs1177 D z) {w : K} {c : Fin n → K}
    (h : KaehlerDifferential.D L K w = ∑ j, c j • KaehlerDifferential.D L K (z j)) (i : Fin n) :
    D i w = c i := by
  classical
  have := congrArg (D i).liftKaehlerDifferential h
  simpa [Derivation.liftKaehlerDifferential_comp_D, hD.1] using this

theorem derivation_exists_of_kaehler_submodule_lem {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ}
    {s z : Fin n → K} {D : Fin n → Derivation L K K}
    (hD : ∀ a i, D a (s i) = if a = i then 1 else 0)
    (hs : Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (s i)) = ⊤)
    (hz : Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤) :
    ∃ D' : Fin n → Derivation L K K, AuxNs1177 D' z := by
  classical
  have li : LinearIndependent K (fun i => KaehlerDifferential.D L K (s i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have := congrArg (D a).liftKaehlerDifferential hg
    simpa [Derivation.liftKaehlerDifferential_comp_D, hD] using this
  have hr : Module.finrank K (KaehlerDifferential L K) = n := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk li hs.ge), Fintype.card_fin]
  let aux_sym_490 := basisOfTopLeSpanOfCardEqFinrank (fun i => KaehlerDifferential.D L K (z i)) hz.ge
    (by rw [hr, Fintype.card_fin])
  have hbz : ∀ i, aux_sym_490 i = KaehlerDifferential.D L K (z i) := fun i => by simp [aux_sym_490]
  refine ⟨fun a => (aux_sym_490.coord a).compDer (KaehlerDifferential.D L K), fun a i => ?_, fun w => ?_⟩
  · simp [← hbz, Finsupp.single_apply, eq_comm]
  · conv_lhs => rw [← aux_sym_490.sum_repr (KaehlerDifferential.D L K w)]
    simp [hbz]

def field {L K : Type} [Field L] [Field K] [Algebra L K]
    (N : Submodule K (KaehlerDifferential L K)) : IntermediateField L K where
  carrier := {w | KaehlerDifferential.D L K w ∈ N}
  mul_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz] at *
    exact N.add_mem (N.smul_mem _ hc) (N.smul_mem _ ha)
  one_mem' := by simp
  add_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact N.add_mem ha hc
  zero_mem' := by simp
  algebraMap_mem' r := by simp
  inv_mem' a ha := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · have := (KaehlerDifferential.D L K).leibniz_of_mul_eq_one (inv_mul_cancel₀ h)
      simp only [Set.mem_ofPred_eq] at *
      rw [this]
      exact N.smul_mem _ ha

end AuxNs4594

theorem AuxNs4594 : auxDef_1311 := by
  intro hdiff L K _ _ _ _ n z
  refine ⟨fun hz => ?_, fun X b q aux_sym_6778 H => ?_⟩
  · obtain ⟨D, hD⟩ := (hdiff L K n).1 z hz.1
    exact AuxNs4594.derivation_exists_of_kaehler_submodule_lem hD ((hdiff L K n).2.1 z hz).1 ((hdiff L K n).2.1 z hz).1
  · obtain ⟨s, hs⟩ := aux_sym_6778
    obtain ⟨D, hD⟩ := (hdiff L K n).1 s hs.1
    have hz : Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤ := by
      set N := Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))
      have hloc : ∀ u ∈ X.aux_sym_5398 b q, u ∈ AuxNs4594.field N := fun u hu => by
        obtain ⟨c, -, hdu⟩ := H u hu
        show KaehlerDifferential.D L K u ∈ N
        rw [hdu]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hx : ∀ i, X.x i ∈ AuxNs4594.field N := fun i => by
        have h1 := hloc _ (aux_mem_lem_2205 q (aux_mem_lem_2109 X b i))
        have h0 := hloc _ (aux_mem_lem_2205 q (aux_mem_lem_2109 X b 0))
        have : X.x i / X.x b * (X.x 0 / X.x b)⁻¹ = X.x i := by
          rw [X.x_zero, one_div, inv_inv, div_mul_cancel₀ _ (X.x_ne b)]
        rw [← this]
        exact mul_mem h1 (inv_mem h0)
      have htop : AuxNs4594.field N = ⊤ := by
        rw [eq_top_iff, ← X.intermediate_field_fld_3, IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact hx i
      rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      have hw : w ∈ AuxNs4594.field N := htop ▸ IntermediateField.mem_top
      exact hw
    obtain ⟨D', hD'⟩ := AuxNs4594.derivation_exists_of_kaehler_submodule_lem hD ((hdiff L K n).2.1 s hs).1 hz
    refine ⟨D', hD', fun p hpq i w hw => ?_⟩
    have aux_sym_7565 : ∀ u ∈ X.aux_sym_7565 b, D' i u ∈ X.aux_sym_5398 b p := fun u hu => by
      obtain ⟨c, hc, hdu⟩ := H u (aux_mem_lem_2205 q hu)
      rw [AuxNs4594.aux_sym_213 hD' hdu i]
      exact aux_subset_lem_173 hpq (hc i)
    obtain ⟨t, ht, h_step_50472⟩ := id hw
    have key : D' i w = (t : K)⁻¹ * (D' i ((t : K) * w) - w * D' i (t : K)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp [aux_ne_zero_lem_578 ht]
      ring
    rw [key]
    exact (aux_decl_367 p).mul_mem (aux_mem_lem_290 ht)
      ((aux_decl_367 p).sub_mem (aux_sym_7565 _ h_step_50472) ((aux_decl_367 p).mul_mem hw (aux_sym_7565 _ t.2)))

end aux_sym_5167.AuxNs4944
