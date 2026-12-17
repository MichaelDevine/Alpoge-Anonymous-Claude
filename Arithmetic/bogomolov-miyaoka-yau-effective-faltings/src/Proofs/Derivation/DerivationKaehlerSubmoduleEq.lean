import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs1742

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aux_eq_lem_81 {X : AuxNs400 L K} {b : Fin (X.M + 1)} {n : ℕ} {z : Fin n → K}
    (hgen : ∀ w ∈ X.aux_sym_7565 b, KaehlerDifferential.D L K w ∈
      Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))) :
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤ := by
  set N := Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation L K, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  obtain ⟨a, s, ha, hs, -, rfl⟩ := aux_lem_33464 X b w
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv]
  exact N.add_mem (N.smul_mem _ (N.smul_mem _ (hgen s hs))) (N.smul_mem _ (hgen a ha))

end AuxNs1742

theorem AuxNs1742 : auxDef_12797 := by
  intro hdiff hgen L K _ _ _ _ X n b q z aux_sym_6778 hmax h_step_26873
  obtain ⟨τ, hτ⟩ := aux_sym_6778
  obtain ⟨h_step_10848, h_step_28888⟩ := (hdiff L K n).1 τ hτ.1
  have hli : LinearIndependent K (fun i => KaehlerDifferential.D L K (τ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have h := congrArg (h_step_10848 a).liftKaehlerDifferential hc
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, h_step_28888] using h
  obtain ⟨h_step_16194⟩ : Nonempty (Module.Basis (Fin n) K Ω[K⁄L]) :=
    ⟨Module.Basis.mk hli ((hdiff L K n).2.1 τ hτ).1.ge⟩
  have hc : ∀ w ∈ X.aux_sym_7565 b, ∃ c : Fin n → K, (∀ i, c i ∈ X.aux_sym_5398 b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i) :=
    fun w hw => hgen L K X n b q z hmax h_step_26873 w (aux_mem_lem_2205 q hw)
  have htop := AuxNs1742.aux_eq_lem_81 (b := b) (z := z) fun w hw => by
    obtain ⟨c, -, h⟩ := hc w hw
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_26060 : LinearIndependent K (fun i => KaehlerDifferential.D L K (z i)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge
      (Module.finrank_eq_card_basis h_step_16194).symm
  obtain ⟨aux_sym_490, hbz⟩ : ∃ aux_sym_490 : Module.Basis (Fin n) K Ω[K⁄L],
      ∀ i, aux_sym_490 i = KaehlerDifferential.D L K (z i) :=
    ⟨Module.Basis.mk h_step_26060 htop.ge, fun i => Module.Basis.mk_apply h_step_26060 htop.ge i⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin n → Derivation L K K,
      ∀ a w, D a w = aux_sym_490.coord a (KaehlerDifferential.D L K w) :=
    ⟨fun a => (aux_sym_490.coord a).compDer (KaehlerDifferential.D L K), fun _ _ => rfl⟩
  have hDz : ∀ a i, D a (z i) = if a = i then 1 else 0 := by
    intro a i
    rw [hD, ← hbz, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have h_step_36023 : ∀ w ∈ X.aux_sym_7565 b, ∀ i, D i w ∈ X.aux_sym_5398 b q := by
    intro w hw i
    obtain ⟨c, aux_sym_7610, h⟩ := hc w hw
    rw [hD, h, map_sum]
    simp_rw [map_smul, ← hD, hDz]
    simpa using aux_sym_7610 i
  refine ⟨D, ⟨hDz, fun w => ?_⟩, ?_⟩
  · refine (aux_sym_490.sum_repr (KaehlerDifferential.D L K w)).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [hbz, hD, Module.Basis.coord_apply]
  · rintro p hpq i w ⟨s, hs, h_step_12413⟩
    have hs0 := aux_ne_zero_lem_578 hs
    have key : D i w = (s : K)⁻¹ * (D i ((s : K) * w) - w * D i (s : K)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    have hw : w ∈ aux_decl_367 p := ⟨s, hs, h_step_12413⟩
    rw [key]
    exact aux_lem_30767.1 ((aux_decl_367 p).mul_mem (aux_mem_lem_290 hs) ((aux_decl_367 p).sub_mem
      (aux_subset_lem_173 hpq (h_step_36023 _ h_step_12413 i))
      ((aux_decl_367 p).mul_mem hw (aux_subset_lem_173 hpq (h_step_36023 _ s.2 i)))))

end aux_sym_5167.AuxNs4562
