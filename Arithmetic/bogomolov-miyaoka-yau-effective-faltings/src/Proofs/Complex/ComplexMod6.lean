import Proofs.Complex.ComplexMod5
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open AuxNs6291 AuxNs3890

theorem aux_sym_3523 : auxDef_5829 := by
  intro L dl aux_sym_4070 pl fd rep rel kl
  constructor
  · intro Γ C Q φ hc hQ hφ
    obtain ⟨n, aux_sym_5630, hn⟩ := hc.1
    obtain ⟨e, aux_sym_7413, he⟩ := hφ.1
    have aux_sym_8498 : AuxNs5212 fun π => e π + (n π + 1) ^ 2 := aux_sym_7413.add ((aux_sym_5630.add (.const 1)).pow (.const 2))
    refine AuxNs111.congr (R := fun π x => ∃ y : Bool × ℕ × ℕ → ℂ,
        φ π x = (C π x).aux_sym_241 (e π + (n π + 1) ^ 2) y ∧ (Q π x).aux_decl_218 1 ((C π x).aux_sym_241 (e π + (n π + 1) ^ 2) y))
      (dl.complex_fld_20 fun Γ' ρ a ha => ?_) fun π x => ⟨fun h => ?_, fun ⟨y, hy, h⟩ => hy ▸ h⟩
    · exact dl.and (kl.eq (hc.pull ρ) (hφ.pull ρ) (kl.el (hc.pull ρ) (aux_sym_8498.comp ρ.aux_sym_939) ha))
        (dl.subst (R := fun π x y => (Q (ρ.par π) (ρ.pt x)).aux_decl_218 1
          ((C (ρ.par π) (ρ.pt x)).aux_sym_241 (e (ρ.par π) + (n (ρ.par π) + 1) ^ 2) y))
          (AuxNs111.pull hQ ((ρ.aux_decl_85 (aux_sym_8498.comp ρ.aux_sym_939)).aux_sym_373 fun _ => Bool × ℕ × ℕ)) ha)
    · obtain ⟨y, hy⟩ := (rep (C π x) (n π) (hn π x)).2 (φ π x) _ (Nat.add_le_add_right (he π x) _)
      exact ⟨y, hy, hy ▸ h⟩
  · intro Γ C W R hc hW hR
    obtain ⟨n, aux_sym_5630, hn⟩ := hc.1
    obtain ⟨g, tg, hg⟩ := kl.fld_779 hc
    have aux_sym_8498 : AuxNs5212 fun π => aux_sym_9322 (g π) (n π) :=
      (tg.add (.const 1)).add ((aux_sym_5630.add (.const 1)).pow (.const 2))
    have h := aux_lem_10893 (W := W) fd rep hn hg
    refine AuxNs111.congr (dl.fld_2082 (Y := aux_sym_2618 Γ C W) (W := aux_sym_9621 Γ W) (r := aux_sym_297 Γ C W _) (h := h)
      (R := fun π x a => R π x (ULift.down a)) ?_ ?_)
      fun π x => ⟨fun ⟨Q, hQ⟩ => ⟨⟨Q⟩, hQ⟩, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
    · refine AuxNs111.congr (Γ := Γ.aux_sym_373 (aux_sym_9621 Γ W)) (R := fun π x => ∀ w : W π, ∃ P : aux_sym_9762 ℂ (C π x.1).K, ∀ Q,
          Q.aux_decl_218 1 ((C π x.1).aux_sym_241 (aux_sym_9322 (g π) (n π)) fun m => x.2 (w, m)) ↔ Q = P)
        (dl.fld_1068 hW fun Γ' ρ j => ?_) fun π x => ⟨fun ⟨a, ha⟩ w => ⟨_, ha w⟩, fun hx => ?_⟩
      · exact complex_iff_lem_22 L dl aux_sym_4070 fd rep rel kl ((hc.pull (Hom.auxDef_9289 Γ _)).pull ρ)
          (kl.el ((hc.pull (Hom.auxDef_9289 Γ _)).pull ρ) (aux_sym_8498.comp ρ.aux_sym_939)
            (of_complex_lem_920 ((dl.var (aux_sym_9621 Γ W)).pull ρ) fun π m => (j π, m)))
      · choose P hP using hx
        exact ⟨⟨P⟩, hP⟩
    · exact hR _ (Hom.auxDef_13928 Γ _ _ _ h) _ (aux_lem_26765 dl aux_sym_4070 rel kl hc aux_sym_8498 h)

end aux_sym_5167.aux_sym_7037
