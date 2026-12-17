import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V WithZero AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126 aux_sym_5586
open scoped Classical

namespace DerivationFinsetNs
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem aux_lem_200 {Φ : AuxStruct308} {d : Derivation K L L} (S : AuxNs421 Φ d) (Δ : AuxNs444 K L) (g : ℕ) (x : aux_sym_360 K L)
    (y : Fin m → aux_sym_360 K L) (b : Set K) (h : Δ.AuxNs381 g x y b) (h' : AuxNs1035 S x Δ.u b) :
    ∃ s : Finset K, ↑s ⊆ b ∧ ∀ b' : Set K, ↑s ⊆ b' → Δ.AuxNs381 g x y b' ∧ AuxNs1035 S x Δ.u b' := by
  obtain ⟨i, a, hi⟩ := h'
  let t : Set K := ((Set.range fun i => x.ev (Δ.w i)) ∪
    Set.range fun p : Fin Δ.n × Fin Δ.n × Fin Δ.n => Δ.q p.1 p.2.1 p.2.2) ∪
    ((Set.range fun p : Set.Icc (2 * g) (4 * g + 1) × Fin m => (y p.2).ev (Δ.z p.1)) ∪
      Set.range fun j => x.ev (d Δ.u ^ Φ.k * S.B j / S.A i))
  have aux_sym_8806 : t.Finite := ((Set.finite_range _).union (Set.finite_range _)).union
    ((Set.finite_range _).union (Set.finite_range _))
  refine ⟨aux_sym_8806.toFinset, ?_, fun b' hb => ?_⟩
  · rw [aux_sym_8806.coe_toFinset]
    rintro _ ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩ | ⟨p, rfl⟩)
    exacts [h.1 _, h.2.1 _ _ _, h.2.2 _ p.1.2 _, (hi p).2]
  · rw [aux_sym_8806.coe_toFinset] at hb
    exact ⟨⟨fun i => hb (.inl (.inl ⟨i, rfl⟩)), fun i a a' => hb (.inl (.inr ⟨(i, a, a'), rfl⟩)),
      fun k hk j => hb (.inr (.inl ⟨(⟨k, hk⟩, j), rfl⟩))⟩, i, a, fun j => ⟨(hi j).1, hb (.inr (.inr ⟨j, rfl⟩))⟩⟩

end DerivationFinsetNs

theorem aux_lem_31919 (h : AuxStruct181) : AuxNs4949.aux_sym_280 := by
  intro K L _ _ _ _ _ _ Φ d S m x y ap hg low
  have ex : ∀ W : ValuationSubring K, ∃ (Δ : AuxNs444 K L) (s : Finset K), Set.range (Rat.cast : ℚ → K) ⊆ W →
      Δ.aux_sym_8606 (aux_sym_2928 K L) x ∧ ↑s ⊆ (W : Set K) ∧
        ∀ b' : Set K, ↑s ⊆ b' → Δ.AuxNs381 (aux_sym_2928 K L) x y b' ∧ AuxNs1035 S x Δ.u b' := fun W => by
    by_cases hW : Set.range (Rat.cast : ℚ → K) ⊆ W
    · obtain ⟨Δ, good, wi, aux_sym_1480⟩ := h.fld_1695 K L W (fun q => hW ⟨q, rfl⟩) Φ d S m x y ap hg low
      obtain ⟨s, hs⟩ := DerivationFinsetNs.aux_lem_200 S Δ _ x y _ wi aux_sym_1480
      exact ⟨Δ, s, fun _ => ⟨good, hs⟩⟩
    · exact ⟨⟨0, 0, 0, 0, 0⟩, ∅, fun c => (hW c).elim⟩
  choose Δ s hs using ex
  obtain ⟨T, hT, aux_sym_5928⟩ := (h.fld_2861 K).2 _ s fun W hW => (hs W hW).2.1
  refine ⟨T.image Δ, fun Δ' h' => ?_, fun W hW => ?_⟩
  · obtain ⟨W, w, rfl⟩ := Finset.mem_image.1 h'
    exact (hs W (hT W w)).1
  · obtain ⟨W', w, le⟩ := aux_sym_5928 W (Set.range_subset_iff.2 hW)
    exact ⟨Δ W', Finset.mem_image_of_mem _ w, (hs W' (hT W' w)).2.2 _ le⟩

end aux_sym_5167.AuxNs99.AuxNs4949
