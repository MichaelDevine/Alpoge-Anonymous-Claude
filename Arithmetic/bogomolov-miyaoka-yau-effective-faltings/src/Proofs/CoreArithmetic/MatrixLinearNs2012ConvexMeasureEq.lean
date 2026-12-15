import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V WithZero SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12 SchemesCurvesNs522
open scoped Classical

namespace CoreArithmeticNs900
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem convex_measure_eq_of_measurable_lem {Φ : CoreArithmeticStruct470} {d : Derivation K L L} (S : SchemesCurvesNs40 Φ d) (Δ : ArtinGaloisNs88 K L) (g : ℕ) (x : CoreArithmeticNs226 K L)
    (y : Fin m → CoreArithmeticNs226 K L) (b : Set K) (h : Δ.ConvexMeasureNs78 g x y b) (h' : MatrixLinearNs364 S x Δ.u b) :
    ∃ s : Finset K, ↑s ⊆ b ∧ ∀ b' : Set K, ↑s ⊆ b' → Δ.ConvexMeasureNs78 g x y b' ∧ MatrixLinearNs364 S x Δ.u b' := by
  obtain ⟨i, a, hi⟩ := h'
  let t : Set K := ((Set.range fun i => x.ev (Δ.w i)) ∪
    Set.range fun p : Fin Δ.n × Fin Δ.n × Fin Δ.n => Δ.q p.1 p.2.1 p.2.2) ∪
    ((Set.range fun p : Set.Icc (2 * g) (4 * g + 1) × Fin m => (y p.2).ev (Δ.z p.1)) ∪
      Set.range fun j => x.ev (d Δ.u ^ Φ.k * S.B j / S.A i))
  have scheme_eq_lem_284 : t.Finite := ((Set.finite_range _).union (Set.finite_range _)).union
    ((Set.finite_range _).union (Set.finite_range _))
  refine ⟨scheme_eq_lem_284.toFinset, ?_, fun b' hb => ?_⟩
  · rw [scheme_eq_lem_284.coe_toFinset]
    rintro _ ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩ | ⟨p, rfl⟩)
    exacts [h.1 _, h.2.1 _ _ _, h.2.2 _ p.1.2 _, (hi p).2]
  · rw [scheme_eq_lem_284.coe_toFinset] at hb
    exact ⟨⟨fun i => hb (.inl (.inl ⟨i, rfl⟩)), fun i a a' => hb (.inl (.inr ⟨(i, a, a'), rfl⟩)),
      fun k hk j => hb (.inr (.inl ⟨(⟨k, hk⟩, j), rfl⟩))⟩, i, a, fun j => ⟨(hi j).1, hb (.inr (.inr ⟨j, rfl⟩))⟩⟩

end CoreArithmeticNs900

theorem artin_galois_prop_of_separable_lem_2 (h : WittSubspaceStruct170) : MatrixLinearNs2012.CombinatoricsGraphNs30 := by
  intro K L _ _ _ _ _ _ Φ d S m x y ap hg low
  have ex : ∀ W : ValuationSubring K, ∃ (Δ : ArtinGaloisNs88 K L) (s : Finset K), Set.range (Rat.cast : ℚ → K) ⊆ W →
      Δ.CoreArithmeticNs3170 (genus K L) x ∧ ↑s ⊆ (W : Set K) ∧
        ∀ b' : Set K, ↑s ⊆ b' → Δ.ConvexMeasureNs78 (genus K L) x y b' ∧ MatrixLinearNs364 S x Δ.u b' := fun W => by
    by_cases hW : Set.range (Rat.cast : ℚ → K) ⊆ W
    · obtain ⟨Δ, good, wi, submoduleDef_50⟩ := h.val_fld_3846 K L W (fun q => hW ⟨q, rfl⟩) Φ d S m x y ap hg low
      obtain ⟨s, hs⟩ := CoreArithmeticNs900.convex_measure_eq_of_measurable_lem S Δ _ x y _ wi submoduleDef_50
      exact ⟨Δ, s, fun _ => ⟨good, hs⟩⟩
    · exact ⟨⟨0, 0, 0, 0, 0⟩, ∅, fun c => (hW c).elim⟩
  choose Δ s hs using ex
  obtain ⟨T, hT, polynomial_rings_iff_lem_290⟩ := (h.val_fld_6454 K).2 _ s fun W hW => (hs W hW).2.1
  refine ⟨T.image Δ, fun Δ' h' => ?_, fun W hW => ?_⟩
  · obtain ⟨W, w, rfl⟩ := Finset.mem_image.1 h'
    exact (hs W (hT W w)).1
  · obtain ⟨W', w, le⟩ := polynomial_rings_iff_lem_290 W (Set.range_subset_iff.2 hW)
    exact ⟨Δ W', Finset.mem_image_of_mem _ w, (hs W' (hT W' w)).2.2 _ le⟩

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
