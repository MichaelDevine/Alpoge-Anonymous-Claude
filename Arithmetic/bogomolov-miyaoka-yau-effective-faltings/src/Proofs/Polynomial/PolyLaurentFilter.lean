import Proofs.Polynomial.PolyLaurentAlgHomEq6

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem aux_lem_7702 : auxDef_12231 := by
  intro aux_sym_8265 dl aux_sym_1028 A γ k d φ f u hA hk ⟨hφ, hf, he, hD⟩
  obtain ⟨B, γ', -, i, hγ, hn, hiff⟩ := (aux_sym_8265.2 A γ hA).2.2.2
  obtain ⟨D', η, hD', hd', hη, hmul, -, hmem⟩ := dl.poly_subalgebra_eq_lem hA hγ i hk hφ hf (poly_of_complex_lem_3 _) hD
  have hnormal : IsIntegrallyClosed A → u.AuxNs285 := fun h β =>
    let ⟨hb, hm, _⟩ := aux_sym_1028 A γ k d φ f u _ β hA hk hφ hf he h hD
    ⟨_, hb, hm⟩
  have hunit : IsUnit η → IsIntegrallyClosed A := fun h => hiff.2 (le_antisymm (fun y hy => by
    simpa only [hη.eq_one_of_isUnit h, map_one, one_mul] using hmem y hy) i)
  refine ⟨⟨fun h => hunit ?_, hnormal⟩, fun h => ⟨hnormal (hunit (h.squarefree η ⟨D', by rw [hmul]; ring⟩)), h⟩,
    fun h hc => ⟨hnormal h, ?_⟩⟩
  · by_contra hu
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root η fun e => hu (isUnit_iff_degree_eq_zero.2 e)
    obtain ⟨n, h₂, h₃⟩ := h β
    obtain ⟨hb, hm, -⟩ := aux_sym_1028 B γ' k d _ _ u D' β hγ hk hφ hf (subalgebra_eq_zero_of_laurent_complex_lem i he) hn hd'
    have aux_sym_8036 : D' * (η * η) ≠ 0 := (hD'.mul (hη.mul hη)).ne_zero
    rw [hmul, pow_two, rootMultiplicity_mul aux_sym_8036, rootMultiplicity_mul (right_ne_zero_of_mul aux_sym_8036),
      eq_of_complex_lem_605 h₂ hb] at h₃
    have := (rootMultiplicity_pos hη.ne_zero).2 hβ
    omega
  · classical
    refine (nodup_roots_iff_of_splits (poly_of_complex_lem_3 _).ne_zero (IsAlgClosed.splits _)).1
      (Multiset.nodup_iff_count_le_one.2 fun β => ?_)
    obtain ⟨-, hm, -⟩ := aux_sym_1028 A γ k d φ f u _ β hA hk hφ hf he h hD
    have := hc β
    rw [count_roots]
    omega

end aux_sym_5167.aux_sym_7962.AuxNs5282
