import Proofs.Scheme.SchemeNumberFieldPlaceNe
noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open Module NumberField KaehlerDifferential AuxNs2369
open Scheme (aux_sym_8954)
open scoped ENNReal NNReal
open AuxNs4791
theorem AuxNs4791 : auxDef_5411 := by
  intro hB hG hU E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD' h hV n s γ γ' hs h1 h2 h3
  obtain ⟨⟨hK', ht'⟩, aux_sym_5417, aux_sym_10764⟩ := hU E K hK d t m ht d1 hd hm L K' d' ha hd' hD'
  have h_step_15848 : d' (algebraMap K K' t) = 1 := by rw [hd', d1, map_one]
  obtain ⟨f, hf, hsum⟩ := aux_sym_277 hB E L
  obtain ⟨hfin, hsum⟩ := hsum _ h3
  have key := hV n _ (fun w => (γ (w.comap (algebraMap E L))).map (algebraMap E L))
    (fun w => (γ' (f w)).map (algebraMap E L)) ((aux_sym_10764 n s).1 hs)
    (fun w => ⟨by rw [det_eq_lem_6]; exact (_root_.map_ne_zero _).2 (h1 _).1, fun i τ hτ => by
      rw [← (hG L K' hK' d' _ m ht' h_step_15848 hD' hm τ n _).1, (aux_sym_10764 n s).2]
      refine ((hG E K hK d t m ht d1 hd hm (τ.comp (algebraMap E L)) n s).1 _).trans_le ((h1 _).2 i _ ?_)
      rw [← hτ, InfinitePlace.comap_mk]⟩)
    (fun w => ⟨by rw [det_eq_lem_6]; exact (_root_.map_ne_zero _).2 (h2 _).1, fun i => by
      simp only [Matrix.map_apply, aux_eq_lem_10932]
      exact aux_sym_5417 _ _ (hf w ▸ (h2 _).2 i)⟩) (by simpa only [det_eq_lem_6] using hfin)
  simp only [det_eq_lem_6] at key
  have e := AuxNs9.AuxNs1644 E L fun v => Real.log (v (γ v).det)
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite ℚ E L
  have hpos : (0 : ℝ) < finrank E L := by exact_mod_cast finrank_pos
  rw [hsum] at key
  refine le_of_mul_le_mul_left ?_ hpos
  rw [mul_add, ← e]
  exact key
end aux_sym_5167.AuxNs6225.aux_sym_956
