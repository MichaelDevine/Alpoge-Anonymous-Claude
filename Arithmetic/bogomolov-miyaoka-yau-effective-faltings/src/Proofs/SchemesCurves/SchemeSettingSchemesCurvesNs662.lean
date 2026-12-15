import Proofs.SchemesCurves.SchemeSettingPolynomialRingsLe
noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open Module NumberField KaehlerDifferential SmoothCurve
open Scheme (MatrixLinearNs2330)
open scoped ENNReal NNReal
open SchemesCurvesNs662
theorem SchemesCurvesNs662 : IsSchemesCurvesEqPred162 := by
  intro hB hG hU E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD' h hV n s γ γ' hs h1 h2 h3
  obtain ⟨⟨hK', ht'⟩, diff_on_diff_exists_lem_8, mvpoly_poly_ideal_exists_lem_42⟩ := hU E K hK d t m ht d1 hd hm L K' d' ha hd' hD'
  have h_deriv_hyp_4 : d' (algebraMap K K' t) = 1 := by rw [hd', d1, map_one]
  obtain ⟨f, hf, hsum⟩ := IsPolynomialRingsLePred hB E L
  obtain ⟨hfin, hsum⟩ := hsum _ h3
  have key := hV n _ (fun w => (γ (w.comap (algebraMap E L))).map (algebraMap E L))
    (fun w => (γ' (f w)).map (algebraMap E L)) ((mvpoly_poly_ideal_exists_lem_42 n s).1 hs)
    (fun w => ⟨by rw [det_eq_lem_46]; exact (_root_.map_ne_zero _).2 (h1 _).1, fun i τ hτ => by
      rw [← (hG L K' hK' d' _ m ht' h_deriv_hyp_4 hD' hm τ n _).1, (mvpoly_poly_ideal_exists_lem_42 n s).2]
      refine ((hG E K hK d t m ht d1 hd hm (τ.comp (algebraMap E L)) n s).1 _).trans_le ((h1 _).2 i _ ?_)
      rw [← hτ, InfinitePlace.comap_mk]⟩)
    (fun w => ⟨by rw [det_eq_lem_46]; exact (_root_.map_ne_zero _).2 (h2 _).1, fun i => by
      simp only [Matrix.map_apply, submodule_sum_le_lem_8]
      exact diff_on_diff_exists_lem_8 _ _ (hf w ▸ (h2 _).2 i)⟩) (by simpa only [det_eq_lem_46] using hfin)
  simp only [det_eq_lem_46] at key
  have e := WittSubspaceNs2.WittSubspaceNs252 E L fun v => Real.log (v (γ v).det)
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite ℚ E L
  have hpos : (0 : ℝ) < finrank E L := by exact_mod_cast finrank_pos
  rw [hsum] at key
  refine le_of_mul_le_mul_left ?_ hpos
  rw [mul_add, ← e]
  exact key
end Arithmetic2.Parshin.SchemeSetting
