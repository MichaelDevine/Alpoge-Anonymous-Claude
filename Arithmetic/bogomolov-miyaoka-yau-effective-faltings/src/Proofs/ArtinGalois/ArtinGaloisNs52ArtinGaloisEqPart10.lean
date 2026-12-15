import Proofs.MatrixLinear.ArtinGaloisNs52PolynomialRingsLe
import Proofs.ArtinGalois.WittSubspaceNs904LogLe142

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal Classical

theorem artin_galois_eq_lem_4552 : IsMatrixLinearEqPred252 := by
  rintro ad F M _ _ _ _ ⟨L, Ω, _, _, _, t, i, hb, hi, rfl⟩
  have hM := ad.mean L Ω t hb
  have hs := fun A : Finset M => (WittSubspaceNs904.ArtinGaloisNs484.poly_deriv_ne_zero_lem hM i A).1
  refine ⟨fun A B S h => ?_, fun A B ⟨f, linear_recurrence_eq_lem_96, hf⟩ => ?_⟩
  · refine Eq.trans (congrArg integrable_integral_eq_of_tendsto_lem (funext fun b => ?_)) (hM.val_fld_2324.add _ _ (hs A) (hs B))
    exact congrFun h (b.1.comap i)
  · have h0 := (map_ne_zero i).2 linear_recurrence_eq_lem_96
    obtain ⟨h1, h2⟩ := hM.product _ h0
    refine (hM.val_fld_2324.mono hM.both (hs A) (hM.map₂ (· + ·) _ _ (by simp) (hs B) h1) fun b => ?_).trans
      ((hM.val_fld_2324.add _ _ (hs B) h1).trans (by rw [h2, add_zero, ht])).le
    have h3 := hf (b.1.comap i) fun c hc => by
      obtain ⟨l, hl⟩ := hi c
      rw [Valuation.comap_apply, hl]
      exact b.2.1 l fun e => hc (by simpa [e] using hl)
    have h4 : Real.log (b.1 (i f)) ≤ core_arithmetic_eq_lem_154 id B (b.1.comap i) - core_arithmetic_eq_lem_154 id A (b.1.comap i) :=
      (Real.log_le_iff_le_exp (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h0)))).2 h3
    change core_arithmetic_eq_lem_154 id A (b.1.comap i) ≤ core_arithmetic_eq_lem_154 id B (b.1.comap i) + -Real.log (b.1 (i f))
    linarith

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
