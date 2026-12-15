module

public import Proofs.ArtinGalois.ArtinGaloisNs748ArtinGalois1986

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_714 : IsGaloisExistsPred6 L := by
  obtain ⟨c₀, hc₀, hS⟩ := artin_galois_prop_lem_1986 (L := L)
  refine ⟨c₀, hc₀, fun h artinGaloisDef_1328 m0 hL => ⟨injDef_80 h.toExt, ?_⟩⟩
  intro p ι _ ℓ A R B ρ o E hA hρ ho ho' log_height_finrank_le_lem_62 hpr hn hE hι hR hB h_step_hyp_7626 h_step_hyp_31890 h_step_hyp_33364 prop_fld_2202
  obtain ⟨U, hlen, hb⟩ := hS h artinGaloisDef_1328 m0 hL p ι ℓ A R B ρ o E hA hρ ho ho' log_height_finrank_le_lem_62 hpr hn hE hι hR hB h_step_hyp_7626 h_step_hyp_31890
    h_step_hyp_33364 prop_fld_2202
  have h_lt_hyp_894 : 0 < ρ := by linarith
  have hinv : ρ⁻¹ ≤ ρ / 2 := by
    rw [inv_le_iff_one_le_mul₀ h_lt_hyp_894]
    nlinarith
  exact ⟨U.s.prodDef_4, hlen, U.mvpoly_poly_val_le_lem (by linarith) hn (ho'.trans hinv) hb⟩

end ArtinDedekindLSeries.ArtinGaloisNs748
