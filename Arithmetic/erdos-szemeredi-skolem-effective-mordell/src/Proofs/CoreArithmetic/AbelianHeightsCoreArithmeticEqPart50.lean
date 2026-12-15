module
public import Proofs.ArtinGalois.AbelianHeightsArtinGalois1484

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

private theorem core_arithmetic_eq_lem_9514 (m m' : matrixDef_580 g → ℤ) :
    sumDef_322 (m + m') = sumDef_322 m + sumDef_322 m' := by
  simp [sumDef_322, Finset.sum_add_distrib]

private theorem core_arithmetic_eq_lem_19410 (M d d' : ℕ) (m m' : matrixDef_580 g → ℤ) (x : matrixDef_596 g → ℂ) :
    sumDef_284 M (d + d') (m + m') x = sumDef_284 M d m x * sumDef_284 M d' m' x := by
  simp only [sumDef_284, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem ConvexMeasureNs942.mul {L : Subfield ℂ} {M : ℕ} {F G : combinatoricsGraphDef_64 g} (hF : ConvexMeasureNs942 L M F)
    (hG : ConvexMeasureNs942 L M G) : ConvexMeasureNs942 L M (F * G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hF⟩ := hF
  obtain ⟨J, d', m', b, hb, hm', h_prod_hyp_16, hG⟩ := hG
  refine ⟨I × J, fun p => d p.1 + d' p.2, fun p => m p.1 + m' p.2, fun p => a p.1 * b p.2,
    fun p => L.mul_mem (ha p.1) (hb p.2), fun p => (hm p.1).add (hm' p.2), fun D B => ?_, fun x => ?_⟩
  · refine ((hfin D B).prod (h_prod_hyp_16 D B)).subset ?_
    rintro ⟨i, j⟩ ⟨hd, ht⟩
    dsimp only at hd ht
    rw [core_arithmetic_eq_lem_9514] at ht
    have h1 := abs_le_lem_448 (hm i)
    have h2 := abs_le_lem_448 (hm' j)
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · obtain ⟨val_fld_1424, val_fld_2760⟩ := hF x
    obtain ⟨val_fld_2938, val_fld_4718⟩ := hG x
    have key : ∀ p : I × J, a p.1 * b p.2 * sumDef_284 M (d p.1 + d' p.2) (m p.1 + m' p.2) x.1 =
        a p.1 * sumDef_284 M (d p.1) (m p.1) x.1 * (b p.2 * sumDef_284 M (d' p.2) (m' p.2) x.1) := by
      intro p
      rw [core_arithmetic_eq_lem_19410]
      ring
    simp only [key]
    refine ⟨?_, val_fld_2760.mul_norm val_fld_4718⟩
    have core_arithmetic_eq_lem_15176 : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [core_arithmetic_eq_lem_15176, ← val_fld_1424.tsum_eq, ← val_fld_2938.tsum_eq, tsum_mul_tsum_of_summable_norm val_fld_2760 val_fld_4718]
    exact (summable_mul_of_summable_norm val_fld_2760 val_fld_4718).hasSum

end Arithmetic2.AbelianHeights
