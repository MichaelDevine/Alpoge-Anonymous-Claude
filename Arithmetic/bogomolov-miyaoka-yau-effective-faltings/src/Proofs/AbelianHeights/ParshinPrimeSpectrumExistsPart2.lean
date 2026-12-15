import Proofs.AbelianHeights.ParshinPrimeSpectrumExists
import Proofs.AbelianHeights.ParshinAbs

namespace Arithmetic2.Parshin

open NumberField IsDedekindDomain

def IsPrimeSpectrumExistsPred12 : Prop := ∃ (C : SmoothCurve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus ∧ convexMeasureDef_14 C l ≠ 0 ∧
  valAbsDef C l ≤ 3 / 2 ∧ 3 ≤ sumDef_256 C l

theorem ArtinGaloisNs512.wittSubspaceDef_534 (h : PrimeSpectrumValStruct22) : IsPrimeSpectrumValExistsPred → IsPrimeSpectrumExistsPred12 := by
  rintro ⟨C, l, h3, h1, h0, -⟩
  have h4 : 1 ≤ convexMeasureDef_14 C l := le_iInf₂ fun ν hν => by
    exact_mod_cast Nat.pos_of_ne_zero fun e => h0 (e ▸ hν)
  refine ⟨C, l, h3, (zero_lt_one.trans_le h4).ne', ((h ℚ C l (by omega)).2.2 _ h1).trans ?_, ?_⟩
  · have : (3 : ℝ) ≤ C.genus := by exact_mod_cast h3
    rw [combinatorics_graph_le_lem_538, if_pos (by linarith)]
    norm_num
  · refine ENat.toNat_le_toNat (m := 3) (le_min ?_ (le_mul_of_one_le_right' h4))
      ((min_le_left _ _).trans_lt (ENat.coe_lt_top _)).ne
    exact_mod_cast (by omega : 3 ≤ 2 * C.genus - 2)

end Arithmetic2.Parshin
