module
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart7
public import Proofs.ArtinGalois.ConvexMeasureNs62ArtinGaloisEqPart2
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeights516
public import Proofs.AbelianHeights.ConvexMeasureNs62PrimeSpectrumAbs
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsLePart2

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem core_arithmetic_eq_lem_21500 : IsFinrankMatrixPrimeExistsPred := by
  intro B hB F _ _ W p d _ L _ _ f a b h_step_hyp_26672 hd hp h_step_hyp_24618 hab h_eq_hyp_1168
  obtain ⟨hΔ, abs_eq_lem_1044, h_step_hyp_52370, -⟩ := h_step_hyp_26672
  have hj := abelian_heights_ne_zero_lem_318 hΔ abs_eq_lem_1044
  have hj' := abelian_heights_ne_lem_38 hΔ abs_eq_lem_1044
  obtain ⟨X₀, h_step_hyp_40824, hgen⟩ :=
    matrix_linear_eq_lem_10964 (fun _ hα => abelian_heights_eq_lem_976 f hΔ abs_eq_lem_1044 a hα) h_eq_hyp_1168
  have diff_det_eq_of_matrix_lem_6 := det_le_of_finrank_matrix_lem hB f hΔ abs_eq_lem_1044 hd a b h_step_hyp_40824 hgen
  have hpos : 0 < X₀.det := h_step_hyp_40824.1
  have hn : 1000 * X₀.det < p := by
    have : ((1000 * B (60 * d ^ 2) : ℕ) : ℤ) < p := by exact_mod_cast h_step_hyp_24618
    push_cast at this
    linarith
  have mvpoly_poly_coeff_eq_lem_106 : (X₀.map ((↑) : ℤ → ZMod p)).det = ((X₀.det : ℤ) : ZMod p) := by
    rw [show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [mvpoly_poly_coeff_eq_lem_106]
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := Int.le_of_dvd hpos h
    linarith
  obtain ⟨M, prop_fld_1538, hMp, hM⟩ :=
    prime_spectrum_val_eq_zero_of_matrix_det_lem f h_step_hyp_52370 hp a b hab h_step_hyp_40824 hn
  refine ⟨X₀, X₀.map ((↑) : ℤ → ZMod p), M, rfl, hgen, hY,
    zmod_eq_of_finrank_matrix_lem hB f hΔ hj hj' abs_eq_lem_1044 hd hp h_step_hyp_24618 a b h_step_hyp_40824 hgen hY, prop_fld_1538, hMp, ?_⟩
  intro w s hw h_step_hyp_29518 hs hsab
  refine ⟨hM w s hw h_step_hyp_29518 hs hsab, ?_⟩
  have h_le_hyp_9434 : valPrimeSpectrumDef_6 w (6 * p : L) = 0 := by
    have h := abelian_heights_eq_zero_of_prime_spectrum_lem_12 (w := w) (x := 6 * p) (y := M) prop_fld_1538.ne'
      (by push_cast; exact hw)
    push_cast at h
    exact h
  exact abelian_heights_prop_of_prime_spectrum_finrank_lem_6 hB f hΔ hj hj' abs_eq_lem_1044 hd hp h_step_hyp_24618 a b h_step_hyp_40824 hgen w s h_le_hyp_9434 h_step_hyp_29518 hs hsab

end Corollaries.ConvexMeasureNs62
