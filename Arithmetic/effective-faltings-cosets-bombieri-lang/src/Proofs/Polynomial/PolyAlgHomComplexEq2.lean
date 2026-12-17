module
public import Proofs.Polynomial.PolyComplexNorm4
public import Proofs.Polynomial.PolyAlgHomComplex2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial aux_sym_5167.AuxNs6011

namespace AuxNs678

theorem aeval_lem_6 (f : ℤ[X]) (c : ℚ) (z : ℂ) :
    aeval z ((f.map (Int.castRingHom ℚ)).comp (X + C c)) = aeval (z + (c : ℂ)) f := by
  rw [aeval_comp]
  have e : f.map (Int.castRingHom ℚ) = f.map (algebraMap ℤ ℚ) := rfl
  rw [e, aeval_map_algebraMap]
  simp

theorem of_poly_coeff_lem_20 (hR : AuxNs859) {f : ℤ[X]} {H : ℕ} (hf : f ≠ 0)
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {s t : ℤ} (hst : ((2 * H + 2 : ℕ) : ℤ) < |s - t|) :
    IsCoprime ((f.map (Int.castRingHom ℚ)).comp (X + C (s : ℚ)))
      ((f.map (Int.castRingHom ℚ)).comp (X + C (t : ℚ))) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra h
  push Not at h
  rw [aeval_lem_6, aeval_lem_6] at h
  have hs := hR f H hf hH _ h.1
  have ht := hR f H hf hH _ h.2
  have e : (z + (((s : ℚ)) : ℂ)) - (z + (((t : ℚ)) : ℂ)) = ((s - t : ℤ) : ℂ) := by push_cast; ring
  have hle : ‖((s - t : ℤ) : ℂ)‖ ≤ 2 * (H : ℝ) + 2 := by
    rw [← e]
    calc _ ≤ ‖z + (((s : ℚ)) : ℂ)‖ + ‖z + (((t : ℚ)) : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [Complex.norm_intCast] at hle
  have hst' : (2 * (H : ℝ) + 2) < |((s - t : ℤ) : ℝ)| := by exact_mod_cast hst
  linarith

end AuxNs678

theorem aux_lem_2873 (hR : AuxNs859) : AuxNs678 := by
  intro f H hf hH S hS
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  rw [AuxNs5345.prod_mem_of_poly_finset_lem_2]
  exact separable_prod' (fun s hs t ht aux_sym_8036 => AuxNs678.of_poly_coeff_lem_20 hR aux_sym_706 hH (hS s hs t ht aux_sym_8036))
    (fun s _ => AuxNs5345.of_poly_lem_165 hf _)

end aux_sym_5167.AuxNs6011.AuxNs3439
