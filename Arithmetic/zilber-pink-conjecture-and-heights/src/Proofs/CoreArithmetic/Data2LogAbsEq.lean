import Proofs.WittSubspace.Data2Log42
import Proofs.CombinatoricsGraph.FNormLe1184

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

namespace CoreArithmeticNs1100

variable {F : Type} [Field F] [NumberField F]

theorem log_abs_eq_lem_14 (x : 𝓞 F) (hx : x ≠ 0) :
    Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := Arithmetic2.F.CombinatoricsGraphNs386.abs_ne_zero_lem_222 x hx
  unfold Arithmetic2.artinGaloisDef
  rw [max_eq_right h1]

theorem finrank_log_abs_eq_lem (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm
  rw [log_abs_eq_lem_14 x hx, mul_div_cancel₀ _ hd.ne']

theorem ideal_norm_ideal_finrank_eq_lem_12 (x : 𝓞 F) (hx : x ≠ 0) :
    logNorm x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold logNorm
  rw [log_abs_eq_lem_14 x hx]

end CoreArithmeticNs1100

open CoreArithmeticNs1100 in
theorem finrank_lt_lem_14 : CoreArithmeticNs1100 := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (Arithmetic2.F.combinatorics_graph_eq_lem_1352 F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, finrank_log_abs_eq_lem x hx⟩
  · rw [ideal_norm_ideal_finrank_eq_lem_12 x hx]
    exact div_nonneg hlo hd.le
  · rw [ideal_norm_ideal_finrank_eq_lem_12 x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [ideal_norm_ideal_finrank_eq_lem_12 x hx, ideal_norm_ideal_finrank_eq_lem_12 y hy, ideal_norm_ideal_finrank_eq_lem_12 (x * y) (mul_ne_zero hx hy), ← add_div, map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [ideal_norm_ideal_finrank_eq_lem_12 x hx, ideal_norm_ideal_finrank_eq_lem_12 (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow, Real.log_pow,
      mul_div_assoc]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
