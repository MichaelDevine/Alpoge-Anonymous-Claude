import Proofs.NumberField.NumberFieldPlaceMvpoly40
import Proofs.NumberField.NumberFieldFinrankRingHomLe

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

namespace AuxNs1995

variable {F : Type} [Field F] [NumberField F]

theorem norm_log_eq_lem_8 (x : 𝓞 F) (hx : x ≠ 0) :
    aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := aux_sym_5167.F.NumberFieldFinrankNs4.aux_le_lem_6866 x hx
  unfold aux_sym_5167.aux_sym_17
  rw [max_eq_right h1]

theorem finrank_norm_eq_lem (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * aux_sym_4393 x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold aux_sym_4393
  rw [norm_log_eq_lem_8 x hx, mul_div_cancel₀ _ hd.ne']

theorem aux_eq_lem_4688 (x : 𝓞 F) (hx : x ≠ 0) :
    aux_sym_4393 x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold aux_sym_4393
  rw [norm_log_eq_lem_8 x hx]

end AuxNs1995

open AuxNs1995 in
theorem aux_lem_3630 : AuxNs1995 := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (aux_sym_5167.F.aux_lem_7820 F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, finrank_norm_eq_lem x hx⟩
  · rw [aux_eq_lem_4688 x hx]
    exact div_nonneg hlo hd.le
  · rw [aux_eq_lem_4688 x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [aux_eq_lem_4688 x hx, aux_eq_lem_4688 y hy, aux_eq_lem_4688 (x * y) (mul_ne_zero hx hy), ← add_div, map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [aux_eq_lem_4688 x hx, aux_eq_lem_4688 (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow, Real.log_pow,
      mul_div_assoc]

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
