import Proofs.NumberField.NumberFieldPlaceMvpoly54

noncomputable section
namespace aux_sym_5167.AuxNs477
open NumberField Module aux_sym_5167.aux_sym_349

namespace AuxNs1391

theorem aux_le_lem_3448 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold aux_sym_7133
  linarith

theorem sum_le_lem_245 {ι : Type} [Fintype ι] (m u : ι → ℝ) (hm : ∀ v, 1 ≤ m v) (hu : ∀ v, 0 ≤ u v) (w : ι) :
    u w ≤ ∑ v, m v * u v := by
  calc u w ≤ m w * u w := le_mul_of_one_le_left (hu w) (hm w)
    _ ≤ ∑ v, m v * u v :=
      Finset.single_le_sum (f := fun v => m v * u v)
        (fun v _ => mul_nonneg (le_trans zero_le_one (hm v)) (hu v)) (Finset.mem_univ w)

end AuxNs1391

open AuxNs1391 in
theorem aux_lem_29067 : AuxNs1391 := by
  intro hP F _ _ x y hy aux_sym_10764 w
  set h := aux_sym_4157.ht ((x : F) / y)
  set t : InfinitePlace F → ℝ := fun v => Real.log (max (v (x : F)) (v (y : F))) with ht
  have hsum := hP F x y hy
  have hN : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) := Real.log_natCast_nonneg _
  have h_step_5457 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_45035 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + aux_sym_7133 F - t v) ≤ finrank ℚ F * aux_sym_7133 F := by
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + aux_sym_7133 F - t v) =
        (∑ v : InfinitePlace F, (v.mult : ℝ)) * (h + aux_sym_7133 F) - ∑ v : InfinitePlace F, (v.mult : ℝ) * t v := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, h_step_5457]
    simp only [ht]
    linarith
  have hw := sum_le_lem_245 (fun v : InfinitePlace F => (v.mult : ℝ)) (fun v => h + aux_sym_7133 F - t v)
    (fun v => InfinitePlace.one_le_mult) (fun v => by simp only [ht]; linarith [aux_sym_10764 v]) w
  have hL := aux_le_lem_3448 F
  simp only [ht] at hw
  linarith

end aux_sym_5167.AuxNs477
