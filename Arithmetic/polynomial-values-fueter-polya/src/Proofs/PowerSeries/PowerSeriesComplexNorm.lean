module
public import Proofs.PowerSeries.PowerSeriesZmodComplex

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def complexDef_500 (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk ((τ.im / 2 : ℝ) * Complex.I) (by simpa using half_pos τ.im_pos)

private lemma complex_norm_lt_lem_3 {p : ℕ} (hp : 0 < p) (τ : ℍ) :
    ‖Function.Periodic.qParam p (τ : ℂ)‖ < ‖Function.Periodic.qParam p (complexDef_500 τ : ℂ)‖ := by
  have hτ := τ.im_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, Real.exp_lt_exp]
  simp only [complexDef_500, UpperHalfPlane.coe_mk, mul_im, ofReal_re, Complex.I_im, ofReal_im,
    Complex.I_re, mul_one, mul_zero, add_zero, UpperHalfPlane.coe_im]
  rw [div_lt_div_iff_of_pos_right hp']
  nlinarith [Real.pi_pos]

private lemma power_series_complex_lem_3 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hp : 0 < p) (hf : AuxNs1619 p A f φ) (τ : ℍ) :
    Summable fun n => ‖PowerSeries.coeff n φ * Function.Periodic.qParam p (τ : ℂ) ^ n‖ := by
  set q := Function.Periodic.qParam p (τ : ℂ)
  set q' := Function.Periodic.qParam p (complexDef_500 τ : ℂ)
  have hlt : ‖q‖ < ‖q'‖ := complex_norm_lt_lem_3 hp τ
  have hq' : 0 < ‖q'‖ := (norm_nonneg q).trans_lt hlt
  obtain ⟨C, hC⟩ :=
    ((hf (complexDef_500 τ)).summable.tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
  set ρ := ‖q‖ / ‖q'‖
  have h_step_22640 : 0 ≤ ρ := div_nonneg (norm_nonneg _) hq'.le
  have h_step_36804 : ρ < 1 := (div_lt_one hq').2 hlt
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one h_step_22640 h_step_36804).mul_left C)
  have hn := hC ⟨n, rfl⟩
  have heq : ‖PowerSeries.coeff n φ * q ^ n‖ = ‖PowerSeries.coeff n φ * q' ^ n‖ * ρ ^ n := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, div_pow, mul_assoc, mul_div_cancel₀ _
      (pow_ne_zero _ hq'.ne')]
  rw [heq]
  exact mul_le_mul_of_nonneg_right hn (pow_nonneg h_step_22640 _)

theorem AuxNs1619.aux_lem_188 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (c : ℂ)
    (h : AuxNs1619 p A f φ) : AuxNs1619 p A (fun τ => c * f τ) (PowerSeries.C c * φ) := by
  intro τ
  convert (h τ).mul_left c using 1
  · funext n
    rw [PowerSeries.coeff_C_mul, mul_assoc]
  · ring

theorem AuxNs1619.add {p A : ℕ} {f g : ℍ → ℂ} {φ ψ : PowerSeries ℂ} (hf : AuxNs1619 p A f φ)
    (hg : AuxNs1619 p A g ψ) : AuxNs1619 p A (fun τ => f τ + g τ) (φ + ψ) := by
  intro τ
  convert (hf τ).add (hg τ) using 1
  · funext n
    rw [map_add, add_mul]
  · ring

theorem AuxNs1619.aux_sym_60 {p A : ℕ} {f g : ℍ → ℂ} {φ ψ : PowerSeries ℂ} (hf : AuxNs1619 p A f φ)
    (hg : AuxNs1619 p A g ψ) : AuxNs1619 p A (fun τ => f τ - g τ) (φ - ψ) := by
  intro τ
  convert (hf τ).sub (hg τ) using 1
  · funext n
    rw [map_sub, sub_mul]
  · ring

theorem AuxNs1619.mul {p A B : ℕ} {f g : ℍ → ℂ} {φ ψ : PowerSeries ℂ} (hp : 0 < p)
    (hf : AuxNs1619 p A f φ) (hg : AuxNs1619 p B g ψ) :
    AuxNs1619 p (A + B) (fun τ => f τ * g τ) (φ * ψ) := by
  intro τ
  set q := Function.Periodic.qParam p (τ : ℂ)
  have ha := power_series_complex_lem_3 hp hf τ
  have hb := power_series_complex_lem_3 hp hg τ
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb).of_norm
  have h_step_52917 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb
  rw [(hf τ).tsum_eq, (hg τ).tsum_eq] at h_step_52917
  convert hs.hasSum using 1
  · funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, pow_add]
    ring
  · rw [← h_step_52917, pow_add]
    ring

theorem AuxNs1619.power_series_of_complex_lem_3 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hf : AuxNs1619 p A f φ)
    (B : ℕ) : AuxNs1619 p (A + B) f (PowerSeries.X ^ B * φ) := by
  intro τ
  set q := Function.Periodic.qParam p (τ : ℂ)
  refine (hasSum_nat_add_iff' B).mp ?_
  have aux_sym_6647 : ∑ i ∈ Finset.range B, PowerSeries.coeff i (PowerSeries.X ^ B * φ) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hBi : ¬ B ≤ i := by simpa using hi
      simp [PowerSeries.coeff_X_pow_mul', hBi]
  rw [aux_sym_6647, sub_zero]
  convert (hf τ).mul_left (q ^ B) using 1
  · funext n
    simp only [PowerSeries.coeff_X_pow_mul', Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
      pow_add]
    ring
  · rw [pow_add]
    ring

theorem AuxNs1619.pow {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hp : 0 < p)
    (hf : AuxNs1619 p A f φ) (k : ℕ) : AuxNs1619 p (k * A) (fun τ => f τ ^ k) (φ ^ k) := by
  induction k with
  | zero =>
    intro τ
    simp only [pow_zero, zero_mul, mul_one, PowerSeries.coeff_one]
    convert hasSum_ite_eq 0 (1 : ℂ) using 1
    funext n
    split_ifs <;> simp_all
  | succ k ih =>
    rw [Nat.succ_mul]
    simp only [pow_succ]
    exact ih.mul hp hf

end AuxNs3019
