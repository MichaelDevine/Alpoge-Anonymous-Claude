module
public import Proofs.Measure.MeasureIntegralZmodDefs
import Proofs.Metric.DistLogNnrealLe13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace MeasureDistNs12

theorem le_of_nnreal_lem_40 {A : aux_sym_279} (y x : A.M.F) {ρ : ℝ≥0} (hρ : 0 < (ρ : ℝ)) :
    aux_sym_2804 (y ⊞₂ ρ • x) * aux_sym_2804 x - ρ * aux_sym_2804 x ^ 2 ≤ aux_sym_6129 y x + aux_sym_2804 y ^ 2 / (2 * ρ) := by
  have hN2 : aux_sym_2804 (y ⊞₂ ρ • x) ^ 2 = aux_sym_2804 y ^ 2 + (ρ : ℝ) ^ 2 * aux_sym_2804 x ^ 2 + 2 * ρ * aux_sym_6129 y x := by
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359]; ring
  have hq : aux_sym_2804 (y ⊞₂ ρ • x) * aux_sym_2804 x - ρ * aux_sym_2804 x ^ 2 - aux_sym_6129 y x ≤ aux_sym_2804 y ^ 2 / (2 * ρ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (aux_sym_2804 (y ⊞₂ ρ • x) - ρ * aux_sym_2804 x)]
  linarith

end MeasureDistNs12

open MeasureDistNs12

theorem log_sqrt_eq_zero_lem_5 : ∃ C : ℝ, 0 < C ∧ ∀ (w : AuxNs1686) (y x : w.A.M.F) (R D o Hx Rx aux_sym_8115 T : ℝ) (ρ t : ℝ≥0)
    (Qs : Finset Nat.Primes) (γ : Nat.Primes → ℝ), y.aux_sym_181 = 0 → w.aux_sym_49 y R D o → AuxNs6591 w.A x →
    aux_sym_2804 x ^ 2 ≤ Hx → w.aux_sym_49 (ρ • x) Rx aux_sym_8115 (1 / (4 * T)) → 1 ≤ R → 1 ≤ Hx → 1 ≤ Rx → 0 ≤ aux_sym_8115 →
    100 ≤ T → 0 ≤ o → o ≤ 1 → 1 ≤ ρ →
    (∀ P ∈ Qs, γ P ≤ w.auxDef_10495 P y (t • x)) →
      w.aux_sym_49 (y ⊞₂ ρ • x) (2 * (R + Rx + 4))
        (D - ∑ P ∈ Qs, Real.log P * γ P +
          t * (∑ P ∈ Qs, Real.log P) * (aux_sym_6129 y x + aux_sym_2804 y ^ 2 / (2 * ρ)) +
          C * t * (∑ P ∈ Qs, Real.log P) * (o + 1 / T) * Real.sqrt Hx + aux_sym_8115 +
          2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T))
        (o + 1 / T) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w y x R D o Hx Rx aux_sym_8115 T ρ t Qs γ hy0 hyA hx hxH h_step_47421 hR hH h_step_33415 h_step_24503 hT h_step_6475 h_step_6791 hρ hγ
  obtain ⟨x₀, hx₀, hxe⟩ := hx
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_36804 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_step_22640 : (0 : ℝ) < ρ := by linarith
  have aux_sym_9449 : (0 : ℝ) ≤ t := t.coe_nonneg
  have hx0 : x.aux_sym_181 = 0 := by rw [← hxe]; exact (w.A.toAuxStruct53.aux_eq_zero_lem_665 hx₀).1
  have hnx : aux_sym_2804 x ≤ Real.sqrt Hx := (le_abs_self _).trans (Real.abs_le_sqrt hxH)
  have hp0 : (ρ • x).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hx0, mul_zero]
  obtain ⟨w₁, h₁, hd₁⟩ := hyA
  have h_step_41229 : w.d.D w₁ ≤ D := h₁.ht
  let ν : aux_sym_279.AuxNs3 w.A :=
    ⟨Qs, fun P => (w.A.pl P).aux_sym_344 (t • x), fun P => ((w.A.pl P).dist_nnreal_eq_zero_lem (t • x) (t • x)).2.1⟩
  have hδ : (0 : ℝ) < 1 / (16 * T) := by positivity
  have hδ1 : 1 / (16 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨v, aux_sym_6589, h_step_37899, hν⟩ := dist_log_le_lem_46 w h₁ hp0 h_step_47421 hδ hδ1 hR h_step_33415 rfl rfl
  have h_step_15461 := hν ν
  simp only [aux_eq_lem_11219] at h_step_15461
  have h_step_21392 : 2 * (R + Rx + 4) / (1 / (16 * T)) = 32 * (R + Rx + 4) * T := by field_simp; ring
  rw [h_step_21392] at h_step_15461
  have hE : 1 / (4 * T) + 8 * (1 / (16 * T)) ≤ 1 / T := by
    have : 1 / (4 * T) + 8 * (1 / (16 * T)) = 3 / 4 * (1 / T) := by field_simp; ring
    rw [this]
    have : 0 < 1 / T := by positivity
    linarith
  have h_step_46732 : ∀ z : w.A.M.F, z.aux_sym_181 = 0 → z.aux_sym_2728 = z := fun z hz => by
    rw [aux_sym_6440.aux_sym_2728, hz, neg_zero, aux_sym_6440.aux_eq_lem_6083]
  have h_step_43312 : (t • x).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hx0, mul_zero]
  have h_step_1830 : (y ⊞₂ ρ • x).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, hy0, hp0, add_zero]
  set L := ∑ P ∈ Qs, Real.log (P : ℕ) with hL
  have h_step_14704 : 0 ≤ L := Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have aux_sym_1270 : distSumDef ν = L * (t * aux_sym_2804 x) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * dist ((w.A.pl P).aux_sym_344 (t • x)) AuxNs423.o = L * (t * aux_sym_2804 x)
    rw [hL, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [(w.A.pl P).dist_eq_lem_21, h_step_46732 _ h_step_43312, aux_eq_lem_14871]
  have hts' : distSumDef ν ≤ L * t * Real.sqrt Hx := by
    rw [aux_sym_1270, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hnx (mul_nonneg h_step_14704 aux_sym_9449)
  have h_step_7185 : 0 ≤ distSumDef ν := aux_le_lem_9430 ν
  have hby : ∑ P ∈ Qs, Real.log (P : ℕ) * γ P ≤ aux_sym_2836 ν y := by
    show _ ≤ ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b y ((w.A.pl P).aux_sym_344 (t • x))
    exact Finset.sum_le_sum fun P hP =>
      mul_le_mul_of_nonneg_left (hγ P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have aux_sym_3898 : aux_sym_2836 ν (y ⊞₂ ρ • x) - aux_sym_2836 ν (ρ • x) ≤
      t * L * (aux_sym_6129 y x + aux_sym_2804 y ^ 2 / (2 * ρ)) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (y ⊞₂ ρ • x) ((w.A.pl P).aux_sym_344 (t • x)) -
        ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (ρ • x) ((w.A.pl P).aux_sym_344 (t • x)) ≤ _
    rw [← Finset.sum_sub_distrib, hL, mul_comm (t : ℝ), mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun P _ => ?_
    have aux_sym_5417 : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ aux_sym_5417
    have aux_sym_10764 := (le_abs_self _).trans ((w.A.pl P).dist_le_lem_175 (y ⊞₂ ρ • x) ((w.A.pl P).aux_sym_344 (t • x)))
    rw [(w.A.pl P).dist_eq_lem_21, h_step_46732 _ h_step_1830, h_step_46732 _ h_step_43312, aux_eq_lem_14871] at aux_sym_10764
    have hlo := ((w.A.pl P).dist_eq_zero_lem_4 (ρ • x) (t • x)).1
    rw [h_step_46732 _ hp0, h_step_46732 _ h_step_43312, aux_sym_3973, aux_sym_2604] at hlo
    have hk' := mul_le_mul_of_nonneg_left (le_of_nnreal_lem_40 y x h_step_22640) aux_sym_9449
    have e1 : (t : ℝ) * (aux_sym_2804 (y ⊞₂ ρ • x) * aux_sym_2804 x - ρ * aux_sym_2804 x ^ 2) =
        aux_sym_2804 (y ⊞₂ ρ • x) * (t * aux_sym_2804 x) - ρ * t * aux_sym_2804 x ^ 2 := by ring
    linarith
  have hw₁ := (abs_le.mp (dist_le_lem_314 ν w₁ y)).1
  have h_step_3732 : dist w₁ y * distSumDef ν ≤ o * distSumDef ν := mul_le_mul_of_nonneg_right hd₁ h_step_7185
  have hdist : dist v (y ⊞₂ ρ • x) ≤ o + 1 / T := by
    have h1 := dist_triangle v (w₁ ⊞₂ ρ • x) (y ⊞₂ ρ • x)
    have h2 := dist_lem_19 w₁ (ρ • x) y (ρ • x)
    rw [dist_self] at h2
    linarith
  have h_step_51869 := (abs_le.mp (dist_le_lem_314 ν v (y ⊞₂ ρ • x))).2
  have hvv' : dist v (y ⊞₂ ρ • x) * distSumDef ν ≤ (o + 1 / T) * distSumDef ν :=
    mul_le_mul_of_nonneg_right hdist h_step_7185
  have h_step_50950 := mul_le_mul_of_nonneg_right hE h_step_7185
  have h_step_1806 : (2 * o + 2 * (1 / T)) * distSumDef ν ≤ 100 * t * L * (o + 1 / T) * Real.sqrt Hx := by
    have h1 : (2 * o + 2 * (1 / T)) * distSumDef ν ≤ (2 * (o + 1 / T)) * (L * t * Real.sqrt Hx) :=
      mul_le_mul (by linarith) hts' h_step_7185 (by positivity)
    have h2 : 0 ≤ (o + 1 / T) * (L * t * Real.sqrt Hx) := by positivity
    have aux_sym_7858 : 100 * (t : ℝ) * L * (o + 1 / T) * Real.sqrt Hx = 100 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by
      ring
    have aux_sym_755 : 2 * (o + 1 / T) * (L * t * Real.sqrt Hx) = 2 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by ring
    linarith
  have e2 : (2 * o + 2 * (1 / T)) * distSumDef ν =
      o * distSumDef ν + (o + 1 / T) * distSumDef ν + 1 / T * distSumDef ν := by ring
  refine ⟨v, ⟨aux_sym_6589.fin, aux_sym_6589.mean, aux_sym_6589.range, ?_⟩, hdist⟩
  linarith only [h_step_15461, h_step_41229, hw₁, h_step_3732, h_step_51869, hvv', h_step_50950, hby, aux_sym_3898, h_step_1806, e2]

end aux_sym_10207
