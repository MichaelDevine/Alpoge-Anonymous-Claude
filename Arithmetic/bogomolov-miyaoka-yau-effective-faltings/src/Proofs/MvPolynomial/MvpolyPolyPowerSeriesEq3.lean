import Proofs.General.AuxLemmas912
import Proofs.Derivation.DerivationMvpolyLaurentEq2
import Proofs.Derivation.DerivationMvpolyPolyMem3

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs1528
open AuxNs3968

variable {R : Type} [CommRing R]

private lemma laurent_aeval_of_power_series_lem {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    HahnSeries.ofPowerSeries ℤ R (aeval u P) = aeval (fun i => HahnSeries.ofPowerSeries ℤ R (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, laurent_alg_hom_eq_lem_28, PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma aeval_lem_18 {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    PowerSeries.constantCoeff (aeval u P) = eval (fun i => PowerSeries.constantCoeff (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma laurent_coeff_eq_zero_of_power_series_lem (p : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  simpa [hn] using this

private lemma power_series_laurent_eq_lem_13 (p : PowerSeries R) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff 0 = PowerSeries.constantCoeff p := by
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) p 0
  simpa using this

theorem laurent_eq_of_eval_lem (δ : ℕ) (G : AuxNs781 R) (hG : G.IsHomogeneous δ) (h0 : eval ![0, 1, 0] G = 0)
    (hu : IsUnit (aux_sym_5438 G (![0, 1, 0] : Fin 3 → R) 2)) :
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ laurentDef_15 G ![0, 1, 0] X ρ := by
  classical
  set φ := HahnSeries.ofPowerSeries ℤ R with hφ
  let v : Fin 3 → PowerSeries R := ![PowerSeries.X, 1, 0]
  let f := MvPolynomial.aeval (fun j => if j = 2 then Polynomial.X else Polynomial.C (v j)) G
  have h_step_8070 : ∀ a : PowerSeries R, PowerSeries.constantCoeff a = 0 →
      (fun i => PowerSeries.constantCoeff (Function.update v 2 a i)) = ![0, 1, 0] := by
    intro a ha
    funext j; fin_cases j <;> simp [v, ha]
  have h_step_31858 : aux_sym_5438 G (![0, 1, 0] : Fin 3 → R) 2 = eval ![0, 1, 0] (pderiv 2 G) := by
    simp [aux_sym_5438]
  have h₁ : f.eval 0 ∈ Ideal.span {(PowerSeries.X : PowerSeries R)} := by
    rw [AuxNs3344.AuxNs1996.DerivationMvpolyNs29.mvpoly_aeval_eq_lem_24, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
      aeval_lem_18, h_step_8070 0 (map_zero _), h0]
  have h₂ : IsUnit (f.derivative.eval 0) := by
    rw [AuxNs3344.AuxNs1996.DerivationMvpolyNs29.mvpoly_aeval_eq_lem_58, AuxNs3344.AuxNs1996.DerivationMvpolyNs29.mvpoly_aeval_eq_lem_24, PowerSeries.isUnit_iff_constantCoeff,
      aeval_lem_18, h_step_8070 0 (map_zero _), ← h_step_31858]
    exact hu
  obtain ⟨a, ha, ha0⟩ := AuxNs3344.AuxNs1996.DerivationMvpolyNs29.mem_of_poly_ideal_lem_2 _ f 0 h₁ h₂
  rw [sub_zero, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at ha0
  rw [Polynomial.IsRoot, AuxNs3344.AuxNs1996.DerivationMvpolyNs29.mvpoly_aeval_eq_lem_24] at ha
  set u := Function.update v 2 a with hu'
  have hcu := h_step_8070 a ha0
  have hg2 : IsUnit (aeval u (pderiv 2 G)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, aeval_lem_18, hcu, ← h_step_31858]
    exact hu
  set X : Fin 3 → R⸨X⸩ := fun i => φ (u i) with hX
  set w : R⸨X⸩ := φ ↑(hg2.unit⁻¹) with hw
  have h_step_54353 : X 0 = HahnSeries.single 1 1 := by
    simp [hX, u, v, hφ, HahnSeries.ofPowerSeries_X]
  have hX1 : X 1 = 1 := by simp [hX, u, v]
  have hGX : aeval X G = 0 := by
    rw [hX, ← laurent_aeval_of_power_series_lem, ha, map_zero]
  have h_step_40088 : ∀ i, aeval X (pderiv i G) = φ (aeval u (pderiv i G)) := fun i => by
    rw [hX, laurent_aeval_of_power_series_lem]
  have h_step_17737 : w * aeval X (pderiv 2 G) = 1 := by
    rw [h_step_40088, hw, ← map_mul, IsUnit.val_inv_mul, map_one]
  have hD1 : LaurentSeries.hasseDeriv R 1 (HahnSeries.single (1 : ℤ) (1 : R)) = 1 := by
    rw [LaurentSeries.hasseDeriv_single]
    simp
  have hD0 : LaurentSeries.hasseDeriv R 1 (1 : R⸨X⸩) = 0 := by
    rw [← HahnSeries.single_zero_one, LaurentSeries.hasseDeriv_single]
    simp
  have hchain := AuxNs3344.AuxNs1996.DerivationMvpolyNs41.aeval_lem_11 X G
  simp only [hGX, map_zero, Fin.sum_univ_three, h_step_54353, hX1, LaurentSeries.derivative_apply, hD1, hD0,
    mul_one, mul_zero, add_zero] at hchain
  have h_step_15736 := congrArg (aeval X) hG.sum_X_mul_pderiv
  rw [map_nsmul, hGX, smul_zero, map_sum, Fin.sum_univ_three] at h_step_15736
  simp only [map_mul, aeval_X, h_step_54353, hX1, one_mul] at h_step_15736
  refine ⟨X, -w, h_step_54353, hX1, hGX, fun i => ⟨?_, fun n hn => laurent_coeff_eq_zero_of_power_series_lem _ hn⟩,
    fun n hn => ?_, ?_, ?_⟩
  · rw [power_series_laurent_eq_lem_13]
    exact congrFun hcu i
  · rw [HahnSeries.coeff_neg, hw, laurent_coeff_eq_zero_of_power_series_lem _ hn, neg_zero]
  · rw [HahnSeries.coeff_neg, hw, power_series_laurent_eq_lem_13]
    exact ((hg2.unit⁻¹).isUnit.map _).neg
  · funext j
    fin_cases j <;> simp [cross_apply, aux_sym_5438, h_step_54353, hX1, hD0, hD1]
    · linear_combination (-(LaurentSeries.hasseDeriv R 1 (X 2))) * h_step_17737 + (-w) * hchain
    · linear_combination (-(X 2) + HahnSeries.single 1 1 * LaurentSeries.hasseDeriv R 1 (X 2)) * h_step_17737 +
        w * h_step_15736 + (HahnSeries.single 1 1 * w) * hchain
    · linear_combination (-1 : R⸨X⸩) * h_step_17737

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs1528
