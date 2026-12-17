module

public import Proofs.Measure.MeasureIntegralDerivEq

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology AuxNs1989

theorem integrable_sum_of_nnreal_lem {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u => (∑ k, a k * rexp (-r k * u)) * D (t + u)) (Set.Ioi 0) := by
  have h : IntegrableOn (fun u => ∑ k, a k * (rexp (-r k * u) * D (t + u))) (Set.Ioi 0) :=
    integrable_finsetSum _ fun k _ => (integrable_of_nnreal_lem hD (hr k) ht).const_mul (a k)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Finset.sum_mul, mul_assoc]

theorem sum_eq_of_nnreal_finset_lem_19 {ι : Type*} (s : Finset ι) {n : ℕ} {a r : Fin n → ℝ}
    {D : ι → ℝ → ℝ} {L : ι → NNReal} (hr : ∀ k, 0 < r k) (hD : ∀ i, LipschitzWith (L i) (D i))
    {t : ℝ} (ht : 0 ≤ t) :
    integralSumDef a r (fun v => ∑ i ∈ s, D i v) t = ∑ i ∈ s, integralSumDef a r (D i) t := by
  unfold integralSumDef
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => integrable_sum_of_nnreal_lem hr (hD i) ht

theorem sum_eq_of_finset_lem_75 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ) (X : ℝ) :
    primeLogFinsetDef (fun p => ∑ i ∈ s, a i p) X = ∑ i ∈ s, primeLogFinsetDef (a i) X := by
  unfold primeLogFinsetDef
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]

theorem sum_mem_of_finset_lem_9 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ)
    (α : ι → ℝ) (t : ℝ) :
    integralDef_8 (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, integralDef_8 (a i) (α i) t := by
  unfold integralDef_8
  rw [← intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_exp_lem_6 (a i) (α i)).intervalIntegrable 0 t]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [sum_eq_of_finset_lem_75, Finset.sum_mul, Finset.sum_sub_distrib]

end aux_sym_9833
