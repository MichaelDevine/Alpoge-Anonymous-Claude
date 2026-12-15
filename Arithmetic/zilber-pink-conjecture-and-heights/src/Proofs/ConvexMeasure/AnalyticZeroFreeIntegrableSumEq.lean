module

public import Proofs.ConvexMeasure.AnalyticZeroFreeSumMem548

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology ConvexMeasureNs608

theorem integrable_sum_eq_lem_6 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u => (∑ k, a k * rexp (-r k * u)) * D (t + u)) (Set.Ioi 0) := by
  have h : IntegrableOn (fun u => ∑ k, a k * (rexp (-r k * u) * D (t + u))) (Set.Ioi 0) :=
    integrable_finsetSum _ fun k _ => (integrable_eq_lem_62 hD (hr k) ht).const_mul (a k)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Finset.sum_mul, mul_assoc]

theorem sum_mem_lem_2016 {ι : Type*} (s : Finset ι) {n : ℕ} {a r : Fin n → ℝ}
    {D : ι → ℝ → ℝ} {L : ι → NNReal} (hr : ∀ k, 0 < r k) (hD : ∀ i, LipschitzWith (L i) (D i))
    {t : ℝ} (ht : 0 ≤ t) :
    IsSumIntegralLePred a r (fun v => ∑ i ∈ s, D i v) t = ∑ i ∈ s, IsSumIntegralLePred a r (D i) t := by
  unfold IsSumIntegralLePred
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => integrable_sum_eq_lem_6 hr (hD i) ht

theorem sum_mem_lem_906 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ) (X : ℝ) :
    logPrimeSumDef_2 (fun p => ∑ i ∈ s, a i p) X = ∑ i ∈ s, logPrimeSumDef_2 (a i) X := by
  unfold logPrimeSumDef_2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]

theorem sum_mem_lem_174 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ)
    (α : ι → ℝ) (t : ℝ) :
    integralDef_38 (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, integralDef_38 (a i) (α i) t := by
  unfold integralDef_38
  rw [← intervalIntegral.integral_finsetSum fun i _ =>
    (convex_measure_eq_of_cont_lem_50 (a i) (α i)).intervalIntegrable 0 t]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [sum_mem_lem_906, Finset.sum_mul, Finset.sum_sub_distrib]

end AnalyticZeroFree
