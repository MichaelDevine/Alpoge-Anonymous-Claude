module
public import Proofs.Measure.MeasurePolyPrime4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10033

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem dist_card_le_of_finset_lem_2 (N : Finset (OnePoint K)) (z z' : OnePoint K → aux_sym_6424 M) {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207)
    (s : OnePoint K) (x : aux_sym_6424 M) {D δ ε ε' : ℝ} (hD : D ≤ AuxNs4528.AuxNs6552 N z' ξ) (hn : aux_sym_2804 ξ ^ 2 ≤ D + ε)
    (hz : ∀ v ∈ N, dist (z v) (z' v) ≤ δ) (hx : dist (ξ.aux_sym_347 s) x ≤ ε') :
    dist (aux_sym_10283 p N z s) x ^ 2 ≤
      2 * (aux_sym_2804 (aux_sym_48 p N z) ^ 2 - D) + 2 * ε + 4 * N.card * δ * aux_sym_2804 ξ + 2 * ε' ^ 2 := by
  have hs := (aux_lem_17755 p N z).aux_sym_9212 hξ
  have h_step_16964 : 0 ≤ aux_sym_2804 ξ := aux_sym_6881 ξ
  have aux_sym_8921 : AuxNs4528.AuxNs6552 N z' ξ - N.card * δ * aux_sym_2804 ξ ≤ AuxNs4528.AuxNs6552 N z ξ := by
    unfold AuxNs4528.AuxNs6552
    have hsum : ∑ v ∈ N, AuxNs4528.aux_sym_281 v (z' v) ξ - ∑ v ∈ N, AuxNs4528.aux_sym_281 v (z v) ξ ≤ ∑ _v ∈ N, δ * aux_sym_2804 ξ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v aux_sym_6589 => ?_
      have h1 := AuxNs4528.dist_le_lem_345 (ξ := ξ) (s := v) (z := z' v) (z' := z v)
      have h2 : dist (z' v) (z v) ≤ δ := by rw [dist_comm]; exact hz v aux_sym_6589
      nlinarith [dist_nonneg (x := z' v) (y := z v)]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith
  have h_step_23817 : dist (aux_sym_10283 p N z s) x ≤ dist (aux_sym_48 p N z) ξ + ε' := by
    rw [← aux_eq_lem_14502 p N z s]
    calc dist ((aux_sym_48 p N z).aux_sym_347 s) x ≤ dist ((aux_sym_48 p N z).aux_sym_347 s) (ξ.aux_sym_347 s) + dist (ξ.aux_sym_347 s) x := dist_triangle _ _ _
      _ ≤ dist (aux_sym_48 p N z) ξ + ε' := add_le_add (AuxNs4528.dist_le_lem_139 _ _ _) hx
  have aux_sym_6653 : 0 ≤ dist (aux_sym_10283 p N z s) x := dist_nonneg
  have hsq : dist (aux_sym_10283 p N z s) x ^ 2 ≤ (dist (aux_sym_48 p N z) ξ + ε') ^ 2 := pow_le_pow_left₀ aux_sym_6653 h_step_23817 2
  have hcomm : dist ξ (aux_sym_48 p N z) = dist (aux_sym_48 p N z) ξ := dist_comm _ _
  rw [hcomm] at hs
  nlinarith [sq_nonneg (dist (aux_sym_48 p N z) ξ - ε')]

end aux_sym_9833
