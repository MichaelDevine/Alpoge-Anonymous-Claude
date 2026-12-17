module

public import Proofs.Matrix.MatrixPrimeLogLe
public import Proofs.Matrix.MatrixSubmoduleLogLe

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020
namespace AuxNs4796
open aux_sym_279 aux_sym_10033
variable {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k) {p : ℤ × ℤ} (ν : AuxNs3 A) {𝔓 : Fin k → Finset Nat.Primes}

theorem aux_lem_13978 (hc : IsCoprime p.1 p.2) (hp : E.aux_sym_10349 (aux_sym_154 p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (j : ℕ) :
    d.logSumDef_23 ν (E.aux_decl_973 (j + 1)) - d.logSumDef_23 ν (E.aux_decl_973 j) + aux_sym_3844.aux_sym_6360 (E.aux_decl_973 j) * ht p - 2 * aux_sym_9945 (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).aux_sym_181) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
        aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.aux_sym_7820 ℓ ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j))
        ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.aux_sym_10069 (E.aux_decl_973 (j + 1)) (aux_sym_8762 p (j + 1)) ≤ d.logSumDef_23 ν ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) := by
  classical
  have aux_sym_10069 := d.log_sum_le_of_matrix_lem ν (aux_sym_8762 p (j + 1)) (aux_lem_26930 _ E.fin (j + 1)) (Finset.univ.biUnion 𝔓)
    ((Finset.disjoint_biUnion_left _ _ _).2 fun v _ => hν v)
  have div := aux_le_lem_4700 d ν hc (aux_lem_26930 _ E.fin j)
  have tau := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (nnreal_le_lem_19 ℓ E d hp v (j + 1)) (Real.log_natCast_nonneg ℓ)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h, aux_eq_lem_1661 E hp, aux_eq_lem_13550 E hp] at aux_sym_10069
  simp only [aux_eq_lem_13550 E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tau
  have main : (∑ v, (E.R v - (E.z v).aux_sym_181) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ *
        ((E.R v - (E.z v).aux_sym_181) * padicValInt ℓ (E.u v p) * aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  linarith

theorem aux_lem_504 (hc : IsCoprime p.1 p.2) (hp : E.aux_sym_10349 (aux_sym_154 p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.aux_sym_5734, d.aux_sym_10069 (E.aux_decl_973 (j + 1)) (aux_sym_8762 p (j + 1)) ≤
      j * ht p * aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) + V j + 3 * aux_sym_9945 (4 * E.aux_sym_5734 + 1)) :
    d.logSumDef_23 ν (E.aux_decl_973 (2 * E.aux_sym_5734)) + ht p * (aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)) ^ 2 - E.aux_sym_5734 ^ 2) +
      (E.aux_sym_5734 + (E.aux_sym_347 (aux_sym_154 p)).aux_sym_181) * ∑ v, (E.R v - (E.z v).aux_sym_181) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.aux_sym_5734) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.logNnrealDef ℓ (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.aux_sym_5734), V j -
      d.aux_sym_7532 ν (E.aux_sym_347 (aux_sym_154 p)) := by
  have int := aux_lem_3719 E hp
  set y := E.aux_sym_347 (aux_sym_154 p)
  set L := ∑ v, (E.R v - (E.z v).aux_sym_181) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.aux_sym_7820 ℓ (y.step (E.aux_sym_5734 - j))
    ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), ((d.logSumDef_23 ν (E.aux_decl_973 (j + 1)) - d.logSumDef_23 ν (E.aux_decl_973 j)) +
      ht p * (aux_sym_3844.aux_sym_6360 (E.aux_decl_973 j) - j * aux_sym_3844.aux_sym_6360 (y.step (E.aux_sym_5734 - j))) + aux_sym_3844.aux_sym_6360 (y.step (E.aux_sym_5734 - j)) * L -
      5 * aux_sym_9945 (4 * E.aux_sym_5734 + 1)) ≤ ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (b j + V j + d.logSumDef_23 ν (y.step (E.aux_sym_5734 - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [aux_lem_13978 d E ν hc hp hd hν j, hV j hj, aux_lem_27594 (show 2 * j + 1 ≤ 4 * E.aux_sym_5734 + 1 by omega)]
  have aux_sym_6923 : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.logNnrealDef ℓ (E.u v p) y (E.z v) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [logNnrealDef, finset_sum_eq_lem_53 ℓ int _ ((A.pl ℓ).dist_nnreal_eq_zero_lem _ 0).2.1, ← Finset.mul_sum,
      finset_sum_eq_lem_159 _ fun a => A.aux_sym_7820 ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.aux_sym_5734), d.logSumDef_23 ν (y.step (E.aux_sym_5734 - j)) = -d.aux_sym_7532 ν y := by
    rw [d.finset_sum_eq_lem_72 ν (aux_lem_29929 _ E.fin _) int, neg_neg, finset_sum_eq_lem_159 _ fun a => d.logSumDef_23 ν (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * aux_sym_9945 _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => d.logSumDef_23 ν (E.aux_decl_973 j), AuxStruct26.Sub.aux_eq_lem_13290 (E.aux_decl_973 0) ⊥, d.aux_eq_zero_lem_23,
    finset_sum_mem_lem_47 E hp, finset_sum_eq_lem_91 int, aux_sym_6923, height, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at steps
  linarith [aux_le_lem_7763 E.aux_sym_5734]

theorem aux_le_lem_6139 (hc : IsCoprime p.1 p.2) (hp : E.aux_sym_10349 (aux_sym_154 p)) {j : ℕ} (hj : j < 2 * E.aux_sym_5734) :
    d.aux_sym_10069 (E.aux_decl_973 (j + 1)) (aux_sym_8762 p (j + 1)) ≤
      j * ht p * aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) + 0 + 3 * aux_sym_9945 (4 * E.aux_sym_5734 + 1) := by
  have aux_sym_10069 := aux_le_lem_8454 d hc (aux_lem_26930 _ E.fin (j + 1))
  rw [aux_eq_lem_13550 E hp] at aux_sym_10069
  linarith [aux_lem_27594 (show j + 2 ≤ 4 * E.aux_sym_5734 + 1 by omega), aux_le_lem_949 (4 * E.aux_sym_5734 + 1)]

theorem log_le_lem_821 (hp : E.aux_sym_10349 (aux_sym_154 p)) {v : Fin k} (aux_sym_6589 : E.aux_sym_9587 v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.aux_sym_5734) :
    d.aux_sym_10069 (E.aux_decl_973 (j + 1)) (aux_sym_8762 p (j + 1)) ≤ j * ht p * aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) +
      (d.aux_decl_785 (auxDef_3996 (E.z v) (E.R v)) (matrixDef_321 (p.2 / p.1) (E.R v)) ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) -
        aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * aux_sym_9945 (4 * E.aux_sym_5734 + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [AuxNs3693.u, aux_sym_6589] using aux_ne_zero_lem_900 E hp v
  have range : E.R v ≤ E.aux_sym_5734 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have aux_sym_10069 := log_le_lem_218 d h₀ h (E.fin v) (E.int v) (aux_lem_26930 _ E.fin (j + 1)) (aux_le_lem_5238 E aux_sym_6589 _)
  rw [aux_eq_lem_13550 E hp] at aux_sym_10069
  linarith [aux_lem_27594 (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.aux_sym_5734 + 1 by omega)]

theorem log_finset_mem_lem_4 {y : A.M.F} {R' : ℕ} (hy : AuxNs2652 y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.aux_decl_785 (auxDef_3996 z R) (matrixDef_321 x R) (y.step (R' - j)) -
      aux_sym_3844.aux_sym_6360 (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.aux_sym_8246 y z R' R x - (R' + y.aux_sym_181) * ((R - z.aux_sym_181) * Real.log |(x : ℝ)|) := by
  rw [AuxNs273.aux_sym_8246, finset_sum_eq_lem_159 _ fun a => d.aux_decl_785 (auxDef_3996 z R) (matrixDef_321 x R) (y.step a) -
    aux_sym_3844.aux_sym_6360 (y.step a) * (z.aux_sym_181 * Real.log |(x : ℝ)|)]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, finset_sum_eq_lem_91 hy]
  ring

end AuxNs4796
end aux_sym_4249
