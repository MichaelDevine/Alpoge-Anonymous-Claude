module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeMono
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1578

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private theorem convex_measure_le_lem_2510 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_mono fun ω hω => h ω hω

private theorem abs_le_lem_756 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun ω => A ω ∨ B ω) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  have h : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union]
  rw [h]
  exact measureReal_union_le _ _

private theorem sum_exists_lem_258 {ι : Type} (s : Finset ι) (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, card_abs_prod_le_lem (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : card_abs_prod_le_lem (fun ω => ∃ i ∈ (∅ : Finset ι), A i ω) ≤ card_abs_prod_le_lem (fun _ => False) :=
      convex_measure_le_lem_2510 fun ω ⟨i, hi, _⟩ => absurd hi (Finset.notMem_empty i)
    refine h.trans (le_of_eq ?_)
    simp [card_abs_prod_le_lem]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h : card_abs_prod_le_lem (fun ω => ∃ j ∈ insert i s, A j ω) ≤ card_abs_prod_le_lem (fun ω => A i ω ∨ ∃ j ∈ s, A j ω) := by
      refine convex_measure_le_lem_2510 fun ω ⟨j, hj, hA⟩ => ?_
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Or.inl hA
      · exact Or.inr ⟨j, hj, hA⟩
    have h2 := abs_le_lem_756 (A i) fun ω => ∃ j ∈ s, A j ω
    linarith

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem zmod_eq_of_matrix_prime_lem_4 {sc : CoreArithmeticNs3364} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (g : Matrix σ σ ℤ) {P : Nat.Primes} (hP : P ∈ sc.ω.S) {X : ∀ α, towerBound → ZMod (q α)}
    {X' : ∀ α, towerBound → ZMod (q' α)} (hX : MatrixLinearNs1134 fun ω α => X α ω)
    (h_step_hyp_30444 : ∀ α, card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (X' α) ω ≠ ∑ β, g α β * core_arithmetic_iff_lem_206 (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4) :
    ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω α => E α ω) ∧
      (∀ α, card_abs_prod_le_lem (fun ω => E α ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (X α)) ω) ≤ sc.τ / 40) ∧
      ∀ α, card_abs_prod_le_lem (fun ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
        matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (X' α)) ω) ≤ sc.τ := by
  classical
  set N := Fintype.card σ with h_step_hyp_12946
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
  have he1 : sc.e ≤ 1 / 100 := h_ideal_eq_hyp_18.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have h_le_hyp_8702 : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have hτ1 : sc.τ ≤ 1 := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    exact sc.prop_fld_2020.trans (pow_le_one₀ h0 h1)
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have h_mem_hyp_3346 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
  have polynomial_rings_eq_lem_1442 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_step_hyp_47216 : ∀ α, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α) ≤ sc.τ / 40 := fun α => by
    have h1 := hq α
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.Y ^ sc.n / q α :=
      div_le_div_of_nonneg_right h_mem_hyp_3346 (polynomial_rings_eq_lem_1442 α).le
    have h3 : (N : ℝ) * (10 * sc.Y ^ sc.n / q α) = 10 * ((N : ℝ) * (sc.Y ^ sc.n / q α)) := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [h3] at h1
    linarith
  have hN1 : ∀ α : σ, (1 : ℝ) ≤ N := fun α => by
    haveI : Nonempty σ := ⟨α⟩
    exact_mod_cast Fintype.card_pos
  have matrix_linear_le_lem_796 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.τ / 40 := fun α => by
    have h0 : 0 ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α := by positivity
    have h1 := h_step_hyp_47216 α
    have h2 := hN1 α
    nlinarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ 1 := (matrix_linear_le_lem_796 α).trans (by linarith)
    rw [div_le_one (polynomial_rings_eq_lem_1442 α)] at h2
    exact_mod_cast h2
  obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := zmod_ne_of_prime_lem_2 hX hm
  refine ⟨E, h_step_hyp_57612, fun α => (h_le_hyp_11748 α).trans (matrix_linear_le_lem_796 α), fun α => ?_⟩
  have h_step_hyp_23802 : ∀ ω, (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
      matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (X' α)) ω →
      core_arithmetic_iff_lem_206 (X' α) ω ≠ ∑ β, g α β * core_arithmetic_iff_lem_206 (X β) ω ∨ ∃ β ∈ Finset.univ, E β ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (X β)) ω := by
    intro ω coeff_ne_zero_of_val_lem
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply coeff_ne_zero_of_val_lem
    simp only [matrixLinearDef_666, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [h1]
    push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    exact congrArg _ (h2 β (Finset.mem_univ β))
  have hsum : ∑ β, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β ≤ sc.τ / 40 := by
    have h1 : ∑ β, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β) ≤ ∑ _β : σ, sc.τ / 40 :=
      Finset.sum_le_sum fun β _ => h_step_hyp_47216 β
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_hyp_12946] at h1
    exact le_of_mul_le_mul_left h1 (by linarith [hN1 α])
  have s1 := (convex_measure_le_lem_2510 h_step_hyp_23802).trans (abs_le_lem_756 _ _)
  have s2 : card_abs_prod_le_lem (fun ω => ∃ β ∈ Finset.univ, E β ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (X β)) ω) ≤
      ∑ β, card_abs_prod_le_lem (fun ω => E β ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (X β)) ω) :=
    sum_exists_lem_258 Finset.univ fun β ω => E β ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (X β)) ω
  have witt_subspace_eq_lem_2272 : ∑ β, card_abs_prod_le_lem (fun ω => E β ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (X β)) ω) ≤ sc.τ / 40 :=
    (Finset.sum_le_sum fun β _ => h_le_hyp_11748 β).trans hsum
  linarith [h_step_hyp_30444 α]

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1578
