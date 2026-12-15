module

public import Proofs.CoreArithmetic.ConductorCountCoprimeEqZero

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

private lemma witt_subspace_eq_lem_432 {m : ℕ} (hm : m ≠ 0) (c : ℝ) :
    sumDef_338 m (fun _ _ => c) = c := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [sumDef_338, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

private lemma witt_subspace_le_lem_1328 {m : ℕ} {φ ψ : ℤ → ℤ → ℝ} (h : ∀ A B, φ A B ≤ ψ A B) :
    sumDef_338 m φ ≤ sumDef_338 m ψ := by
  unfold sumDef_338
  gcongr with a _ b _
  exact h _ _

private lemma witt_subspace_le_lem_1214 {m : ℕ} {φ : ℤ → ℤ → ℝ} (h : ∀ A B, 0 ≤ φ A B) :
    0 ≤ sumDef_338 m φ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _ _) (by positivity)

private lemma witt_subspace_eq_lem_1990 (m : ℕ) (c : ℝ) (φ : ℤ → ℤ → ℝ) :
    sumDef_338 m (fun A B => c * φ A B) = c * sumDef_338 m φ := by
  simp only [sumDef_338, ← Finset.mul_sum, mul_div_assoc]

private lemma prime_le_lem_44 (P : Prop) : 0 ≤ wittSubspaceDef_934 P := by
  unfold wittSubspaceDef_934
  split_ifs <;> norm_num

private lemma witt_subspace_eq_of_prime_lem_98 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    wittSubspaceDef_632 f (p ^ e) = sumDef_338 (p ^ (6 * e)) fun A B =>
      (wittSubspaceDef_1056 p e A B : ℝ) * IsWittSubspaceLtPred12 f p e A B ^ ((5 : ℝ) / 6) := by
  have h_step_hyp_63322 (A B : ℤ) : wittSubspaceDef_884 (p ^ e) A B = wittSubspaceDef_1056 p e A B := by
    rw [wittSubspaceDef_884, hp.factorization_pow, Finsupp.prod_single_index]
    simp [wittSubspaceDef_1056]
  have nat_deg_eq_of_mvpoly_poly_lem_12 (A B : ℤ) : wittSubspaceDef_886 f (p ^ e) A B = IsWittSubspaceLtPred12 f p e A B := by
    rw [wittSubspaceDef_886, hp.factorization_pow, Finsupp.prod_single_index]
    simp [IsWittSubspaceLtPred12]
  simp only [wittSubspaceDef_632, h_step_hyp_63322, nat_deg_eq_of_mvpoly_poly_lem_12]
  rw [show (p ^ e) ^ 6 = p ^ (6 * e) by ring]

private lemma witt_subspace_ne_zero_lem_226 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (prop_fld_1748 : p < 5)
    (k : ℕ) (A B : ℤ) :
    (wittSubspaceDef_1056 p (k + 2) A B : ℝ) * IsWittSubspaceLtPred12 f p (k + 2) A B ^ ((5 : ℝ) / 6) =
      wittSubspaceDef_934 (wittSubspaceDef_222 A B ≠ 0 ∧ IsWittSubspaceDvdPred2 p A B ∧ padicValDef p A B = k) *
        ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) := by
  have hs : IsWittSubspaceLtPred32 p A B := Or.inl prop_fld_1748
  have ht : IsWittSubspaceLtPred6 p A B = 0 := by simp [IsWittSubspaceLtPred6, prop_fld_1748]
  have nat_deg_eq_of_mvpoly_poly_lem_12 : IsWittSubspaceLtPred12 f p (k + 2) A B = (p : ℝ) ^ k / (p : ℝ) ^ f p A B := by
    simp [IsWittSubspaceLtPred12, prop_fld_1748]
  rw [nat_deg_eq_of_mvpoly_poly_lem_12, wittSubspaceDef_1056, wittSubspaceDef_934, wittSubspaceDef_744, ht, Nat.sub_zero]
  split_ifs <;> first | omega | simp_all

theorem prime_eq_lem_286 : IsCoreArithmeticEqPred1616 := by
  intro hd f p hp
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have prop_fld_1748 : p < 5 := by rcases hp with rfl | rfl <;> norm_num
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hnn (k : ℕ) (A B : ℤ) : 0 ≤ wittSubspaceDef_934 (wittSubspaceDef_222 A B ≠ 0 ∧ IsWittSubspaceDvdPred2 p A B ∧
      padicValDef p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) :=
    mul_nonneg (prime_le_lem_44 _) (by positivity)
  refine ⟨?_, fun k => ?_, fun k => ⟨witt_subspace_le_lem_1214 (hnn k), ?_⟩, ?_⟩
  · conv_lhs => rw [← pow_one p]
    rw [witt_subspace_eq_of_prime_lem_98 f hprime]
    have h (A B : ℤ) : (wittSubspaceDef_1056 p 1 A B : ℝ) * IsWittSubspaceLtPred12 f p 1 A B ^ ((5 : ℝ) / 6) = -1 := by
      simp [wittSubspaceDef_1056, IsWittSubspaceLtPred12, IsWittSubspaceLtPred32, prop_fld_1748]
    simp only [h]
    exact witt_subspace_eq_lem_432 (pow_ne_zero _ hprime.ne_zero) _
  · rw [witt_subspace_eq_of_prime_lem_98 f hprime, wittSubspaceDef_638]
    congr 1
    funext A B
    exact witt_subspace_ne_zero_lem_226 f prop_fld_1748 k A B
  · have matrix_linear_exists_lem_288 (A B : ℤ) : wittSubspaceDef_934 (wittSubspaceDef_222 A B ≠ 0 ∧ IsWittSubspaceDvdPred2 p A B ∧
          padicValDef p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) ≤
        ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) *
          wittSubspaceDef_934 (IsWittSubspaceDvdPred2 p A B ∧ (p : ℤ) ^ k ∣ wittSubspaceDef_222 A B) := by
      unfold wittSubspaceDef_934
      split_ifs with h1 h2
      · rw [mul_one, one_mul]
        exact Real.rpow_le_rpow (by positivity)
          (div_le_self (by positivity) (one_le_pow₀ hp1.le)) (by norm_num)
      · exact absurd ⟨h1.2.1, h1.2.2 ▸ padicValInt_dvd _⟩ h2
      · rw [zero_mul, mul_one]
        positivity
      · simp
    have matrix_linear_eq_lem_5150 : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) = (p : ℝ) ^ k * (p : ℝ) ^ (-(k : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
      ring_nf
    calc wittSubspaceDef_638 f p k
        ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * sumDef_338 (p ^ (6 * (k + 2))) fun A B =>
            wittSubspaceDef_934 (IsWittSubspaceDvdPred2 p A B ∧ (p : ℤ) ^ k ∣ wittSubspaceDef_222 A B) := by
          rw [← witt_subspace_eq_lem_1990]
          exact witt_subspace_le_lem_1328 matrix_linear_exists_lem_288
      _ ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * ((p : ℝ) ^ 12 / (p : ℝ) ^ k) := by
          gcongr
          exact hd p hp k _ (by omega)
      _ = (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6) := by
          rw [matrix_linear_eq_lem_5150]
          field_simp
  · have hm : 1 < p ^ (6 * (0 + 2)) := Nat.one_lt_pow (by norm_num) hprime.one_lt
    have h31 : wittSubspaceDef_222 1 1 = 31 := by norm_num [wittSubspaceDef_222]
    have h_step_hyp_26672 : IsWittSubspaceDvdPred2 p 1 1 := by
      rcases hp with rfl | rfl <;> norm_num [IsWittSubspaceDvdPred2]
    have h_step_hyp_30152 : padicValDef p 1 1 = 0 := by
      rw [padicValDef, h31]
      exact padicValInt.eq_zero_of_not_dvd (by rcases hp with rfl | rfl <;> norm_num)
    refine div_pos (Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _ _)
      ⟨1, Finset.mem_range.2 hm, Finset.sum_pos' (fun _ _ => hnn _ _ _)
        ⟨1, Finset.mem_range.2 hm, ?_⟩⟩) (by positivity)
    have hD : wittSubspaceDef_222 1 1 ≠ 0 := by rw [h31]; norm_num
    simp only [Nat.cast_one, wittSubspaceDef_934, hD, h_step_hyp_26672, h_step_hyp_30152, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte, one_mul]
    positivity

end Corollaries.ConductorCount
