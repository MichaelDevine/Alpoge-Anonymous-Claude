import Proofs.WittSubspace.Subspace2FinPlaceDiscrPart2
section

namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
theorem core_arithmetic_le_lem_6230 {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) : 1 ≤ IsWittSubspaceLePred32 r a := by
  unfold IsWittSubspaceLePred32
  split_ifs with h
  · exact le_rfl
  · rw [not_le] at h
    exact Nat.div_pos (by nlinarith) (by omega)

theorem core_arithmetic_le_lem_348 {N : ℕ} (r : ℕ) (a : Fin N → ℕ) :
    (IsWittSubspaceLePred32 r a - 1) * r ≤ Finset.univ.sup a := by
  unfold IsWittSubspaceLePred32
  split_ifs with h
  · simp
  · calc (Finset.univ.sup a / r - 1) * r ≤ Finset.univ.sup a / r * r :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ Finset.univ.sup a := Nat.div_mul_le_self _ _

theorem sum_le_lem_404 {N : ℕ} (a : Fin N → ℕ) : Finset.univ.sup a ≤ ∑ i, a i :=
  Finset.sup_le fun i _ => Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)

theorem core_arithmetic_le_lem_4164 {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    wittSubspaceDef_778 r a i ≤ r ^ 2 := by
  have hai : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  unfold wittSubspaceDef_778 IsWittSubspaceLePred32
  split_ifs with h
  · simpa using hai.trans h
  · rw [not_le] at h
    set M := Finset.univ.sup a
    have hr0 : 0 < r := by omega
    have hk : 1 ≤ M / r := Nat.div_pos (by nlinarith) hr0
    have hlt : M < M / r * r + r := Nat.lt_div_mul_add hr0
    have hM : M ≤ M / r * r ^ 2 := by nlinarith
    calc a i / (M / r) ≤ M / (M / r) := Nat.div_le_div_right hai
      _ ≤ r ^ 2 := Nat.div_le_of_le_mul (by linarith)

theorem core_arithmetic_le_lem_5032 {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    a i + 1 ≤ IsWittSubspaceLePred32 r a * wittSubspaceDef_778 r a i + IsWittSubspaceLePred32 r a := by
  have hk := core_arithmetic_le_lem_6230 hr a
  have h1 := Nat.div_add_mod (a i) (IsWittSubspaceLePred32 r a)
  have h2 := Nat.mod_lt (a i) (show 0 < IsWittSubspaceLePred32 r a by omega)
  unfold wittSubspaceDef_778
  omega

theorem core_arithmetic_eq_lem_890 : IsSumLePred40 := by
  intro N r a hr
  have hk := core_arithmetic_le_lem_6230 hr a
  have hsum : (∑ i, a i) + N ≤ IsWittSubspaceLePred32 r a * (∑ i, wittSubspaceDef_778 r a i) + N * IsWittSubspaceLePred32 r a := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => core_arithmetic_le_lem_5032 hr a i
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using this
  have h_le_hyp_5810 : (IsWittSubspaceLePred32 r a - 1) * r ≤ ∑ i, a i :=
    (core_arithmetic_le_lem_348 r a).trans (sum_le_lem_404 a)
  refine ⟨core_arithmetic_le_lem_4164 hr a, ?_, hk, fun h1 => ?_⟩
  · set A := ∑ i, a i
    set E := ∑ i, wittSubspaceDef_778 r a i
    set k := IsWittSubspaceLePred32 r a
    have h_le_hyp_6162 : ((k : ℝ) - 1) * r ≤ A := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
      rw [← this]; exact_mod_cast h_le_hyp_5810
    have hsum' : (A : ℝ) + N ≤ k * E + N * k := by exact_mod_cast hsum
    have h_finrank_lt_hyp_28 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have log_height_le_lem_26 : (k : ℝ) - 1 ≤ A / r := by rw [le_div_iff₀ h_finrank_lt_hyp_28]; exact h_le_hyp_6162
    have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left log_height_le_lem_26 hN
    rw [mul_div_assoc]
    nlinarith
  · unfold IsWittSubspaceLePred32
    split_ifs with h
    · exact h1
    · exact (Nat.div_le_self _ _).trans (sum_le_lem_404 a)

end ExplicitBounds.WittSubspaceNs696
