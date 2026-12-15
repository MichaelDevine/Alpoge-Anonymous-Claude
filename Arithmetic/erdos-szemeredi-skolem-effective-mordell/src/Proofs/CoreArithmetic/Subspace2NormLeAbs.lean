module
public import Proofs.ArtinGalois.Subspace2SkolemZerosPeriodic

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Polynomial

private theorem norm_le_of_abs_sum_lem {k H : ℕ} (a : Fin k → ℤ) (ha : ∀ i, |a i| ≤ H)
    (z : ℂ) (hz : z ^ k = ∑ i : Fin k, (a i : ℂ) * z ^ (i : ℕ)) : ‖z‖ ≤ H + 1 := by
  by_contra hlt
  push Not at hlt
  set r := ‖z‖ with hr
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hr1 : 1 < r := by linarith
  have hsum : r ^ k ≤ H * ∑ i ∈ Finset.range k, r ^ i := by
    calc r ^ k = ‖z ^ k‖ := (norm_pow z k).symm
      _ = ‖∑ i : Fin k, (a i : ℂ) * z ^ (i : ℕ)‖ := by rw [hz]
      _ ≤ ∑ i : Fin k, ‖(a i : ℂ) * z ^ (i : ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin k, (H : ℝ) * r ^ (i : ℕ) := by
          gcongr with i
          rw [norm_mul, norm_pow, ← hr, Complex.norm_intCast]
          gcongr
          exact_mod_cast ha i
      _ = H * ∑ i ∈ Finset.range k, r ^ i := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => r ^ i) k]
  have h_eq_hyp_9550 := geom_sum_mul r k
  have hpos : 0 < r ^ k := pow_pos (by linarith) k
  have h1 : (r - 1) * r ^ k ≤ H * (r ^ k - 1) := by
    rw [← h_eq_hyp_9550]
    have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ r - 1 by linarith)
    linarith
  nlinarith

private theorem core_arithmetic_prop_of_sum_lem_22 (N : ℕ) (c : Fin N → ℤ) :
    sumDef_112 N c = X ^ N - ∑ i : Fin N, C (c (Fin.rev i)) * X ^ (i : ℕ) := by
  unfold sumDef_112
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp [Fin.revPerm_apply])

private theorem deg_sum_eq_zero_lem_2 (N : ℕ) (c : Fin N → ℤ) : (sumDef_112 N c).Monic := by
  rw [core_arithmetic_prop_of_sum_lem_22]
  exact monic_X_pow_sub (degree_sum_fin_lt _)

private theorem core_arithmetic_prop_of_sum_lem_128 {F : Type*} [Field F] {N : ℕ} (c : Fin N → ℤ)
    {x : F} (hx : aeval x (sumDef_112 N c) = 0) :
    x ^ N = ∑ i : Fin N, ((c (Fin.rev i) : ℤ) : F) * x ^ (i : ℕ) := by
  rw [core_arithmetic_prop_of_sum_lem_22] at hx
  simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, algebraMap_int_eq,
    Int.coe_castRingHom] at hx
  exact sub_eq_zero.mp hx

theorem core_arithmetic_eq_lem_16236 : AbsStruct114 := by
  intro K _ _ N M c hc x hx
  refine ⟨⟨sumDef_112 N c, deg_sum_eq_zero_lem_2 N c, by simpa [aeval_def] using hx⟩, ?_⟩
  intro σ
  have h := congrArg σ (core_arithmetic_prop_of_sum_lem_128 c hx)
  simp only [map_pow, map_sum, map_mul, map_intCast] at h
  have hb := norm_le_of_abs_sum_lem (fun i => c (Fin.rev i)) (fun i => hc (Fin.rev i)) (σ x) h
  exact_mod_cast hb

end Arithmetic2.Roth.Subspace2
