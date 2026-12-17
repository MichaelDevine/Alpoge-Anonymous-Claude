module
public import Proofs.Measure.MeasurableMeasureIntegrableEq54

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833
open aux_sym_4249 MeasureTheory

theorem exp_log_le_of_finset_lem_6 {σ : Type} [Fintype σ] {g : aux_sym_6503} {L : ℕ} (aux_sym_8806 : σ → AuxStruct14 g L) (iA aux_sym_6470 : σ → ℕ)
    (hK : g.K ≤ 2 * L) (hL : ∀ α, L ≤ iA α ∧ iA α ≤ aux_sym_6470 α ∧ aux_sym_6470 α ≤ g.K)
    (h1 : ∀ α i, iA α ≤ i → i < aux_sym_6470 α → (aux_sym_8806 α).aux_sym_8806 i = 1) (h0 : ∀ α i, aux_sym_6470 α ≤ i → (aux_sym_8806 α).aux_sym_8806 i = 0)
    {r : σ → ℝ} {F : σ → ℝ → ℝ} {m c M j₀ vr w a aux_sym_6518 B top ϑ : ℝ}
    (hD : ∀ α, MeasurableStruct (r α) (aux_sym_8806 α).n (F α) (aux_sym_8806 α).finsetIndicatorSumDef m c M j₀ vr a top)
    (h_step_714 : vr = Real.exp (L * g.η)) (aux_sym_1391 : j₀ = g.β * vr) (hH : ∀ α, r α * a = g.β * Real.exp (aux_sym_6470 α * g.η))
    (hw : 0 < w) (hm : 0 < m) (ha : a = m ^ 2 * w) (h_step_30784 : 0 ≤ aux_sym_6518) (h_step_17927 : aux_sym_6518 * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * aux_sym_6518 * auxDef_2503 (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * (aux_sym_8806 α).finsetIndicatorSumDef (r α * μ) ≤
      (∑ α, r α) * aux_sym_6518 * auxDef_2503 (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * ((aux_sym_8806 α).n : ℝ) ≤ 4 * (∑ α, r α) * aux_sym_6518 + Fintype.card σ * B)
    (Ps : Finset Nat.Primes) (hP : ∀ P ∈ Ps, ∀ α, 4 * (r α * a) / (P : ℕ) ≤ g.β * Real.exp (iA α * g.η))
    (aux_sym_4395 : 0 ≤ ϑ) (s : σ → Nat.Primes → ℝ)
    (hs : ∀ α, ∀ P ∈ Ps, s α P = depth (F α) (aux_sym_8806 α).finsetIndicatorSumDef j₀ vr (r α * a / (P : ℕ)) ∨
      (s α P = 0 ∧ depth (F α) (aux_sym_8806 α).finsetIndicatorSumDef j₀ vr (r α * a / (P : ℕ)) ≤ ϑ)) :
    (∑ α, r α) * aux_sym_6518 * a * ∑ P ∈ Ps, Real.log (P : ℕ) *
        (integralDef_11 (m ^ 2 / (P : ℕ)) / m ^ 2 -
          integralDef_11 (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ∑ P ∈ Ps, Real.log (P : ℕ) * (∑ α, (4 * (aux_sym_8806 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
    ∑ P ∈ Ps, Real.log (P : ℕ) * ∑ α, ((g.aux_sym_4361 (iA α) (aux_sym_6470 α)).aux_sym_5421 (r α * a) (s α P) (P : ℕ) +
      ((aux_sym_8806 α).auxDef_13255 (iA α)).aux_sym_5421 (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
      s α P * Real.log (P : ℕ)) := by
  have hper : ∀ P ∈ Ps, (∑ α, r α) * aux_sym_6518 * a *
        (integralDef_11 (m ^ 2 / (P : ℕ)) / m ^ 2 -
          integralDef_11 (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ((∑ α, (4 * (aux_sym_8806 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η))) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
      ∑ α, ((g.aux_sym_4361 (iA α) (aux_sym_6470 α)).aux_sym_5421 (r α * a) (s α P) (P : ℕ) +
        ((aux_sym_8806 α).auxDef_13255 (iA α)).aux_sym_5421 (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
        s α P * Real.log (P : ℕ)) := by
    intro P hPs
    have hP2 : 2 ≤ (P : ℕ) := P.2.two_le
    have h_step_5230 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (show 0 < (P : ℕ) by omega)
    have hI := integral_card_le_lem_3 (n := fun α => ((aux_sym_8806 α).n : ℝ)) (t := fun α => (aux_sym_8806 α).finsetIndicatorSumDef)
      hD hw hm ha h_step_30784 h_step_17927 hB hF ht hn h_step_5230
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun α _ => integral_exp_le_lem_7 (aux_sym_8806 α) hK (hL α).1 (hL α).2.1
      (hL α).2.2 (h1 α) (h0 α) (hD α) h_step_714 aux_sym_1391 (hH α) hP2 (hP P hPs α) aux_sym_4395 (hs α P hPs))
    have hsplit : ∀ (f x : σ → ℝ), ∑ α, (f α - x α) = ∑ α, f α - ∑ α, x α :=
      fun f x => Finset.sum_sub_distrib _ _
    have key : ∑ α, ((∫ μ in Set.Ioc 0 (r α * a / (P : ℕ)), depth (F α) (aux_sym_8806 α).finsetIndicatorSumDef j₀ vr μ / μ) -
          4 * (aux_sym_8806 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) - ϑ * Real.log (r α * a / g.β) -
          4 * g.η * s α P * (g.K * g.η)) =
        ∑ α, (∫ μ in Set.Ioc 0 (r α * a / (P : ℕ)), depth (F α) (aux_sym_8806 α).finsetIndicatorSumDef j₀ vr μ / μ) -
          ∑ α, (4 * (aux_sym_8806 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) := by
      rw [← hsplit]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    linarith
  have h_step_7688 := Finset.sum_le_sum (fun P hPs => mul_le_mul_of_nonneg_left (hper P hPs)
    (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le : (1 : ℝ) ≤ ((P : ℕ) : ℝ))))
  refine le_trans (le_of_eq ?_) h_step_7688
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  ring

end aux_sym_9833
