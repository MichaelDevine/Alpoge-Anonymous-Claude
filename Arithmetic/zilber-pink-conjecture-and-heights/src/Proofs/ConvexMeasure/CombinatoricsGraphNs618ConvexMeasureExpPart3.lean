module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville MeasureTheory

theorem convex_measure_prop_of_exp_lem_24 {σ : Type} [Fintype σ] {g : CoreArithmeticNs2422} {L : ℕ} (scheme_eq_lem_284 : σ → TowerConstants g L) (iA artinGaloisDef_970 : σ → ℕ)
    (hK : g.K ≤ 2 * L) (hL : ∀ α, L ≤ iA α ∧ iA α ≤ artinGaloisDef_970 α ∧ artinGaloisDef_970 α ≤ g.K)
    (h1 : ∀ α i, iA α ≤ i → i < artinGaloisDef_970 α → (scheme_eq_lem_284 α).scheme_eq_lem_284 i = 1) (h0 : ∀ α i, artinGaloisDef_970 α ≤ i → (scheme_eq_lem_284 α).scheme_eq_lem_284 i = 0)
    {r : σ → ℝ} {F : σ → ℝ → ℝ} {m c M j₀ vr w a inf_place_fld_8 B top ϑ : ℝ}
    (hD : ∀ α, MeasurableMonoStruct (r α) (scheme_eq_lem_284 α).n (F α) (scheme_eq_lem_284 α).IsSumLePred6 m c M j₀ vr a top)
    (h_step_hyp_868 : vr = Real.exp (L * g.η)) (prop_fld_236 : j₀ = g.β * vr) (hH : ∀ α, r α * a = g.β * Real.exp (artinGaloisDef_970 α * g.η))
    (hw : 0 < w) (hm : 0 < m) (ha : a = m ^ 2 * w) (h_le_hyp_8596 : 0 ≤ inf_place_fld_8) (h_le_hyp_4988 : inf_place_fld_8 * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * inf_place_fld_8 * convexMeasureDef_168 (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * (scheme_eq_lem_284 α).IsSumLePred6 (r α * μ) ≤
      (∑ α, r α) * inf_place_fld_8 * convexMeasureDef_168 (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * ((scheme_eq_lem_284 α).n : ℝ) ≤ 4 * (∑ α, r α) * inf_place_fld_8 + Fintype.card σ * B)
    (Ps : Finset Nat.Primes) (hP : ∀ P ∈ Ps, ∀ α, 4 * (r α * a) / (P : ℕ) ≤ g.β * Real.exp (iA α * g.η))
    (val_fld_2606 : 0 ≤ ϑ) (s : σ → Nat.Primes → ℝ)
    (hs : ∀ α, ∀ P ∈ Ps, s α P = depth (F α) (scheme_eq_lem_284 α).IsSumLePred6 j₀ vr (r α * a / (P : ℕ)) ∨
      (s α P = 0 ∧ depth (F α) (scheme_eq_lem_284 α).IsSumLePred6 j₀ vr (r α * a / (P : ℕ)) ≤ ϑ)) :
    (∑ α, r α) * inf_place_fld_8 * a * ∑ P ∈ Ps, Real.log (P : ℕ) *
        (integralDef_44 (m ^ 2 / (P : ℕ)) / m ^ 2 -
          integralDef_44 (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ∑ P ∈ Ps, Real.log (P : ℕ) * (∑ α, (4 * (scheme_eq_lem_284 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
    ∑ P ∈ Ps, Real.log (P : ℕ) * ∑ α, ((g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)).wittSubspaceDef_534 (r α * a) (s α P) (P : ℕ) +
      ((scheme_eq_lem_284 α).convexMeasureDef_840 (iA α)).wittSubspaceDef_534 (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
      s α P * Real.log (P : ℕ)) := by
  have hper : ∀ P ∈ Ps, (∑ α, r α) * inf_place_fld_8 * a *
        (integralDef_44 (m ^ 2 / (P : ℕ)) / m ^ 2 -
          integralDef_44 (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ((∑ α, (4 * (scheme_eq_lem_284 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η))) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
      ∑ α, ((g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)).wittSubspaceDef_534 (r α * a) (s α P) (P : ℕ) +
        ((scheme_eq_lem_284 α).convexMeasureDef_840 (iA α)).wittSubspaceDef_534 (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
        s α P * Real.log (P : ℕ)) := by
    intro P hPs
    have hP2 : 2 ≤ (P : ℕ) := P.2.two_le
    have h_lt_hyp_200 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (show 0 < (P : ℕ) by omega)
    have hI := convex_measure_prop_of_card_sum_lem_2 (n := fun α => ((scheme_eq_lem_284 α).n : ℝ)) (t := fun α => (scheme_eq_lem_284 α).IsSumLePred6)
      hD hw hm ha h_le_hyp_8596 h_le_hyp_4988 hB hF ht hn h_lt_hyp_200
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun α _ => convex_measure_prop_of_exp_lem_6 (scheme_eq_lem_284 α) hK (hL α).1 (hL α).2.1
      (hL α).2.2 (h1 α) (h0 α) (hD α) h_step_hyp_868 prop_fld_236 (hH α) hP2 (hP P hPs α) val_fld_2606 (hs α P hPs))
    have hsplit : ∀ (f x : σ → ℝ), ∑ α, (f α - x α) = ∑ α, f α - ∑ α, x α :=
      fun f x => Finset.sum_sub_distrib _ _
    have key : ∑ α, ((∫ μ in Set.Ioc 0 (r α * a / (P : ℕ)), depth (F α) (scheme_eq_lem_284 α).IsSumLePred6 j₀ vr μ / μ) -
          4 * (scheme_eq_lem_284 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) - ϑ * Real.log (r α * a / g.β) -
          4 * g.η * s α P * (g.K * g.η)) =
        ∑ α, (∫ μ in Set.Ioc 0 (r α * a / (P : ℕ)), depth (F α) (scheme_eq_lem_284 α).IsSumLePred6 j₀ vr μ / μ) -
          ∑ α, (4 * (scheme_eq_lem_284 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) := by
      rw [← hsplit]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    linarith
  have h_eq_hyp_1326 := Finset.sum_le_sum (fun P hPs => mul_le_mul_of_nonneg_left (hper P hPs)
    (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le : (1 : ℝ) ≤ ((P : ℕ) : ℝ))))
  refine le_trans (le_of_eq ?_) h_eq_hyp_1326
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  ring

end AnalyticZeroFree
