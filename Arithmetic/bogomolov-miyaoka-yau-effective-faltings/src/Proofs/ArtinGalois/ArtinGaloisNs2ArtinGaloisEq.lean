import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem artin_galois_eq_lem_2616 : CoreArithmeticNs2886 := by
  intro k hT hO hA hF hC hP L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE φ ε hφ hc hε
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hb
  obtain ⟨a, ha0, ha⟩ := mvpolyPolySumDef_62.both _ _ hφ.2 (hP L Ω F t hb hg ρ r E η ξ hE).2
  have hi : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => if matrixLinearDef_900 (b.1 a) = 0 then (0 : ℝ) else 1 :=
    mvpolyPolySumDef_62.map₂ (fun u _ => if u = 0 then (0 : ℝ) else 1) _ _ (by simp) (mvpolyPolySumDef_62.product a ha0).1 hφ
  set χ : ArtinGaloisDefsNs6 L t → ℝ := fun b => if matrixLinearDef_900 (b.1 a) = 0 then (0 : ℝ) else 1 with hχ
  have hm : 0 ≤ integrable_integral_eq_of_tendsto_lem χ := mvpolyPolySumDef_62.val_fld_2324.nonneg χ hi fun b => by
    simp only [hχ, Pi.zero_apply]
    split_ifs <;> norm_num
  have he : 0 < ε / (integrable_integral_eq_of_tendsto_lem χ + 1) := by positivity
  have hs : ConvexMeasureNs18 ((ε / (integrable_integral_eq_of_tendsto_lem χ + 1)) • χ) := mvpolyPolySumDef_62.map₂ (fun u _ => (ε / (integrable_integral_eq_of_tendsto_lem χ + 1)) * u) _ _ (by simp) hi hi
  have hy : ConvexMeasureNs18 (φ + (ε / (integrable_integral_eq_of_tendsto_lem χ + 1)) • χ) := mvpolyPolySumDef_62.map₂ (fun u v => u + v) _ _ (by simp) hφ hs
  set y := φ + (ε / (integrable_integral_eq_of_tendsto_lem χ + 1)) • χ with h_step_hyp_37684
  have good : ∀ b : ArtinGaloisDefsNs6 L t, b.1 a = 1 → ∀ n ≥ 3, ∃ d, CoreArithmeticNs3170 L t E n b.1 d (y b) := fun b h n hn => by
    obtain ⟨h0, S, M, hM, hS, hc⟩ := ha b h
    obtain ⟨G, hG⟩ := (hT L Ω F t hb hg E.X b S M hM.model ∅ hM).2.2 hS n hn
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M ∅ n G _ hM hG (by simpa [h_step_hyp_37684, hχ, h0, h, matrix_linear_eq_zero_lem_146] using hc)
  have all : ∀ b : ArtinGaloisDefsNs6 L t, ∃ n₀, ∀ n ≥ n₀, ∃ d, CoreArithmeticNs3170 L t E n b.1 d (y b) := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨3, good b h⟩
    obtain ⟨S, M, P, hM, hc⟩ := hc b _ he
    obtain ⟨n₀, hn₀⟩ := (hT L Ω F t hb hg E.X b S M hM.model P hM).2.1
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨G, hG⟩ := hn₀ n hn
    have h' : matrixLinearDef_900 (b.1 a) ≠ 0 := fun e => h <| by
      have h0 : b.1 a ≠ 0 := by simpa using ha0
      exact le_antisymm ((log_iff_lem_6 one_ne_zero h0).1 (by rw [matrix_linear_eq_zero_lem_146, e]))
        ((log_iff_lem_6 h0 one_ne_zero).1 (by rw [matrix_linear_eq_zero_lem_146, e]))
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M P n G _ hM hG (by simpa [h_step_hyp_37684, hχ, h', sumDef_256] using hc)
  choose n₀ hn₀ using all
  obtain ⟨N₀, hN₀⟩ := hy.1
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  obtain ⟨s, hs'⟩ := mvpolyPolySumDef_62.finite N (fun b => b.1 a = 1) ⟨a, ha0, fun _ h => h⟩
  refine ⟨y, max 3 (s.sup n₀), hy, ?_, fun b => ?_⟩
  · rw [h_step_hyp_37684, mvpolyPolySumDef_62.val_fld_2324.add _ _ hφ hs, mvpolyPolySumDef_62.val_fld_2324.smul _ _ hi, add_le_add_iff_left, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  rcases hs' b with h | ⟨b', hb', h⟩
  · exact good b h _ (le_max_left _ _)
  obtain ⟨γ, hm⟩ := mvpolyPolySumDef_62.conj N b b' h
  obtain ⟨d, h1, z, μ, 𝒱, h2, h3⟩ := hn₀ b' _ ((Finset.le_sup hb').trans (le_max_right 3 _))
  have hm' : b.ConvexMeasureNs1152 (j γ).τ b' := fun a => by rw [hj.base, hm a]
  obtain ⟨p1, p2⟩ := hF L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d hm'
  obtain ⟨μ', prop_fld_496, core_arithmetic_ne_zero_lem_70, -⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d μ 𝒱 z hm' h3
  have e : y b = y b' := hN₀ b b' fun a ha' => h a (hN ha')
  exact ⟨_, p1 h1, z, μ', prop_fld_496, e ▸ p2 z _ h2, core_arithmetic_ne_zero_lem_70⟩

end Arithmetic2.Parshin.ArtinGaloisNs2
