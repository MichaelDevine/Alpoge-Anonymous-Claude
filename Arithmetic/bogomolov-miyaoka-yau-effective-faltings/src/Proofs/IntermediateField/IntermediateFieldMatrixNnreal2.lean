import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

theorem aux_sym_2983 : AuxNs4951 := by
  intro k hT hO hA hF hC hP L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE φ ε hφ hc hε
  have aux_sym_6281 := k.aux_sym_5298 hb
  obtain ⟨a, ha0, ha⟩ := aux_sym_6281.both _ _ hφ.2 (hP L Ω F t hb hg ρ r E η ξ hE).2
  have hi : AuxNs46 fun b : aux_sym_3292 L t => if aux_sym_6360 (b.1 a) = 0 then (0 : ℝ) else 1 :=
    aux_sym_6281.map₂ (fun u _ => if u = 0 then (0 : ℝ) else 1) _ _ (by simp) (aux_sym_6281.product a ha0).1 hφ
  set χ : aux_sym_3292 L t → ℝ := fun b => if aux_sym_6360 (b.1 a) = 0 then (0 : ℝ) else 1 with hχ
  have hm : 0 ≤ aux_sym_181 χ := aux_sym_6281.fld_1035.nonneg χ hi fun b => by
    simp only [hχ, Pi.zero_apply]
    split_ifs <;> norm_num
  have he : 0 < ε / (aux_sym_181 χ + 1) := by positivity
  have hs : AuxNs46 ((ε / (aux_sym_181 χ + 1)) • χ) := aux_sym_6281.map₂ (fun u _ => (ε / (aux_sym_181 χ + 1)) * u) _ _ (by simp) hi hi
  have hy : AuxNs46 (φ + (ε / (aux_sym_181 χ + 1)) • χ) := aux_sym_6281.map₂ (fun u v => u + v) _ _ (by simp) hφ hs
  set y := φ + (ε / (aux_sym_181 χ + 1)) • χ with h_step_33282
  have good : ∀ b : aux_sym_3292 L t, b.1 a = 1 → ∀ n ≥ 3, ∃ d, aux_sym_8606 L t E n b.1 d (y b) := fun b h n hn => by
    obtain ⟨h0, S, M, hM, hS, hc⟩ := ha b h
    obtain ⟨G, hG⟩ := (hT L Ω F t hb hg E.X b S M hM.model ∅ hM).2.2 hS n hn
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M ∅ n G _ hM hG (by simpa [h_step_33282, hχ, h0, h, aux_sym_1385] using hc)
  have all : ∀ b : aux_sym_3292 L t, ∃ n₀, ∀ n ≥ n₀, ∃ d, aux_sym_8606 L t E n b.1 d (y b) := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨3, good b h⟩
    obtain ⟨S, M, P, hM, hc⟩ := hc b _ he
    obtain ⟨n₀, hn₀⟩ := (hT L Ω F t hb hg E.X b S M hM.model P hM).2.1
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨G, hG⟩ := hn₀ n hn
    have h' : aux_sym_6360 (b.1 a) ≠ 0 := fun e => h <| by
      have h0 : b.1 a ≠ 0 := by simpa using ha0
      exact le_antisymm ((iff_of_nnreal_lem_7 one_ne_zero h0).1 (by rw [aux_sym_1385, e]))
        ((iff_of_nnreal_lem_7 h0 one_ne_zero).1 (by rw [aux_sym_1385, e]))
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M P n G _ hM hG (by simpa [h_step_33282, hχ, h', aux_sym_4185] using hc)
  choose n₀ hn₀ using all
  obtain ⟨N₀, hN₀⟩ := hy.1
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  obtain ⟨s, hs'⟩ := aux_sym_6281.finite N (fun b => b.1 a = 1) ⟨a, ha0, fun _ h => h⟩
  refine ⟨y, max 3 (s.sup n₀), hy, ?_, fun b => ?_⟩
  · rw [h_step_33282, aux_sym_6281.fld_1035.add _ _ hφ hs, aux_sym_6281.fld_1035.smul _ _ hi, add_le_add_iff_left, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  rcases hs' b with h | ⟨b', hb', h⟩
  · exact good b h _ (le_max_left _ _)
  obtain ⟨γ, hm⟩ := aux_sym_6281.conj N b b' h
  obtain ⟨d, h1, z, μ, 𝒱, h2, h3⟩ := hn₀ b' _ ((Finset.le_sup hb').trans (le_max_right 3 _))
  have hm' : b.AuxNs3684 (j γ).τ b' := fun a => by rw [hj.base, hm a]
  obtain ⟨p1, p2⟩ := hF L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d hm'
  obtain ⟨μ', aux_sym_2726, aux_sym_838, -⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d μ 𝒱 z hm' h3
  have e : y b = y b' := hN₀ b b' fun a ha' => h a (hN ha')
  exact ⟨_, p1 h1, z, μ', aux_sym_2726, e ▸ p2 z _ h2, aux_sym_838⟩

end aux_sym_5167.AuxNs6225.AuxNs18
