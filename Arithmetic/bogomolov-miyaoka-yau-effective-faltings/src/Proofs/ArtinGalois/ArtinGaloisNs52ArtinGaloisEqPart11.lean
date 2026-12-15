import Proofs.MatrixLinear.ArtinGaloisNs52PolynomialRingsLe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal Classical

theorem artin_galois_eq_lem_8224 : IsMatrixLinearEqPred1918 := by
  intro plus la lb diff F M _ _ _ r I h X A B hX hs hA hB θ h0 hθ n₀
  obtain ⟨c, hc⟩ := diff F M r I h A B hA hB
  obtain ⟨n, hn, h1⟩ := lb r c _ _ θ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hθ n₀
  obtain ⟨d, ⟨f, hf, hl⟩, h2⟩ := hc n
  have h3 : θ * (n + c : ℕ) ^ (r + 1) < (r + 1).factorial * d :=
    h1.trans_le (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 (by exact_mod_cast h2)) (Nat.cast_nonneg _))
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => by
    rw [e, Nat.cast_zero, mul_zero] at h3
    exact h3.not_ge (by positivity)
  have linear_recurrence_eq_lem_96 := hl.ne_zero ⟨0, hd⟩
  let g : Fin d → M := fun i => (f ⟨0, hd⟩)⁻¹ * f i
  obtain ⟨S, -, h4, h5⟩ := plus M (Finset.univ.image g) X
  refine ⟨n + c, by omega, ⟨_, linear_recurrence_eq_lem_96, hf _⟩, S, hX.mono h4, ⟨_, linear_recurrence_eq_lem_96, ?_⟩, fun T hT e => h3.le.trans ?_⟩
  · rw [h5, add_sub_add_right_eq_sub, PolynomialRingsNs2238.polynomial_rings_iff_lem_288]
    exact ⟨hf _, by simpa [g, linear_recurrence_eq_lem_96] using hf⟩
  · have core_arithmetic_eq_lem_23628 := hs (core_arithmetic_eq_lem_154 id (Finset.univ.image g)) d ⟨g, fun i => PolynomialRingsNs2238.core_arithmetic_eq_lem_154 id (Finset.mem_image_of_mem g (Finset.mem_univ i)),
      hl.map' (LinearMap.mul F M _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (inv_ne_zero linear_recurrence_eq_lem_96)))⟩
    rw [← h5, ← e] at core_arithmetic_eq_lem_23628
    exact_mod_cast la (r + 1) d _ fun p₀ => (core_arithmetic_eq_lem_23628 p₀).imp fun p hp => ⟨hp.1, h.upper T hT p _ hp.2⟩

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
