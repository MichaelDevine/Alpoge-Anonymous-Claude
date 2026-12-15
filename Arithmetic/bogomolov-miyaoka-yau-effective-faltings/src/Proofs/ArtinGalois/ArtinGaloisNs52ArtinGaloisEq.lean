import Proofs.MatrixLinear.ArtinGaloisNs52PolynomialRingsLe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal Classical

theorem artin_galois_eq_lem_8118 : IsMatrixLinearEqPred768 := by
  intro F M _ _ _ r I h A B hA hB
  obtain ⟨c, hc⟩ := h.low A hA
  refine ⟨c, fun n => ?_⟩
  have h0 : ∀ j : ℕ, (n + c) • core_arithmetic_eq_lem_154 id A - j • core_arithmetic_eq_lem_154 id B ≤ (n + c) • core_arithmetic_eq_lem_154 id A := fun j =>
    sub_le_self _ (nsmul_nonneg (log_le_lem_442 id B) j)
  have h1 : ∀ j d : ℕ, MatrixLinearNs2846 F (PolynomialRingsNs2238 F ((n + c) • core_arithmetic_eq_lem_154 id A - j • core_arithmetic_eq_lem_154 id B)) d →
      MatrixLinearNs2846 F (PolynomialRingsNs2238 F ((n + c) • core_arithmetic_eq_lem_154 id A)) (d + j * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro d hd
      rw [succ_nsmul, ← sub_sub] at hd
      exact (ih _ (h.cut A B hA hB (n + c) _ d (h0 j) hd)).mono subset_rfl (le_of_eq (by ring))
  obtain ⟨d, h2, h3⟩ := ((h.upper A hA (n + c)).mono (PolynomialRingsNs2238.mono (h0 (n + c))) le_rfl).polynomial_rings_prop_lem_754
  exact ⟨d, by rwa [smul_sub], h1 _ d h3 _ (hc n)⟩

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
