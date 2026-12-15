import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

theorem SchemesCurvesNs774 : CoreArithmeticNs2600 := by
  intro L K _ _ _ X O hL
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => O.valuation (X.x b))
    Finset.univ_nonempty
  have h_step_hyp_260 : ∀ a ∈ X.artin_galois_eq_lem_7100 b, a ∈ O := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (X.x_ne b)))]
      exact hb i (Finset.mem_univ _)
    | algebraMap r => exact hL r
    | add y w _ _ hy hw => exact add_mem hy hw
    | mul y w _ _ hy hw => exact mul_mem hy hw
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (polynomial_rings_prop_lem_22 O h_step_hyp_260).isPrime.ne_top
  refine ⟨b, ⟨M, hM.isPrime⟩, hM, fun y hy => ?_⟩
  exact artin_galois_subset_lem_32 O h_step_hyp_260
    (prime_subset_lem_6 (show polynomial_rings_prop_lem_22 O h_step_hyp_260 ≤ ⟨M, hM.isPrime⟩ from hle) hy)

end Arithmetic2.ArtinGaloisNs2112
