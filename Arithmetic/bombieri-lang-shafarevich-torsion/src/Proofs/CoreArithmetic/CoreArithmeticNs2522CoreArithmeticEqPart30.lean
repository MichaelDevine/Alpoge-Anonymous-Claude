import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois112
import Proofs.CoreArithmetic.LinearRecurrenceNs142CoreArithmeticExists

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4

theorem core_arithmetic_eq_lem_21522 : ∃ _ : Primcodable AlgebraicNumbers, IsComputableEqPred28 :=
  have ⟨i, h, _⟩ := LinearRecurrenceNs142.core_arithmetic_exists_lem_1246
  ⟨i, h.add, h.mul⟩

theorem abelian_heights_iff_lem_196 [Primcodable AlgebraicNumbers] (field : IsComputableEqPred28) {β : ℕ → ℕ} (hβ : Computable β)
    (sound : IsArtinGaloisExistsPred480) (complete : IsDiscrFinrankComputableExistsPred6 β) (search : IsComputableExistsPred224) : IsDiscrFinrankComputableExistsPred4 β := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := search field
  refine ⟨fun x => (List.range (β x.2 + 1)).flatMap fun g => R (x, g, H x.2), LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_28
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_14 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (hβ.comp .snd) (.const 1))) (h := fun (x : AlgebraicNumbers × ℕ) g => R (x, g, H x.2))
    (hR.comp (Computable.fst.pair (Computable.snd.pair (hH.comp (Computable.snd.comp .fst))))),
    fun α n _ h₂ deg matrix_linear_eq_lem_10600 => ⟨fun x hx => ?_, fun A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, polynomialRingsDef_824⟩ := (search α n g (H n)).1 x hx
    obtain ⟨A, good, h_step_hyp_35862⟩ := sound g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, polynomialRingsDef_824 A h_step_hyp_35862⟩
  · obtain ⟨k, m, c, valid, small, h_step_hyp_35862⟩ := complete _ n A h₂ deg matrix_linear_eq_lem_10600 good
    obtain ⟨x, hx, polynomialRingsDef_824⟩ := (search α n _ (H n)).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, polynomialRingsDef_824 A h_step_hyp_35862⟩

end CoreArithmeticNs2522
