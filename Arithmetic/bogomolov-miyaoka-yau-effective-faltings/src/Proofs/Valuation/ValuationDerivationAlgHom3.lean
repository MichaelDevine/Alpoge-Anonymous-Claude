import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_10331 : auxDef_14272 := by
  intro hA hPa hLP h_step_6363 hC L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs b w hw hwu q hq
  obtain ⟨lift, θ, hθ, -⟩ := hPa Ω F C.X
  obtain ⟨d0, -, aux_sym_8893⟩ := hC L Ω t hb C.N b d₀ hs.aux_sym_6637.1 hs.aux_sym_6637.2 w hw hwu
  have hu := ((hA.mean L Ω t hb).aux_sym_4795 C.N b).1
  have aux_sym_6643 : w ≠ 0 := by
    rintro rfl
    rw [map_zero, aux_sym_3619] at hwu
    exact hu.ne hwu
  have aux_sym_3055 : b.1 w < 1 := (iff_of_nnreal_lem_11 ((Valuation.ne_zero_iff _).2 aux_sym_6643)).1 (hwu ▸ hu)
  have key : ∀ δ : Derivation ℤ Ω Ω, ((∀ c, b.1 (δ c) ≤ b.1 c) ∨ (C.aux_sym_8606 b ∧ (∀ c, δ (algebraMap L Ω c) = 0) ∧
      ∀ c ∈ C.N.1, b.1 c ≤ 1 → b.1 (δ c) ≤ 1)) → b.1 (θ δ ⟨q, hq⟩) ≤ C.ν 2 b q := fun δ h => by
    obtain ⟨α, ⟨hα, -⟩, -⟩ := lift δ 0
    rw [← hθ δ α hα]
    exact hLP L Ω F t hb hg C b δ α hα h q hq
  have e0 : aux_sym_1211 C.X a₀ q = θ d₀ ⟨q, hq⟩ := hθ d₀ a₀ hs.lift.1 ⟨q, hq⟩
  rw [e0]
  refine ⟨?_, fun i => ?_⟩
  · split_ifs with hG
    · simpa using key ((1 / d₀ w) • d₀) (.inr ⟨hG, fun c => by simp [hs.aux_sym_6637.2], fun c hc h => by
        rw [Derivation.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div, map_div₀]
        exact div_le_one_of_le₀ (aux_sym_8893 c hc h) zero_le⟩)
    · simpa using key ((w / d₀ w) • d₀) (.inl (h_step_6363 L Ω t hb b _ w (fun c => ⟨0, by simp [hs.aux_sym_6637.2]⟩) aux_sym_6643 aux_sym_3055
        (by rw [Derivation.smul_apply, smul_eq_mul, div_mul_cancel₀ _ d0])).1)
  · rw [show aux_sym_1211 C.X (a i) q = θ (d i) ⟨q, hq⟩ from hθ _ _ (hs.lift.2 i) ⟨q, hq⟩]
    simpa using key (d i - (d i w / d₀ w) • d₀) (.inl (h_step_6363 L Ω t hb b _ w (fun c => by
      simpa [hs.aux_sym_6637.2] using (hs.aux_sym_648 i).2 c) aux_sym_6643 aux_sym_3055 (by simp [d0])).1)

end aux_sym_5167.AuxNs6291.AuxNs3879
