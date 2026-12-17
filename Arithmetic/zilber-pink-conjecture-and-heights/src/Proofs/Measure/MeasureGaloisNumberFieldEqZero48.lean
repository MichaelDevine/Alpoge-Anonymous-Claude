module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs16
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero51
public import Proofs.Galois.GaloisNumberFieldPolyLe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6536

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem number_field_ring_hom_eq_zero_lem_2 (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C ∧ Fintype.card C = aux_sym_1974 p ^ ringHomDef_152 p ∧
      (Fintype.card C : ℝ) ≤ sc.T ∧
      (∀ τ : L ≃ₐ[ℚ] L, τ = σ ∨ τ = 1 → Function.Injective (fun v => p.1.ι (τ • ul v)) ∧
        ∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) ∧
      ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  obtain ⟨C, hF, hD, c₀, ul, h0, hcard, -, hT, hinj, hneg, h_step_6378⟩ :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs198.number_field_card_eq_zero_lem K
  have hq : Ideal.absNorm (RingHom.ker p.1.ι) = Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfix : ∀ n : ℤ, σ • (n : 𝓞 L) = n := fun n => by
    have h := map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) n
    rwa [MulSemiringAction.toRingHom_apply] at h
  refine ⟨C, hF, hD, c₀, ul, h0, hcard, ?_, hT, ?_, h_step_6378⟩
  · have hN : Ideal.absNorm (RingHom.ker p.1.ι) =
        (p.1.P : ℕ) ^ aux_sym_504 L p.1.P (RingHom.ker p.1.ι) := (finrank_ideal_le_lem_7 p).1
    show Fintype.card C = (p.1.P : ℕ) ^ aux_sym_504 L p.1.P (RingHom.ker p.1.ι)
    rw [← hcard, ← hq]
    exact hN
  · intro τ hτ
    rcases hτ with rfl | rfl
    · exact ⟨hinj, hneg⟩
    · refine ⟨fun v v' h => hinj ?_, fun v n hn h => hneg v n hn ?_⟩
      · have h' : p.1.ι (ul v) = p.1.ι (ul v') := by simpa only [one_smul] using h
        show p.1.ι (σ • ul v) = p.1.ι (σ • ul v')
        rw [K.frob, K.frob, h']
      · have h' : ul v = (n : 𝓞 L) := by simpa only [one_smul] using h
        rw [h', hfix]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6536
