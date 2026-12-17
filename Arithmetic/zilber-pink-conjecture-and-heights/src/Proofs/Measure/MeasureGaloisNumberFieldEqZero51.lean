module
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Galois.GaloisNumberFieldPolyLe4
public import Proofs.Galois.GaloisNumberFieldAlgHom39

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs198
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem number_field_card_eq_zero_lem (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C ∧ 2 ≤ Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ sc.T ∧ Function.Injective (fun v => p.1.ι (σ • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → σ • ul v ≠ (n : 𝓞 L)) ∧ ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  have hb := AuxNs263.of_galois_number_field_lem_11 w.fld_2853 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, -, hcard, h2, h_step_6378, hneg⟩ := AuxNs6869.number_field_card_eq_zero_lem _ hb p
  obtain ⟨hnorm, hf1, hfd⟩ := finrank_ideal_le_lem_7 p
  have hd : Module.finrank ℚ L = Fintype.card w.D := Module.finrank_eq_card_basis w.b
  have h_step_55822 : (1 : ℝ) ≤ aux_sym_5427 := le_trans (by norm_num) K.fld_1559
  have hP1 : (1 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.one_lt.le
  have h_step_28935 : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ aux_sym_5427 := K.aux_sym_6155
  have h_step_31557 : (Fintype.card C : ℝ) ≤ aux_sym_5427 := by
    have e : (Fintype.card C : ℝ) = ((p.1.P : ℕ) : ℝ) ^ aux_sym_504 L p.1.P p.1.aux_decl_50 := by
      rw [hcard, hnorm]; push_cast; rfl
    rw [e]
    calc ((p.1.P : ℕ) : ℝ) ^ aux_sym_504 L p.1.P p.1.aux_decl_50 ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D :=
          pow_le_pow_right₀ hP1 (hd ▸ hfd)
      _ ≤ aux_sym_5427 := h_step_28935
  have h_step_24761 : aux_sym_5427 ≤ sc.T := by
    rw [K.T_eq]
    calc aux_sym_5427 = aux_sym_5427 ^ 1 := (pow_one _).symm
      _ ≤ aux_sym_5427 ^ 30 := pow_le_pow_right₀ h_step_55822 (by norm_num)
  have h_step_21006 : 1 ≤ Fintype.card w.D := by
    rw [← hd]; exact Module.finrank_pos
  have h_step_39703 : ((p.1.P : ℕ) : ℝ) ≤ aux_sym_5427 := by
    calc ((p.1.P : ℕ) : ℝ) = ((p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 h_step_21006
      _ ≤ aux_sym_5427 := h_step_28935
  have hc1 : 1 ≤ w.aux_sym_9065 := hb.one_le
  have h_step_21260 : w.aux_sym_9065 ^ 5 ≤ aux_sym_5427 :=
    le_trans (pow_le_pow_right₀ hc1 (by norm_num)) K.aux_sym_5715
  refine ⟨C, hC, Classical.decEq C, c₀, ul, h0, ?_, h2, le_trans h_step_31557 h_step_24761, injective_of_alg_hom_lem_4 p K.frob hinj,
    ?_, ?_⟩
  · rw [hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  · intro v n hn h
    have h_step_11397 : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
    have aux_sym_6589 : ul v = (n : 𝓞 L) := by
      rw [← h_step_11397] at h
      exact MulAction.injective σ h
    have := hneg v n aux_sym_6589
    omega
  · intro v
    have aux_sym_4786 : (0 : ℝ) ≤ aux_sym_5427 := le_trans zero_le_one h_step_55822
    calc NumberField.house (ul v : L) ≤ w.aux_sym_9065 ^ 5 * ((p.1.P : ℕ) : ℝ) := h_step_6378 v
      _ ≤ aux_sym_5427 * aux_sym_5427 := mul_le_mul h_step_21260 h_step_39703 (by positivity) aux_sym_4786
      _ = aux_sym_5427 ^ 2 := by ring
      _ ≤ aux_sym_5427 ^ (30 * 62) := pow_le_pow_right₀ h_step_55822 (by norm_num)
      _ = sc.T ^ 62 := by rw [K.T_eq, pow_mul]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs198
