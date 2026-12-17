module
public import Proofs.Measure.MeasureGaloisNumberField339
public import Proofs.Measure.MeasureGaloisNumberFieldLe398
public import Proofs.Finset.LogFinsetCardNonempty2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs20

theorem aux_le_lem_342 {d : ℕ} (hd : 4 ≤ d) : 3 * d ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

theorem aux_le_lem_10252 {d : ℕ} {T : ℝ} (h2 : (2 : ℝ) ^ d ≤ T) (hT : 100 ≤ T) :
    3 * (d : ℝ) ≤ T := by
  rcases le_or_gt d 33 with hd | hd
  · have : (d : ℝ) ≤ 33 := by exact_mod_cast hd
    linarith
  · have h3 : ((3 * d : ℕ) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast aux_le_lem_342 (by omega)
    push_cast at h3
    linarith

end AuxNs20

theorem alg_hom_log_le_lem_8 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ sc.T ^ 4 ∧
      (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) *
        (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) ≤ sc.T ^ 8 := by
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s h
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
  have hcard : (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) =
      (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * (sc.n : ℝ) + 1)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    push_cast
    ring
  rcases Ps.eq_empty_or_nonempty with hPs | ⟨p, hp⟩
  · rw [hcard, hPs]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨by positivity, by positivity⟩
  set d : ℕ := Fintype.card w.D with h_step_42880
  have aux_sym_7270 : (Module.finrank ℚ L : ℝ) = d := by exact_mod_cast Module.finrank_eq_card_basis w.b
  have hP : (Ps.card : ℝ) ≤ d * sc.T := by rw [← aux_sym_7270]; exact h.finrank_card_le_lem_5
  have hP1 : (1 : ℝ) ≤ Ps.card := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
  have hk : (Fintype.card κ : ℝ) ≤ sc.T := h.card
  have hn : (sc.n : ℝ) ≤ sc.T := sc.aux_le_lem_10431
  have hm : 2 * (sc.n : ℝ) + 1 ≤ 3 * sc.T := by linarith
  have h_step_38452 : (2 : ℝ) ^ d ≤ sc.T := by
    obtain ⟨-, -, h_step_44540, -⟩ := h.aux_sym_5528 p hp
    have h2 : (2 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.two_le
    exact (pow_le_pow_left₀ (by norm_num) h2 d).trans h_step_44540
  have h_step_37123 : 3 * (d : ℝ) ≤ sc.T := AuxNs20.aux_le_lem_10252 h_step_38452 hT
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hP
      linarith
    · exact_mod_cast h0
  have h_step_53920 : (d : ℝ) ≤ sc.T := by linarith
  have hA : (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ 3 * d * sc.T ^ 3 := by
    rw [hcard]
    calc (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * (sc.n : ℝ) + 1))
        ≤ (d * sc.T) * (sc.T * (3 * sc.T)) :=
          mul_le_mul hP (mul_le_mul hk hm (by positivity) aux_sym_4786) (by positivity) (by positivity)
      _ = 3 * d * sc.T ^ 3 := by ring
  have aux_sym_9176 : (0 : ℝ) ≤ Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · calc (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ 3 * d * sc.T ^ 3 := hA
      _ ≤ sc.T * sc.T ^ 3 := by gcongr
      _ = sc.T ^ 4 := by ring
  · have hnl : (sc.n : ℝ) * Real.log sc.Y ≤ sc.T := sc.log_fld_46
    have aux_sym_5488 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ aux_sym_1538
    have h_step_16602 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * sc.T := one_le_mul_of_one_le_of_one_le aux_sym_5488 (by linarith)
    have hmul : 2 * (d : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) ≤ 2 * (d : ℝ) ^ 2 * sc.T :=
      mul_le_mul_of_nonneg_left hnl (by positivity)
    have aux_sym_5944 : 2 * (d : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ 3 * (d : ℝ) ^ 2 * sc.T := by
      have : 2 * (d : ℝ) ^ 2 * sc.n * Real.log sc.Y = 2 * (d : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) := by ring
      linarith
    calc (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) * (2 * (d : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1)
        ≤ (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) * (3 * (d : ℝ) ^ 2 * sc.T) :=
          mul_le_mul_of_nonneg_left aux_sym_5944 aux_sym_9176
      _ ≤ (3 * d * sc.T ^ 3) * (3 * (d : ℝ) ^ 2 * sc.T) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = (3 * d) * (3 * d) * d * sc.T ^ 4 := by ring
      _ ≤ sc.T * sc.T * sc.T * sc.T ^ 4 := by gcongr
      _ = sc.T ^ 7 := by ring
      _ ≤ sc.T ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896
