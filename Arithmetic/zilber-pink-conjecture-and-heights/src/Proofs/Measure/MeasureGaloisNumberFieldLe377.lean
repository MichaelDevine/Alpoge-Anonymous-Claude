module
public import Proofs.Measure.MeasureGaloisNumberField339

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1960
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs6424.aux_lem_358 {B Y G q : ℝ} {n j e c : ℕ} (hB : 2 ≤ B) (hY : 1 ≤ Y) (aux_sym_4939 : 1 ≤ G)
    (hG : G ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : e + 12 * n + 17 ≤ c * (n + 1))
    (hq : Y * B ^ (c * (n + 1)) ≤ q) : (Y * B ^ e + G ^ (n + 3)) * G ^ j ≤ q := by
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have h_step_41509 : (0 : ℝ) ≤ G := by linarith
  have h_step_33655 : (0 : ℝ) ≤ Y := by linarith
  have h1 : G ^ j ≤ B ^ (8 * n + 4) := by
    calc G ^ j ≤ (B ^ 4) ^ j := pow_le_pow_left₀ h_step_41509 hG j
      _ = B ^ (4 * j) := by rw [← pow_mul]
      _ ≤ B ^ (8 * n + 4) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : G ^ (n + 3) ≤ B ^ (4 * n + 12) := by
    calc G ^ (n + 3) ≤ (B ^ 4) ^ (n + 3) := pow_le_pow_left₀ h_step_41509 hG _
      _ = B ^ (4 * n + 12) := by rw [← pow_mul]; ring_nf
  have hA : Y * B ^ e * G ^ j ≤ Y * B ^ (e + 12 * n + 16) := by
    calc Y * B ^ e * G ^ j ≤ Y * B ^ e * B ^ (8 * n + 4) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg h_step_33655 (by positivity))
      _ = Y * B ^ (e + (8 * n + 4)) := by rw [pow_add]; ring
      _ ≤ Y * B ^ (e + 12 * n + 16) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) h_step_33655
  have hC : G ^ (n + 3) * G ^ j ≤ Y * B ^ (e + 12 * n + 16) := by
    calc G ^ (n + 3) * G ^ j ≤ B ^ (4 * n + 12) * B ^ (8 * n + 4) :=
          mul_le_mul h2 h1 (pow_nonneg h_step_41509 j) (by positivity)
      _ = B ^ (12 * n + 16) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (e + 12 * n + 16) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ Y * B ^ (e + 12 * n + 16) := le_mul_of_one_le_left (by positivity) hY
  have hE : Y * B ^ (e + 12 * n + 16) * B ≤ q := by
    calc Y * B ^ (e + 12 * n + 16) * B = Y * B ^ (e + 12 * n + 17) := by rw [pow_succ]; ring
      _ ≤ Y * B ^ (c * (n + 1)) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hc) h_step_33655
      _ ≤ q := hq
  have h_step_49671 : 0 ≤ Y * B ^ (e + 12 * n + 16) := mul_nonneg h_step_33655 (by positivity)
  calc (Y * B ^ e + G ^ (n + 3)) * G ^ j = Y * B ^ e * G ^ j + G ^ (n + 3) * G ^ j := by ring
    _ ≤ Y * B ^ (e + 12 * n + 16) + Y * B ^ (e + 12 * n + 16) := add_le_add hA hC
    _ = Y * B ^ (e + 12 * n + 16) * 2 := by ring
    _ ≤ Y * B ^ (e + 12 * n + 16) * B := mul_le_mul_of_nonneg_left hB h_step_49671
    _ ≤ q := hE

theorem alg_hom_log_ne_zero_lem (cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
      ∀ γ : finsetDef_376 κ Ps sc.n, finsetDef_61 (Ps := Ps) g sc.T sc.n q γ ≠ 0 ∧
        sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ finsetDef_61 (Ps := Ps) g sc.T sc.n q γ ∧
        (Fintype.card w.D : ℝ) * Real.log (finsetDef_61 (Ps := Ps) g sc.T sc.n q γ) ≤ sc.T := by
  refine ⟨30 * cF + 100, ?_⟩
  intro c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ Θ _ _ X V Ps s hH aux_sym_5417
  obtain ⟨⟨-, ⟨-, -, h_step_49283, -⟩⟩, -⟩ := hH.aux_sym_7415
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have h_step_45916 : (0 : ℝ) < g.β := g.fld_2271
  have h_step_39657 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left aux_sym_4786.le h_step_10953
  have aux_sym_4104 : (2 : ℝ) ≤ g.β * sc.T := by linarith [sc.aux_sym_5686]
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have hY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
      (by rw [sc.ω.aux_sym_7409]; norm_num)
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
    have h_step_43370 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    linarith
  have h_step_29079 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ hY
  have h_step_26370 : (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ (g.β * sc.T) ^ (30 * cF) := by
    rw [Real.rpow_natCast, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by norm_num)) (by positivity)
  have key : ∀ γ : finsetDef_376 κ Ps sc.n,
      sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) ≤ (finsetDef_61 (Ps := Ps) g sc.T sc.n q γ : ℝ) ∧
        ∃ a, finsetDef_61 (Ps := Ps) g sc.T sc.n q γ ≤ q a := by
    rintro (a | ⟨p, a, j⟩)
    · refine ⟨?_, a, le_rfl⟩
      show _ ≤ ((q a : ℕ) : ℝ)
      calc sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1
              (le_trans (by omega : 30 * cF ≤ c) (Nat.le_mul_of_pos_right c (Nat.succ_pos _))))
              (by linarith)
        _ ≤ q a := hH.side a
    · show _ ≤ ((auxDef_6767 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) sc.n (q a) (j.1 + 1) : ℕ) : ℝ) ∧
        ∃ a', auxDef_6767 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) sc.n (q a) (j.1 + 1) ≤ q a'
      have hP2 : 2 ≤ aux_sym_1974 p.1 := p.1.1.P.2.two_le
      obtain ⟨-, -, h_step_44540, -⟩ := hH.aux_sym_5528 p.1 p.2
      have hd : 1 ≤ Fintype.card w.D := by haveI := w.ω.index_nonempty; exact Fintype.card_pos
      have hP1 : (1 : ℝ) ≤ (aux_sym_1974 p.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ aux_sym_1974 p.1)
      have h_step_51731 : (aux_sym_1974 p.1 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ hP1 (by omega)) h_step_44540
      have hX : auxDef_9944 g sc.T = (g.β * sc.T) ^ 3 := rfl
      have hX1 : 1 < auxDef_9944 g sc.T := by rw [hX]; exact one_lt_pow₀ (by linarith) (by norm_num)
      obtain ⟨h_step_33939, h_step_7936, -⟩ := aux_le_lem_10037 hP2 hX1
      have aux_sym_4939 : (1 : ℝ) ≤ (aux_sym_3226 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) : ℝ) := by linarith
      have aux_sym_4670 : (aux_sym_3226 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
        calc (aux_sym_3226 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) : ℝ) ≤ (aux_sym_1974 p.1 : ℝ) * auxDef_9944 g sc.T := h_step_7936.le
          _ ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 := by
            rw [hX]; exact mul_le_mul_of_nonneg_right (h_step_51731.trans h_step_39657) (by positivity)
          _ = (g.β * sc.T) ^ 4 := by ring
      obtain ⟨hb1, hb2⟩ := aux_le_lem_581 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) sc.n (q a) (j.1 + 1)
      have hs : (auxDef_3200 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) sc.n : ℝ) =
          (aux_sym_3226 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) : ℝ) ^ (sc.n + 3) := by
        rw [auxDef_3200, Nat.cast_pow]
      rw [hs] at hb2
      have hk := AuxNs6424.aux_lem_358 (e := 30 * cF) (c := c) aux_sym_4104 h_step_29079 aux_sym_4939 aux_sym_4670 (j := j.1 + 1)
        (by have := j.2; omega)
        (by have h1 := Nat.mul_le_mul_right sc.n (show 100 ≤ c by omega); nlinarith) (hH.side a)
      have h_step_26091 : (0 : ℝ) < (aux_sym_3226 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) : ℝ) ^ (j.1 + 1) := pow_pos (by linarith) _
      refine ⟨le_of_mul_le_mul_right (by nlinarith [hk, hb2]) h_step_26091, a, ?_⟩
      have h_step_56159 : 0 < aux_sym_3226 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) := by
        have h0 : (0 : ℝ) < (aux_sym_3226 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) : ℝ) := by linarith
        exact_mod_cast h0
      exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos h_step_56159 _)) hb1
  intro γ
  obtain ⟨hM, a, hle⟩ := key γ
  have hM1 : (1 : ℝ) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) :=
    one_le_mul_of_one_le_of_one_le h_step_29079 (one_le_pow₀ hB1)
  have hpos : (0 : ℝ) < finsetDef_61 (Ps := Ps) g sc.T sc.n q γ := by linarith
  refine ⟨by exact_mod_cast hpos.ne', ?_, ?_⟩
  · calc sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) :=
          mul_le_mul_of_nonneg_left h_step_26370 (by linarith)
      _ ≤ _ := hM
  · calc (Fintype.card w.D : ℝ) * Real.log (finsetDef_61 (Ps := Ps) g sc.T sc.n q γ)
        ≤ (Fintype.card w.D : ℝ) * Real.log (q a) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (by positivity)
      _ ≤ sc.T := aux_sym_5417 a

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1960
