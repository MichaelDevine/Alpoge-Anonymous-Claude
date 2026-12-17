module

public import Proofs.Measure.MeasureGaloisNumberField210
public import Proofs.Scheme.MeasureSchemeGaloisLe
public import Proofs.Measure.MeasureGaloisNumberFieldLe268
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureFilterDistNe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs1635.card_le_lem_417 {E : AuxNs3964 L} (F : E.AuxNs1635) (hc : 2 ≤ E.aux_sym_2847) :
    aux_sym_2804 F.B ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T := by
  have h_step_34073 := F.aux_sym_10919
  have hU := F.X.aux_lem_18355 0 (Nat.zero_le _)
  have h3 := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 hU)
  have hX : AuxNs2909 (F.X.X 0) := (aux_iff_lem_1763.1 h3).1 ⟨0, by omega⟩
  exact AuxNs205.card_le_lem_167 E.ℛ (by omega) hc
    ⟨h_step_34073.1, h_step_34073.2.1, E.g, E.aux_sym_7415, E.fld_2971, h_step_34073.2.2.2.1⟩ h_step_34073.2.2.2.2 hX

theorem aux_le_lem_5054 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.aux_sym_344 F.u) := by
  intro k
  obtain ⟨c₁, aux_sym_5024⟩ := AuxNs2764.dist_le_lem_257 hH
  obtain ⟨c₂, h_step_9445⟩ := AuxNs2764.aux_le_lem_2340 hH (k + 1)
  refine ⟨0, max (max c₁ c₂) (2 * k + 8), ?_⟩
  intro E hE F _
  have aux_sym_4735 : E.AuxNs149 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have aux_sym_2947 : E.AuxNs149 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have aux_sym_3652 : E.AuxNs149 (2 * k + 8) := hE.mono (le_max_right _ _)
  have h_step_34391 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have h_step_37116 : E.Z ^ (2 * k + 8) ≤ E.sc.T := aux_sym_3652.2.1
  have aux_sym_4786 : 0 < E.sc.T := lt_of_lt_of_le (by positivity) h_step_37116
  have hβ : 0 < E.g.β := E.g.fld_2271
  have hchain : ∀ n : ℕ, n ≤ F.r → dist (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F n)) (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F 0)) ≤
      n * (E.g.β / E.sc.T) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F (n + 1))) (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F 0))
          ≤ dist (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F (n + 1))) (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F n)) +
            dist (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F n)) (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F 0)) := dist_triangle _ _ _
        _ ≤ E.g.β / E.sc.T + n * (E.g.β / E.sc.T) := add_le_add (aux_sym_5024 E aux_sym_4735 F n (by omega)) (ih (by omega))
        _ = ((n + 1 : ℕ) : ℝ) * (E.g.β / E.sc.T) := by push_cast; ring
  have hd := hchain F.r le_rfl
  rw [AuxNs2764.aux_eq_lem_9782]
  have hvol : ∀ y, E.S.aux_sym_10069 (E.S.aux_sym_344 y) = 0 := fun y => (E.S.aux_sym_195.dist_nnreal_eq_zero_lem y y).2.1
  have hlip : |E.S.b F.B (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F F.r)) - E.S.b F.B (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F 0))| ≤
      2 * aux_sym_2804 F.B * dist (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F F.r)) (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F 0)) :=
    E.S.aux_sym_195.dist_le_lem_147 F.B (hvol (E.A • AuxNs2764.aux_sym_4646 F F.r)) (hvol (E.A • AuxNs2764.aux_sym_4646 F 0))
  have hg := h_step_9445 E aux_sym_2947 F
  set b := aux_sym_2804 F.B with h_step_42297
  set rr : ℝ := (F.r : ℝ) with h_step_29121
  set d : ℝ := (Fintype.card E.w.D : ℝ) with h_step_42880
  have aux_sym_989 : 0 ≤ b := aux_sym_6881 _
  have hb2 : b ^ 2 ≤ 2 * d * E.sc.T := F.card_le_lem_417 (le_trans (by omega) aux_sym_3652.1)
  have hr0 : 0 ≤ rr := Nat.cast_nonneg _
  have h_step_25315 : rr ≤ E.Z := le_trans (Nat.cast_le.2 F.r_le) F.fld_2145
  have h_step_29461 : d ≤ E.Z := by
    have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
      one_add_mul_le_pow (by norm_num) _
    have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.aux_sym_10850
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP _
    have h3 := E.pow_le
    norm_num at h1
    linarith
  have e1 : b ^ 2 * rr ^ 2 ≤ 2 * E.sc.T * E.Z ^ 3 := by
    have aux_sym_4352 : rr ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ hr0 h_step_25315 2
    calc b ^ 2 * rr ^ 2 ≤ (2 * d * E.sc.T) * E.Z ^ 2 := mul_le_mul hb2 aux_sym_4352 (sq_nonneg _) (by positivity)
      _ ≤ (2 * E.Z * E.sc.T) * E.Z ^ 2 := by gcongr
      _ = 2 * E.sc.T * E.Z ^ 3 := by ring
  have e2 : 32 * E.Z ^ (2 * k + 3) ≤ E.sc.T := by
    have h5 : (32 : ℝ) ≤ E.Z ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_step_34391 5
      norm_num at this ⊢
      linarith
    calc 32 * E.Z ^ (2 * k + 3) ≤ E.Z ^ 5 * E.Z ^ (2 * k + 3) := by gcongr
      _ = E.Z ^ (2 * k + 8) := by ring
      _ ≤ E.sc.T := h_step_37116
  have aux_sym_7858 : (4 * b * rr * E.Z ^ k) ^ 2 ≤ E.sc.T ^ 2 := by
    calc (4 * b * rr * E.Z ^ k) ^ 2 = 16 * (b ^ 2 * rr ^ 2) * E.Z ^ (2 * k) := by ring
      _ ≤ 16 * (2 * E.sc.T * E.Z ^ 3) * E.Z ^ (2 * k) := by gcongr
      _ = E.sc.T * (32 * E.Z ^ (2 * k + 3)) := by ring
      _ ≤ E.sc.T * E.sc.T := by gcongr
      _ = E.sc.T ^ 2 := by ring
  have h_step_2030 : 4 * b * rr * E.Z ^ k ≤ E.sc.T := by
    have h0 : 0 ≤ 4 * b * rr * E.Z ^ k := by positivity
    nlinarith
  have h_step_20411 : 0 < E.Z ^ k := pow_pos h_step_1054 k
  have h1 : 2 * b * (rr * (E.g.β / E.sc.T)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [show 2 * b * (rr * (E.g.β / E.sc.T)) = E.g.β * (2 * b * rr) / E.sc.T by ring, div_le_iff₀ aux_sym_4786]
    calc E.g.β * (2 * b * rr) = E.g.β * (E.Z ^ k)⁻¹ * (2 * b * rr * E.Z ^ k) := by field_simp
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ * (E.sc.T / 2) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 * E.sc.T := by ring
  have h2 : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [pow_succ, mul_inv]
    have h_step_12450 : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ h_step_1054 (by norm_num)]; linarith
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (1 / 2)) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have hl := (abs_le.1 hlip).1
  have aux_sym_7917 : 2 * b * dist (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F F.r)) (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F 0)) ≤
      2 * b * (rr * (E.g.β / E.sc.T)) := by gcongr
  have hg' : F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.B (E.S.aux_sym_344 (E.A • AuxNs2764.aux_sym_4646 F 0)) := hg
  linarith

end aux_sym_10207.AuxNs3964

end
