module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldEq49
public import Proofs.Measure.MeasureGaloisNumberFieldLe222
public import Proofs.Measure.MeasureZmodFilterLe30

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_lem_9071 {E : AuxNs3964 L} {m r : ℕ} {δ δ' : ℝ} {a : aux_sym_4209 L} (hδ : δ ≤ δ')
    (h : E.distDef_7 m r δ a) : E.distDef_7 m r δ' a :=
  fun hs X H h_step_17395 => (h hs X H h_step_17395).trans hδ

private theorem aux_lem_20539 {E : AuxNs3964 L} {m r q : ℕ} (h : E.AuxNs421 m r q) : E.AuxNs421 m r E.top := by
  have hq : q ≤ E.top := by
    rcases h.2.2 with h3 | h3
    · have h_step_2954 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      exact le_trans (Nat.le_mul_of_pos_right q h_step_2954) h3
    · exact h3.le
  exact ⟨h.1.trans (by exact_mod_cast hq), h.2.1.trans hq, Or.inr rfl⟩

private theorem aux_le_lem_3063 {Z : ℝ} (aux_sym_5944 : 1 ≤ Z) {k k' : ℕ} (h : k ≤ k') : (Z ^ k')⁻¹ ≤ (Z ^ k)⁻¹ :=
  inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos aux_sym_5944) _) (pow_le_pow_right₀ aux_sym_5944 h)

theorem aux_le_lem_16 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (a : aux_sym_4209 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → aux_sym_4209.aux_sym_7508 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.distDef_7 m r (E.Z ^ k')⁻¹ a → E.AuxNs2658 m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨c₁, h₁⟩ := AuxNs5104.dist_le_lem_203 (L := L) (k + 3)
  obtain ⟨k₂, c₂, h₂⟩ := AuxNs5104.dist_le_lem_335 (L := L) (k + 3)
  refine ⟨max k₂ (k + 3), max c₁ c₂, ?_⟩
  intro E hE m r a hm h_step_38147 hmn ha hr hT q q' _ _ X X' hq hq' hX hX' hres
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hτ : 0 < E.sc.τ := E.sc.aux_sym_3445
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hT₂ : E.distDef_7 m r (E.Z ^ k₂)⁻¹ a :=
    aux_lem_9071 (aux_le_lem_3063 aux_sym_1266 (le_max_left _ _)) hT
  have hT₃ : E.distDef_7 m r ε a := aux_lem_9071 (aux_le_lem_3063 aux_sym_1266 (le_max_right _ _)) hT
  have lift : ∀ (q₀ : ℕ) [NeZero q₀] (X₀ : aux_sym_1797 → aux_sym_8728 E.w.D q₀), E.AuxNs421 m r q₀ → AuxNs2909 X₀ →
      ∃ Y : aux_sym_1797 → aux_sym_8728 E.w.D E.top, AuxNs2909 Y ∧ aux_sym_297 (fun o => E.aux_sym_81 r Y o ≠ E.aux_sym_81 r X₀ o) ≤ E.sc.τ / 16 ∧
        dist (E.aux_sym_74 a q₀ X₀) (E.aux_sym_74 a E.top Y) ≤ ε := by
    intro q₀ _ X₀ hq₀ h_step_36059
    rcases hq₀.2.2 with hqt | hqt
    · exact h₂ E (hE.mono (le_max_right _ _)) m r a hm h_step_38147 hmn ha hr hT₂ q₀ X₀ hq₀ hqt h_step_36059
    · subst hqt
      refine ⟨X₀, h_step_36059, ?_, ?_⟩
      · rw [AuxNs1721.aux_eq_zero_lem_490 (fun o h => h rfl)]
        positivity
      · exact le_of_eq_of_le (dist_eq_zero.mpr rfl) hε0
  obtain ⟨Y, hY, h_step_52911, h_step_53363⟩ := lift q X hq hX
  obtain ⟨Y', hY', h_step_40618, h_step_43200⟩ := lift q' X' hq' hX'
  have h_step_12445 : aux_sym_297 (fun o => E.aux_sym_81 r Y o ≠ E.aux_sym_81 r Y' o) ≤ E.sc.τ / 4 := by
    have h12 : aux_sym_297 (fun o => E.aux_sym_81 r Y o ≠ E.aux_sym_81 r X' o) ≤ E.sc.τ / 16 + E.sc.τ / 8 :=
      AuxNs1721.aux_le_lem_2945 h_step_52911 hres (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2)))
    have h_step_32624 : aux_sym_297 (fun o => E.aux_sym_81 r Y o ≠ E.aux_sym_81 r Y' o) ≤ (E.sc.τ / 16 + E.sc.τ / 8) + E.sc.τ / 16 :=
      AuxNs1721.aux_le_lem_2945 h12 h_step_40618 (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2).symm))
    linarith
  have hmid := h₁ E (hE.mono (le_max_left _ _)) m r a hm h_step_38147 hmn ha hr (aux_lem_20539 hq) ε hT₃ Y Y' hY hY' h_step_12445
  have h_step_45489 : 5 * ε ≤ (E.Z ^ k)⁻¹ := by
    have h_step_52626 : (5 : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by norm_num) (le_trans E.aux_sym_5516 (le_self_pow₀ aux_sym_1266 (by norm_num)))
    have hpos : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos aux_sym_1266) _
    rw [hε, pow_add, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    calc (E.Z ^ k)⁻¹ * (5 * (E.Z ^ 3)⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  calc dist (E.aux_sym_74 a q X) (E.aux_sym_74 a q' X')
      ≤ dist (E.aux_sym_74 a q X) (E.aux_sym_74 a E.top Y) + dist (E.aux_sym_74 a E.top Y) (E.aux_sym_74 a E.top Y') +
          dist (E.aux_sym_74 a E.top Y') (E.aux_sym_74 a q' X') := dist_triangle4 _ _ _ _
    _ ≤ ε + (2 * ε + ε) + ε := by
          rw [dist_comm (E.aux_sym_74 a E.top Y')]
          gcongr
    _ = 5 * ε := by ring
    _ ≤ (E.Z ^ k)⁻¹ := h_step_45489

end aux_sym_10207.AuxNs3964

end
