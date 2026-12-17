module

public import Proofs.Measure.MeasureGaloisNumberField143
public import Proofs.Measure.MeasureGaloisNumberFieldLe97

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4475

theorem dist_card_le_lem_7 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → aux_sym_4209 L) (s : aux_sym_4209 L) (aux_sym_4611 h_step_55642 : ι → ℕ) [∀ i, NeZero (aux_sym_4611 i)] [∀ i, NeZero (h_step_55642 i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (aux_sym_4611 i)) → (∀ i, E.AuxNs2627 m s (h_step_55642 i)) →
      (∀ i τ j μ, a i τ j μ ≤ s τ j μ) → (∀ i, h_step_55642 i * E.Υ ≤ aux_sym_4611 i) →
      AuxNs2909 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      dist (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 (fun i => aux_sym_840 (X i) (D i)) ⊞₂ E.finsetDef_88 (fun _ => s) h_step_55642 D))
        (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 X ⊞₂ E.finsetDef_88 (fun _ => s) h_step_55642 D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE ι _ _ m a s aux_sym_4611 h_step_55642 _ _ X D hι haf aux_sym_9274 hle hq hXD => ?_⟩
  obtain ⟨hc, hZT, -⟩ := hE
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_54745 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ aux_sym_1266 (by omega)) hZT
  have h_step_24039 : 2 * (Fintype.card ι : ℝ) ≤ E.sc.T := by
    have h1 : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ aux_sym_1266 (by omega)) hZT
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      nlinarith [pow_pos h_step_1054 κ, E.aux_sym_5516]
    linarith
  have hc1 : 1 ≤ E.aux_sym_2847 := by omega
  have aux_sym_939 : ∀ {b : aux_sym_4209 L} {q : ℕ}, E.AuxNs2627 m b q → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.aux_sym_7415, E.fld_2971, h.2.2.2.1⟩
  have h_step_16837 : ∀ i, aux_sym_297 (fun o => E.w.algHomDef_175 1 (aux_sym_840 (X i) (D i)) o ≠
      E.w.algHomDef_175 1 (X i) o + (fun _ => (-1 : 𝓞 L)) i * E.w.algHomDef_175 1 (D i) o) ≤ E.sc.τ / 8 := by
    intro i
    have hw := (aux_sym_10207.AuxNs205.card_le_lem_51 (X i) (D i) (aux_lem_9231 hXD i)
      (fun y => -aux_sym_1850 (E.w.aux_decl_33 1) y) (aux_sym_8252 := h_step_55642 i) (fun δ => aux_le_lem_829 E δ)).2
    rw [aux_eq_lem_7009]
    refine le_trans (le_of_eq (aux_sym_1069.aux_eq_lem_4678 fun o => ?_)) (le_trans hw ?_)
    · beta_reduce
      rw [neg_one_mul]
    · have hqX : (0 : ℝ) < aux_sym_4611 i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (aux_sym_4611 i))
      have h_step_15745 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)
      have h_step_42409 : ((h_step_55642 i : ℕ) : ℝ) * (E.Υ : ℝ) ≤ aux_sym_4611 i := by exact_mod_cast hq i
      have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
      have aux_sym_2075 : (Fintype.card E.w.D :  ℝ) * ((h_step_55642 i : ℕ) : ℝ) / aux_sym_4611 i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) := by
        rw [div_le_div_iff₀ hqX h_step_15745]
        nlinarith [mul_le_mul_of_nonneg_left h_step_42409 aux_sym_6653]
      exact le_trans aux_sym_2075 (card_le_lem_242       E hc1 h_step_54745)
  have h_step_45126 := aux_sym_10207.AuxNs205.dist_finset_le_of_card_lem_2 E.ℛ (q := aux_sym_4611) (q' := h_step_55642) (q'' := aux_sym_4611) (a := a) (a' := fun _ => s)
    h_step_24039 hc1 (fun i => aux_sym_939 (haf i)) (fun i => aux_sym_939 (aux_sym_9274 i)) hle (fun i => (haf i).2.2.2.2) (fun i => (aux_sym_9274 i).2.2.2.2)
    (fun i => (haf i).2.2.2.2) (X := X) (Y := D) (X' := fun i => aux_sym_840 (X i) (D i)) hXD (aux_lem_16844 hXD)
    (fun _ => -1) (fun _ => Or.inr rfl) h_step_16837
  have he1 : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have h_step_41466 : 0 < E.sc.T := by linarith
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos h_step_1054 k) (pow_le_pow_left₀ h_step_1054.le h_step_54745 k)
  calc _ ≤ _ := E.S.res.dist_le_lem_162 _ _
    _ ≤ _ := h_step_45126
    _ ≤ _ := h_step_14050

end AuxNs4475

end aux_sym_10207.AuxNs3964

end
