module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe247
public import Proofs.Measure.MeasureGaloisNumberField69
public import Proofs.Measure.MeasureGaloisNumberFieldLe272
public import Proofs.Measure.MeasureGaloisNumberFieldLe135

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs865

theorem matrix_dist_le_lem : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : aux_sym_4209 L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i))
      (W : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)), G = matrixOptionDef_8 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.AuxNs2627 m s (q i)) → (∀ i, E.AuxNs2627 m s (q' i)) → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, E.AuxNs421 m r (q' i)) → E.auxDef_4480 X → E.auxDef_4480 W →
      (∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r (W i) ω ≠ E.matrixSumDef_18 G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q' W)) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := dist_card_le_lem_8 (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := MeasureGaloisNs161.dist_card_le_lem_11 (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := AuxNs6805.aux_le_lem_5276 (L := L)
  obtain ⟨c₄, h₄⟩ := AuxNs6805.aux_lem_21933 (L := L)
  obtain ⟨h_step_17870, h₅⟩ := MeasureGaloisNs153.aux_le_lem_7909 (L := L)
  refine ⟨max k₁ k₂, max (max c₁ c₂) (max c₃ (max c₄ h_step_17870)), fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX
    h_step_44254 h_step_31698 h_step_18188 h_step_12165 h_step_34167 h_step_24634 hres => ?_⟩
  subst hG
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have h_step_38527 : ∀ k₀ ≤ max k₁ k₂, E.AuxNs2658 m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    AuxNs2658.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_1266 hk)) h_step_31698
  obtain ⟨hm1, hmn, h_step_38147, hon, -⟩ := hfX none
  obtain ⟨e, aux_sym_7598, h_step_33909, -⟩ := h₃ E (hE.mono (by omega)) m r hm1 h_step_38147 hmn hr
  have hP0 : E.P ≠ 0 := E.p.1.P.prop.ne_zero
  let aux_sym_521 : Option μ → ℕ := fun i => Option.elim i (E.P ^ e) (fun _ => E.P ^ e * E.Υ ^ 2)
  have aux_sym_5980 : ∀ i, NeZero (aux_sym_521 i) := fun i => ⟨by
    cases i with
    | none => exact pow_ne_zero _ hP0
    | some _ => exact mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (NeZero.ne E.Υ))⟩
  have h_step_51285 : ∀ i, E.AuxNs421 m r (aux_sym_521 i) := fun i => by
    cases i with
    | none => exact aux_sym_7598
    | some _ => exact h_step_33909
  have h_step_34073 : ∀ i, E.AuxNs2627 m s (aux_sym_521 i) := fun i =>
    ⟨hm1, hmn, h_step_38147, hon, h₄ E (hE.mono (by omega)) m r (aux_sym_521 i) hm1 h_step_38147 hmn hr (h_step_51285 i)⟩
  have aux_sym_8919 : r ≤ e := by
    have h1 : E.P ^ r * E.Υ ^ 2 ≤ E.P ^ e := aux_sym_7598.2.1
    have h2 : E.P ^ r ≤ E.P ^ e :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) h1
    exact (Nat.pow_le_pow_iff_right (lt_of_lt_of_le (by norm_num) E.aux_sym_10850)).1 h2
  have h_step_50477 : ∀ k : μ, E.P ^ r ∣ aux_sym_521 (some k) := fun _ =>
    Dvd.dvd.mul_right (pow_dvd_pow _ aux_sym_8919) _
  obtain ⟨V, h_step_43549, hV⟩ := h₅ E (hE.mono (by omega)) m r q aux_sym_521 X h_step_18188 h_step_51285 h_step_34167
  have hτ := E.sc.aux_sym_3445
  have d1 := h₁ E (hE.mono (by omega)) m r (fun _ => s) q aux_sym_521 X V hcard (fun i => hfX i) h_step_34073
    (fun _ => h_step_38527 k₁ (le_max_left _ _)) h_step_18188 h_step_51285 h_step_34167 h_step_43549 (fun i => (hV i).trans (by linarith))
  have d2 := h₂ E (hE.mono (by omega)) m r e s aux_sym_521 V rfl (fun _ => rfl) hcard hr h_step_34073
    (h_step_38527 k₂ (le_max_right _ _)) h_step_51285 h_step_43549
  have h_step_16837 : ∀ i, aux_sym_297 (fun o => E.aux_sym_81 r (MeasureGaloisNs80.optionDef_86 E V i) o ≠ E.aux_sym_81 r (W i) o) ≤ E.sc.τ / 8 := by
    intro i
    cases i with
    | none =>
      calc _ ≤ aux_sym_297 (fun o => E.aux_sym_81 r (X none) o ≠ E.aux_sym_81 r (V none) o ∨
            E.aux_sym_81 r (W none) o ≠ E.matrixSumDef_18 (matrixOptionDef_8 μ) r X none o) := by
            apply MeasureGaloisNs80.aux_le_lem_857
            intro o ho
            rw [MeasureGaloisNs80.eq_of_option_lem_3]
            by_contra hc
            push Not at hc
            exact ho (hc.1.symm.trans hc.2.symm)
        _ ≤ _ := (MeasureGaloisNs80.aux_le_lem_3054 _ _).trans (by linarith [hV none, hres none])
    | some k =>
      calc _ ≤ aux_sym_297 (fun o => (E.aux_sym_81 r (X (some k)) o ≠ E.aux_sym_81 r (V (some k)) o ∨
            E.aux_sym_81 r (X none) o ≠ E.aux_sym_81 r (V none) o) ∨
            E.aux_sym_81 r (W (some k)) o ≠ E.matrixSumDef_18 (matrixOptionDef_8 μ) r X (some k) o) := by
            apply MeasureGaloisNs80.aux_le_lem_857
            intro o ho
            rw [MeasureGaloisNs80.eq_of_option_lem_6]
            by_contra hc
            push Not at hc
            apply ho
            rw [MeasureGaloisNs80.eq_of_option_lem_38 E V r k (h_step_50477 k) o, ← hc.1.1, ← hc.1.2, hc.2]
        _ ≤ aux_sym_297 (fun o => E.aux_sym_81 r (X (some k)) o ≠ E.aux_sym_81 r (V (some k)) o ∨
            E.aux_sym_81 r (X none) o ≠ E.aux_sym_81 r (V none) o) +
            aux_sym_297 (fun o => E.aux_sym_81 r (W (some k)) o ≠ E.matrixSumDef_18 (matrixOptionDef_8 μ) r X (some k) o) :=
          MeasureGaloisNs80.aux_le_lem_3054 _ _
        _ ≤ (aux_sym_297 (fun o => E.aux_sym_81 r (X (some k)) o ≠ E.aux_sym_81 r (V (some k)) o) +
            aux_sym_297 (fun o => E.aux_sym_81 r (X none) o ≠ E.aux_sym_81 r (V none) o)) +
            aux_sym_297 (fun o => E.aux_sym_81 r (W (some k)) o ≠ E.matrixSumDef_18 (matrixOptionDef_8 μ) r X (some k) o) := by
          gcongr
          exact MeasureGaloisNs80.aux_le_lem_3054 _ _
        _ ≤ E.sc.τ / 8 := by linarith [hV (some k), hV none, hres (some k)]
  have d3 := h₁ E (hE.mono (by omega)) m r (fun _ => s) aux_sym_521 q' (MeasureGaloisNs80.optionDef_86 E V) W hcard h_step_34073
    (fun i => h_step_44254 i) (fun _ => h_step_38527 k₁ (le_max_left _ _)) h_step_51285 h_step_12165 (MeasureGaloisNs80.of_option_lem_8 E h_step_43549) h_step_24634 h_step_16837
  have hz : E.Z⁻¹ * 3 ≤ 1 := by
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith [E.aux_sym_5516]
  have h_step_20411 : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
  have h_step_45489 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    calc 3 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = (E.Z ^ k)⁻¹ * (E.Z⁻¹ * 3) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz h_step_20411
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have t1 := dist_triangle (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q' W))
    (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) aux_sym_521 (MeasureGaloisNs80.optionDef_86 E V))) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X))
  have t2 := dist_triangle (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) aux_sym_521 (MeasureGaloisNs80.optionDef_86 E V)))
    (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) aux_sym_521 V)) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) q X))
  rw [dist_comm] at d1 d3
  linarith

end AuxNs865

end aux_sym_10207.AuxNs3964

end
