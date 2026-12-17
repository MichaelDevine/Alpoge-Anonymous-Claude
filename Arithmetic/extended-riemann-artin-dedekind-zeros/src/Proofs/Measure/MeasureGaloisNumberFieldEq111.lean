module

public import Proofs.Measure.MeasureGaloisNumberField190
public import Proofs.Measure.MeasureGaloisNumberFieldNe4
public import Proofs.Galois.GaloisNumberFieldDistEq7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_eq_lem_16651 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x y : X) : aux_sym_6129 x y = aux_sym_6129 y x := by
  simp only [aux_sym_6129, dist_comm]
  ring

private theorem log_card_le_lem_18 (E : AuxNs3964 L) (hE : E.AuxNs149 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.aux_sym_5516
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [AuxNs3964.top]
  rw [htop, Real.log_pow]
  have h_step_660 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have h_step_55398 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos h_step_1054).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_step_45699 : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (h_step_660.trans h_step_55398) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h_step_45699) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg h_step_1054.le (by linarith [E.aux_sym_5516] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

theorem card_le_lem_402 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (Ê : ν → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ]
      (V : aux_sym_1797 → Γ) (z : E.w.W.M.F), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (m : ℝ) ≤ E.Z →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.AuxNs2627 m (a i) (q i)) → (∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.AuxNs421 m r (q i)) → E.auxDef_4480 X → AuxNs2909 (fun ω => ((fun i => Ê i ω), V ω)) →
      (∀ i, aux_sym_297 (fun ω => Ê i ω ≠ E.aux_sym_81 r (X i) ω) ≤ E.sc.τ / 8) → E.AuxNs458 z → aux_sym_2804 z ≤ E.Z ^ κ → aux_sym_34 V z →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (E.S.aux_sym_27 z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_step_14193⟩ := dist_card_le_lem_8 (L := L) κ (k + κ + 1)
  obtain ⟨c₂, hST⟩ := MeasureGaloisNs43.card_le_lem_328 (L := L) κ (k + 1)
  refine ⟨k', max (max c₁ c₂) 7, ?_⟩
  intro E hE ν _ _ m r a q _ X Ê Γ _ V z hν _hm hr h_step_20527 h_step_51779 h_step_52402 hX h_step_30576 h_step_43093 hz h_step_45960 hzV
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_18360 : E.AuxNs149 7 := hE.mono (le_max_right _ _)
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.aux_sym_5516
  have h_step_32667 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h5 : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ aux_sym_1266 (by norm_num))
    exact_mod_cast h5.trans (Nat.le_ceil _)
  obtain ⟨aux_sym_2741, h_step_11899, hres⟩ := MeasureGaloisNs52.aux_lem_20165 E r h_step_32667 Ê V h_step_30576
  have h_step_20738 : ∀ i, q i ≤ E.top := fun i => by
    rcases (h_step_52402 i).2.2 with h | h
    · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
    · exact h.le
  have h_step_41640 : ∀ i, E.AuxNs421 m r E.top := fun i =>
    ⟨(h_step_52402 i).1.trans (by exact_mod_cast h_step_20738 i), (h_step_52402 i).2.1.trans (h_step_20738 i), Or.inr rfl⟩
  have h_step_26623 : ∀ i, E.AuxNs2627 m (a i) E.top := fun i => by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := h_step_20527 i
    exact ⟨h1, h2, h3, h4, h5.trans (by exact_mod_cast h_step_20738 i), log_card_le_lem_18 E h_step_18360⟩
  haveI : ∀ i : ν, NeZero ((fun _ : ν => E.top) i) := fun _ => E.h_step_15646
  have hXs : E.auxDef_4480 (q := fun _ : ν => E.top) aux_sym_2741 := aux_sym_1069.aux_sym_9113 (E := fun ω i => aux_sym_2741 i ω) (E' := V) h_step_11899
  have h_step_36376 : ∀ i, aux_sym_297 (fun o => E.aux_sym_81 r (X i) o ≠ E.aux_sym_81 r (aux_sym_2741 i) o) ≤ E.sc.τ / 8 := fun i => by
    rw [hres i]
    have he : (fun o => E.aux_sym_81 r (X i) o ≠ Ê i o) = (fun o => Ê i o ≠ E.aux_sym_81 r (X i) o) :=
      funext fun o => propext ne_comm
    rw [he]
    exact h_step_43093 i
  have hdist := h_step_14193 E h_step_20940 m r a q (fun _ => E.top) X aux_sym_2741 hν h_step_20527 h_step_26623 h_step_51779 h_step_52402 h_step_41640 hX hXs h_step_36376
  have h_step_13266 := hST E h_step_26162 m a (fun _ => E.top) aux_sym_2741 V z hν h_step_26623 h_step_11899 hz hzV
  have hlip := aux_le_lem_3977 (E.S.aux_sym_27 z) (E.S.aux_sym_27 (E.finsetDef_88 a q X))
    (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => E.top) aux_sym_2741))
  have h_step_14260 : aux_sym_2804 (E.S.aux_sym_27 z) = aux_sym_2804 z := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 (S := E.S) z
  have hκ : E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_step_1054.ne'), one_mul]
  have h_step_1806 : aux_sym_2804 (E.S.aux_sym_27 z) * dist (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (E.S.aux_sym_27 (E.finsetDef_88 a (fun _ => E.top) aux_sym_2741)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [h_step_14260, ← hκ]
    exact mul_le_mul h_step_45960 hdist dist_nonneg (by positivity)
  have hfin : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h1 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_step_1054]
      linarith [E.aux_sym_5516]
    nlinarith
  rw [aux_eq_lem_16651] at h_step_13266 ⊢
  have h3 := (abs_le.mp hlip).2
  linarith

end aux_sym_10207.AuxNs3964

end
