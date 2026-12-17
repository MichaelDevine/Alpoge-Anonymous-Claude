module

public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasurableMeasureGalois3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs4248
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section h_step_51936

private theorem sum_eq_of_finset_lem_61 (E : AuxNs3964 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (aux_sym_4518 s u).aux_sym_181 = ∑ i ∈ s, (u i).aux_sym_181 := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).aux_sym_181 = (l.map aux_sym_6440.aux_sym_181).sum := by
    intro l
    induction l with
    | nil => simpa using aux_sym_6440.aux_sym_8397
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, aux_sym_6440.aux_eq_lem_2289, ih]
  unfold aux_sym_4518
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

private theorem aux_eq_zero_lem_408 (E : AuxNs3964 L) {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} {X : aux_sym_1797 → aux_sym_8728 E.w.D q}
    (h1 : 1 ≤ m) (hn : m ≤ E.sc.n) (ha : aux_sym_4209.aux_sym_7508 E.g m a) (hq : aux_sym_7570 E.w E.sc m q) (hX : AuxNs2909 X) :
    (E.ℛ.aux_sym_3555 a q X).aux_sym_181 = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

private theorem aux_le_lem_4430 (E : AuxNs3964 L) : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (Nat.cast_nonneg _).trans (E.sc.aux_sym_7862 P hP).2

private theorem aux_lem_926 (E : AuxNs3964 L) (F : E.AuxNs6642) : aux_sym_7570 E.w E.sc F.m F.q₁ := by
  obtain ⟨hA1, hA2⟩ := F.adm
  obtain ⟨hS1, -, -⟩ := F.side
  have h_step_14938 : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_step_9033 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  refine ⟨?_, ?_⟩
  · have h_step_42166 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    rcases Nat.lt_or_ge E.Υ 2 with h_step_2954 | h_step_2954
    · have h1 : E.Υ = 1 := by omega
      rw [F.q₁_eq, h1, Nat.div_one]
      exact hA1
    · have h_step_51132 : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h_step_2954
      have ht : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (aux_le_lem_4430 E) _
      have hlo : E.sc.lo ≤ (E.Υ : ℝ) :=   by
        rcases le_or_gt E.sc.lo 1 with    h | h
        · exact h.trans (by linarith)
        · have h2 : E.sc.lo ≤ E.sc.lo     ^ 2 := by nlinarith
          refine h2.trans (le_of_eq_of_le rfl ?_)
          have h3 := E.fld_1571
          have h4 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) :     ℝ) ^ E.υ := by
            simp only [AuxNs3964.Υ, AuxNs3964.P,         Nat.cast_pow]
          rw [h4]
          exact h3
      have aux_sym_2075 : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        have h1 := Nat.lt_div_mul_add     (a := F.q) (b := E.Υ) (by omega)
        rw [← F.q₁_eq] at h1
        have h2 : ((F.q : ℕ) : ℝ) < ((F.q₁ * E.Υ + E.Υ : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      have h_step_7688 : E.sc.Y ^ F.m * (E.Υ  : ℝ) ≤ F.q₁ := by
        rcases le_or_gt (E.sc.Y ^ F.m     * (E.Υ : ℝ)) 1 with h | h
        · exact h.trans h_step_14938
        · have h4 : E.sc.Y ^ F.m * (E.Υ   : ℝ) ^ 4 =
              (E.sc.Y ^ F.m * (E.Υ : ℝ))  * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) := by ring
          have h5 : (E.sc.Y ^ F.m * (E.Υ  : ℝ)) * (E.Υ : ℝ) ^ 2 < (F.q₁ : ℝ) + 1 := by
            have aux_sym_10106 : (E.sc.Y ^ F.m * (E.Υ : ℝ)) * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
              rw [← h4]
              exact lt_of_le_of_lt hS1    aux_sym_2075
            exact lt_of_mul_lt_mul_right  aux_sym_10106 (by linarith)
          nlinarith
      calc E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) := mul_le_mul_of_nonneg_left hlo ht
        _ ≤ F.q₁ := h_step_7688
  · refine le_trans ?_ hA2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by exact_mod_cast h_step_9033)) (Nat.cast_nonneg _)

end h_step_51936

theorem aux_eq_zero_lem_268 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, F.aux_sym_7479.aux_sym_181 = 0 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hon : aux_sym_4209.aux_sym_7508 E.g F.m F.y := by
    refine AuxNs3630.aux_sym_7704 E fun τ j => ?_
    unfold aux_sym_7240
    split_ifs
    · exact F.aux_sym_1246.trans F.r_le
    · exact Nat.zero_le _
  have hXs : ∀ k, AuxNs2909 (F.aux_sym_2741 k) :=
    (aux_iff_lem_1763.1 (aux_sym_1069.aux_sym_10511 F.aux_sym_4795)).1
  show (aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 k)).aux_sym_181 = 0
  rw [sum_eq_of_finset_lem_61 E]
  exact Finset.sum_eq_zero fun k _ => aux_eq_zero_lem_408 E F.fld_1701 F.m_le_n hon (aux_lem_926 E F) (hXs k)

end aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs4248

end
