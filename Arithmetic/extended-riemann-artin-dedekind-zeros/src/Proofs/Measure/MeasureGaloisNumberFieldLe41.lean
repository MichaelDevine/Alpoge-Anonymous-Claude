module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldLe125

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1747
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_3176 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y : X) :
    aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h1 := aux_sym_10020.aux_eq_lem_15214 x y
  have h2 := (abs_le.mp (aux_sym_10020.aux_le_lem_2748 x y)).2
  have hx := aux_sym_10020.aux_sym_6881 x
  have hy := aux_sym_10020.aux_sym_6881 y
  have hxy := aux_sym_10020.aux_sym_6881 (x ⊞₂ y)
  nlinarith

theorem sum_le_lem_402 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ν : Type} [Fintype ν]
    (u : ν → X) : aux_sym_2804 (aux_sym_4518 Finset.univ u) ≤ ∑ i, aux_sym_2804 (u i) := by
  classical
  have key : ∀ l : List ν, aux_sym_2804 ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => aux_sym_2804 (u i)).sum := by
    intro l
    induction l with
    | nil => simp [aux_sym_10020.aux_eq_zero_lem_2150]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact le_trans (aux_le_lem_3176 _ _) (by linarith)
  have h := key (Finset.univ : Finset ν).toList
  unfold aux_sym_4518
  refine le_of_le_of_eq h ?_
  exact Finset.sum_map_toList _ _

theorem aux_le_lem_8655 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m q : ℕ) [NeZero q] (a : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q), E.AuxNs2627 m a q → AuxNs2909 X →
      aux_sym_2804 (E.aux_sym_74 a q X) ^ 2 ≤ aux_sym_10827 m a a + (E.sc.T)⁻¹ := by
  refine ⟨3, fun E hE m q _ a X hF hX => ?_⟩
  have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨hF.1, hF.2.1, E.g, E.aux_sym_7415, E.fld_2971, hF.2.2.2.1⟩
  have hc3 : 3 ≤ E.aux_sym_2847 := hE.1
  have h1 := aux_sym_10207.AuxNs205.aux_le_lem_1925 E.ℛ (by omega) (by omega) aux_sym_7163 aux_sym_7163 hF.2.2.2.2 hX
  rw [aux_sym_10020.aux_sym_2604] at h1
  have h_step_48525 := (abs_le.mp h1).2
  have h_step_23599 : aux_sym_2804 (E.aux_sym_74 a q X) = aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) := by
    show aux_sym_2804 (E.S.res.auxDef_6224 _) = _
    unfold aux_sym_9833.Field.aux_sym_5890.auxDef_6224
    exact (aux_sym_6440.aux_le_lem_396 _ _ _ _ 0).2
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_41466 : 0 < E.sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have h_step_9279 : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h_step_9279 (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have aux_sym_4786 : E.sc.T ≠ 0 := h_step_41466.ne'
          field_simp
  rw [h_step_23599]
  linarith

theorem card_le_lem_281 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (aux_sym_2741 : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (∀ i, E.AuxNs2627 m (b i) (q i)) → E.auxDef_4480 aux_sym_2741 →
      aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 b q aux_sym_2741)) ≤ Fintype.card ν * (E.Z * E.sc.T) := by
  obtain ⟨c, hc⟩ := aux_sym_10207.AuxNs3964.aux_le_lem_8427 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m b q _ aux_sym_2741 hF hX
  have hU : ∀ i, AuxNs2909 (aux_sym_2741 i) := (aux_sym_4249.aux_sym_1256.aux_iff_lem_1763.mp hX).1
  have h_step_1054 : 0 ≤ E.Z := by linarith [E.aux_sym_5516]
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have hZT : E.Z ≤ E.Z * E.sc.T := le_mul_of_one_le_right h_step_1054 aux_sym_9572
  have hi : ∀ i, aux_sym_2804 (E.ℛ.aux_sym_3555 (b i) (q i) (aux_sym_2741 i)) ≤ E.Z * E.sc.T := fun i =>
    le_trans ((pow_le_pow_iff_left₀ (aux_sym_10020.aux_sym_6881 _) h_step_1054 two_ne_zero).mp
      (hc E hE m (q i) (b i) (aux_sym_2741 i) (hF i) (hU i))) hZT
  have h_step_23599 : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 b q aux_sym_2741)) = aux_sym_2804 (E.finsetDef_88 b q aux_sym_2741) := by
    show aux_sym_2804 (E.S.res.auxDef_6224 _) = _
    unfold aux_sym_9833.Field.aux_sym_5890.auxDef_6224
    exact (aux_sym_6440.aux_le_lem_396 _ _ _ _ 0).2
  rw [h_step_23599]
  calc aux_sym_2804 (E.finsetDef_88 b q aux_sym_2741) ≤ ∑ i, aux_sym_2804 (E.ℛ.aux_sym_3555 (b i) (q i) (aux_sym_2741 i)) := sum_le_lem_402 _
    _ ≤ ∑ _i : ν, E.Z * E.sc.T := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * (E.Z * E.sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end aux_sym_10207.AuxNs3964.AuxNs1747

end
