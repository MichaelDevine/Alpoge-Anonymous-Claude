module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldLe391
public import Proofs.Measure.MeasureGaloisNumberField287
public import Proofs.Measure.MeasureGaloisNumberFieldExists20
public import Proofs.Measure.MeasureGaloisNumberFieldEq128
public import Proofs.Matrix.MatrixDetLogLe6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_exists_lem_367 : ∃ c : ℝ, ∀ aux_sym_9065 ≥ c, h.numberFieldLogSumDef_5 aux_sym_9065 := by
  obtain ⟨c₀, hc₀⟩ := AuxNs6195.log_sum_le_lem_44 h
  have hc0 : 0 ≤ max c₀ 0 := le_max_right _ _
  refine ⟨3 * max c₀ 0, fun aux_sym_9065 aux_sym_10160 => ?_⟩
  have base : ∀ {k : ℕ} (E : h.AuxNs4061 k), E.aux_sym_10349 (0, 1) → h.aux_decl_136 (E.aux_sym_347 (0, 1)) ≤
      ∑ v, h.aux_decl_136 (E.z v) + max c₀ 0 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * (E.aux_sym_5734 + 1)) := by
    intro k E hE
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    have hl : 0 ≤ Real.log (2 * E.H * (E.aux_sym_5734 + 1)) := Real.log_nonneg (by nlinarith [E.aux_sym_5734.cast_nonneg (α := ℝ)])
    have := hc₀ E hE
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left c₀ 0) (sq_nonneg (E.aux_sym_5734 : ℝ))) hl
    linarith
  intro k E
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_step_10213 : (0 : ℝ) ≤ E.aux_sym_5734 := E.aux_sym_5734.cast_nonneg
  have hsq : (0 : ℝ) ≤ (E.aux_sym_5734 : ℝ) ^ 2 := sq_nonneg _
  refine ⟨fun s hs => ⟨AuxNs6195.aux_lem_29929 h E hs, ?_⟩, fun p hp hoff => ⟨AuxNs6195.aux_lem_29929 h E hoff, ?_⟩⟩
  ·
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with h_step_12806
    have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
    set hs' := NumberField.house (s : L)
    have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
    have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
    have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
    have h_step_34342 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
    have h_step_1308 : ∀ v i j, NumberField.house (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (1 + hs') := by
      intro v i j
      have e : (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) = ((E.aux_sym_9587 v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.aux_sym_9587 v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := h_step_34342 0 j
      have g2 := h_step_34342 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have aux_sym_6544 := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.aux_sym_9587 v i 0 : 𝓞 L) : L)
      have aux_sym_1112 := NumberField.house_nonneg ((E.aux_sym_9587 v i 1 : 𝓞 L) : L)
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 aux_sym_6544 (by linarith)]
    set H' := ⌈2 * (E.H : ℝ) * (1 + hs')⌉₊
    have h_step_45165 : 0 < H' := Nat.lt_ceil.mpr (by push_cast; positivity)
    have hb : ∀ v i j, NumberField.house (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (h_step_1308 v i j).trans (Nat.le_ceil _)
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
    have h_step_18213 : E.aux_sym_10349 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hs
    have key := base (AuxNs6195.move h E γ hγ H' h_step_45165 hb) (AuxNs6195.aux_sym_3615 E γ hγ H' h_step_45165 hb h_step_18213)
    rw [AuxNs6195.eq_of_number_field_matrix_lem_6 E γ hγ H' h_step_45165 hb h_step_18213, hcol, AuxNs6195.eq_of_number_field_matrix_lem_4, AuxNs6195.eq_of_number_field_matrix_lem,
      AuxNs6195.aux_eq_lem_5096] at key
    have aux_sym_5417 := AuxNs6195.log_le_lem_738 (H' := (H' : ℝ)) (b := (E.aux_sym_5734 : ℝ) + 1) hH hs0
      (by linarith) (by have := Nat.ceil_lt_add_one (a := 2 * (E.H : ℝ) * (1 + hs')) (by positivity); linarith)
      (by exact_mod_cast h_step_45165)
    have hl : 0 ≤ Real.log (2 * ((E.H : ℝ) + hs') * ((E.aux_sym_5734 : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have t1 := mul_le_mul_of_nonneg_left aux_sym_5417 (mul_nonneg hc0 hsq)
    have t2 : 3 * max c₀ 0 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.aux_sym_5734 : ℝ) + 1)) ≤
        aux_sym_9065 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.aux_sym_5734 : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aux_sym_10160 hsq) hl
    nlinarith
  ·
    obtain ⟨h_step_11910, aux_sym_3145, h_step_11541, aux_sym_6395, aux_sym_7917⟩ := AuxNs6195.matrix_det_le_lem_8 hp
    set M : ℕ := max p.1.natAbs p.2.natAbs
    have hM1 : 1 ≤ M := by
      by_contra hM
      push_neg at hM
      have ha : p.1 = 0 := by omega
      have aux_sym_989 : p.2 = 0 := by omega
      rw [ha, aux_sym_989] at hp
      exact not_isCoprime_zero_zero hp
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := h_step_11910.map (Int.castRingHom (𝓞 L))
    have hγ : γ.det = 1 := by
      rw [show γ = (Int.castRingHom (𝓞 L)).mapMatrix h_step_11910 from rfl, ← RingHom.map_det, aux_sym_6395, map_one]
    have h_step_34342 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ (M : ℝ) + 1 := by
      intro i j
      have := aux_sym_7917 i j
      have e : ((γ i j : 𝓞 L) : L) = ((h_step_11910 i j : ℤ) : L) := by simp [γ]
      rw [e, NumberField.house_intCast]
      exact_mod_cast this
    have h_step_1308 : ∀ v i j, NumberField.house (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (M + 1) := by
      intro v i j
      have e : (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) = ((E.aux_sym_9587 v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.aux_sym_9587 v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := h_step_34342 0 j
      have g2 := h_step_34342 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have aux_sym_6544 := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.aux_sym_9587 v i 0 : 𝓞 L) : L)
      have aux_sym_7333 : (0 : ℝ) ≤ M := M.cast_nonneg
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 aux_sym_6544 (by linarith)]
    set H' : ℕ := 2 * E.H * (M + 1)
    have h_step_45165 : 1 ≤ H' := by
      have := E.one_le
      simp only [H']; nlinarith
    have hb : ∀ v i j, NumberField.house (((E.aux_sym_9587 v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (h_step_1308 v i j).trans (by simp [H'])
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((p.1 : L), (p.2 : L)) := by
      simp [γ, aux_sym_3145, h_step_11541]
    have h_step_18213 : E.aux_sym_10349 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
    have key := base (AuxNs6195.move h E γ hγ H' h_step_45165 hb) (AuxNs6195.aux_sym_3615 E γ hγ H' h_step_45165 hb h_step_18213)
    rw [AuxNs6195.eq_of_number_field_matrix_lem_6 E γ hγ H' h_step_45165 hb h_step_18213, hcol, AuxNs6195.eq_of_number_field_matrix_lem_4, AuxNs6195.eq_of_number_field_matrix_lem,
      AuxNs6195.aux_eq_lem_5096] at key
    have h_step_47676 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have aux_sym_5417 := AuxNs6195.log_le_lem_328 (b := (E.aux_sym_5734 : ℝ) + 1) hH h_step_47676 (by linarith)
    have h_step_43670 : aux_sym_4249.ht p = Real.log M := by simp [aux_sym_4249.ht, M]
    have hcast : ((H' : ℕ) : ℝ) = 2 * (E.H : ℝ) * ((M : ℝ) + 1) := by simp [H']
    rw [hcast] at key
    have hl : 0 ≤ Real.log (2 * (E.H : ℝ) * ((E.aux_sym_5734 : ℝ) + 1)) + Real.log M :=
      add_nonneg (Real.log_nonneg (by nlinarith)) (Real.log_nonneg h_step_47676)
    have t1 := mul_le_mul_of_nonneg_left aux_sym_5417 (mul_nonneg hc0 hsq)
    have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aux_sym_10160 hsq) hl
    rw [h_step_43670]
    nlinarith

theorem aux_exists_lem_114 : ∃ c : ℝ, ∀ aux_sym_9065 ≥ c, h.logSumDef_2 aux_sym_9065 :=
  AuxNs6195.aux_exists_lem_114 h

end AuxStruct6

end aux_sym_9833.Field
