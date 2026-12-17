module
public import Proofs.NumberField.NumberFieldMatrixDetNeZero10
public import Proofs.NumberField.NumberFieldMatrixSubmoduleEq14
public import Proofs.NumberField.NumberFieldRingHomAlgHomLe3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 NumberField

namespace AuxNs3692
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : aux_sym_279} (aux_sym_6979 : AuxNs3692 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem number_field_matrix_ne_zero_lem_3 (hb : ∀ j, b j = (ω j : L)) (deg : AuxNs273 A) (S : aux_sym_6979.W.M.Sub κ) (hS : aux_sym_6979.W.AuxNs457 S) :
    ∃ C : ℝ, ∀ a : 𝓞 L, a ≠ 0 →
      A.aux_sym_358 (aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L)))) (aux_sym_6979.e κ S) ≤
        (Fintype.card D * aux_sym_3844.aux_sym_6360 S) * Real.log (NumberField.house (a : L)) + C := by
  classical
  obtain ⟨c₀, hc₀, hrep⟩ := aux_le_lem_1289 ω
  set H : ℝ := ∑ j, house ((ω j : 𝓞 L) : L)
  have h_step_8519 : 0 ≤ H := Finset.sum_nonneg fun j _ => house_nonneg _
  set M : ℝ := c₀ * (H + 1) with hM
  have hlg : 0 ≤ (Fintype.card D : ℝ) * aux_sym_3844.aux_sym_6360 S := mul_nonneg (Nat.cast_nonneg _) (aux_sym_3844.aux_le_lem_9167 S)
  refine ⟨(Fintype.card D * aux_sym_3844.aux_sym_6360 S) * Real.log M +
      Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)), fun a ha => ?_⟩
  set g := aux_decl_305 ω (a • (1 : Matrix κ κ (𝓞 L)))
  have hinj : Function.Injective g.mulVec := by
    refine matrix_injective_lem_8 ω ?_
    intro v w hvw
    have h1 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec v = a • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec w = a • w := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, h2] at hvw
    exact smul_right_injective _ ha hvw
  have h_step_5657 := deg.aux_sym_4418 g (aux_sym_6979.e κ S) (aux_sym_6979.aux_sym_10175 S hS) hinj
  rw [aux_sym_6979.matrix_eq_lem_67 ω hb a ha S] at h_step_5657
  have h_step_13495 : A.aux_sym_358 g (aux_sym_6979.e κ S) ≤ aux_sym_3844.aux_sym_6360 (aux_sym_6979.e κ S) * Real.log (aux_sym_109 g) + matrixLogFinsetDef g := by
    linarith only [h_step_5657]
  rw [aux_sym_6979.card_fld_10] at h_step_13495
  have aux_sym_6613 : matrixLogFinsetDef g ≤ Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) := by
    unfold matrixLogFinsetDef
    calc _ ≤ ∑ _k : κ × D, Real.log (1 + Fintype.card (κ × D)) := by
          refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
          have : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ Fintype.card (κ × D) := by
            exact_mod_cast Finset.card_filter_le _ _
          linarith
      _ = _ := by simp
  have aux_sym_8976 : 1 ≤ c₀ * house (a : L) := by
    have hr : ω.repr a ≠ 0 := by simpa using ha
    obtain ⟨j, hj⟩ : ∃ j, ω.repr a j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hr (Finsupp.ext h)
    calc (1 : ℝ) ≤ |(ω.repr a j : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hj
      _ ≤ c₀ * house (a : L) := hrep a j
  have ha0 : 0 ≤ house (a : L) := house_nonneg _
  have h_step_29088 : 1 ≤ M * house (a : L) := by
    have : c₀ * house (a : L) ≤ M * house (a : L) := by
      rw [hM]
      apply mul_le_mul_of_nonneg_right _ ha0
      nlinarith
    linarith
  have h_step_1308 : ∀ p q, |((g p q : ℤ) : ℝ)| ≤ M * house (a : L) := by
    intro p q
    have hx : house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 : 𝓞 L)) : L) ≤ house (a : L) := by
      by_cases h : p.1 = q.1
      · simp [h]
      · have h0 : house (0 : L) = 0 := by
          have := (house_intCast (0 : ℤ) : house ((0 : ℤ) : L) = _)
          simpa using this
        simpa [Matrix.one_apply_ne h, h0] using ha0
    have h_step_54697 : house ((ω q.2 : 𝓞 L) : L) ≤ H :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 L) : L)) (fun j _ => house_nonneg _)
        (Finset.mem_univ q.2)
    calc |((g p q : ℤ) : ℝ)|
        ≤ c₀ * house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 * ω q.2 : 𝓞 L)) : L) := hrep _ _
      _ ≤ c₀ * (house (a : L) * H) := by
          apply mul_le_mul_of_nonneg_left _ hc₀
          push_cast
          exact (house_mul_le _ _).trans (mul_le_mul hx h_step_54697 (house_nonneg _) ha0)
      _ ≤ M * house (a : L) := by
          rw [hM]
          nlinarith [mul_nonneg hc₀ ha0]
  have hsup : (aux_sym_109 g : ℝ) ≤ M * house (a : L) := by
    have : aux_sym_109 g ≤ ⌊M * house (a : L)⌋₊ := by
      unfold aux_sym_109
      refine Finset.sup_le fun p _ => Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact h_step_1308 p.1 p.2
    exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
  have aux_sym_5417 : Real.log (aux_sym_109 g) ≤ Real.log M + Real.log (house (a : L)) := by
    have aux_sym_7333 : M ≠ 0 := by
      rintro h
      rw [h, zero_mul] at h_step_29088
      linarith
    have h_step_27332 : house (a : L) ≠ 0 := by
      rintro h
      rw [h, mul_zero] at h_step_29088
      linarith
    rw [← Real.log_mul aux_sym_7333 h_step_27332]
    rcases (Nat.cast_nonneg (aux_sym_109 g) : (0 : ℝ) ≤ _).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg h_step_29088
    · exact Real.log_le_log hpos hsup
  calc A.aux_sym_358 g (aux_sym_6979.e κ S)
      ≤ (Fintype.card D * aux_sym_3844.aux_sym_6360 S) * Real.log (aux_sym_109 g) + matrixLogFinsetDef g := h_step_13495
    _ ≤ (Fintype.card D * aux_sym_3844.aux_sym_6360 S) * (Real.log M + Real.log (house (a : L))) +
          Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) :=
        add_le_add (mul_le_mul_of_nonneg_left aux_sym_5417 hlg) aux_sym_6613
    _ = _ := by ring

end AuxNs3692

end aux_sym_9833.Field
