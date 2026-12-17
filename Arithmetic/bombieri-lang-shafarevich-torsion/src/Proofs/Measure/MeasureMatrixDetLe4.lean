import Proofs.Matrix.MatrixDetComplexEq13
import Proofs.Matrix.MatrixComplexNormEqZero3
import Proofs.Matrix.MatrixDetComplex46
import Proofs.Measure.MeasureIntegralMatrixDefs

namespace AuxNs4304

open AuxNs2092.K Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem le_of_norm_lem_12 (h : aux_sym_4990 Ω) {t : ℝ} (k : ∀ a, ‖aux_sym_4578 Ω a‖ ≤ t) : 1 ≤ t := by
  have e := AuxNs824.aux_eq_lem_16211 h 0
  have z : AuxNs824.aux_decl_329 (0 : Fin g → ℤ) = 0 := funext fun i => by simp [AuxNs824.aux_decl_329]
  simp only [AuxNs824.co, AuxNs824.aux_eq_zero_lem_647, z, zero_dotProduct, mul_zero, add_zero, neg_zero, AuxNs824.aux_eq_lem_5043, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := AuxNs824.aux_sym_8728 0) (f := fun x => aux_sym_4578 Ω (0, x))
    (by simp [AuxNs824.aux_sym_10069]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, AuxNs824.aux_sym_10069] using this

theorem norm_le_lem_282 (h : aux_sym_4990 Ω) : ∃ t : ℝ, ∀ a, ‖aux_sym_4578 Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := aux_lem_32368 h.2
  simp only [← aux_eq_lem_12187 h.1, complex_eq_of_option_lem_4]
  exact ⟨_, fun a => k.norm_le_lem_176 (complex_of_option_lem_3 none) a (m := 0) fun l => by
    simpa [matrixComplexDef_105] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem aux_lem_14067 (h : aux_sym_4990 Ω) : ∃ W, ReflTransGen AuxNs57 Ω W ∧ aux_sym_4990 W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    AuxNs6529 (W.map im) ∧ ∀ c, ∃ a, ‖aux_sym_4578 W c‖ = ‖aux_sym_4578 Ω a‖ := by
  obtain ⟨U, hU⟩ := exists_of_matrix_lem_12 h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := AuxNs57.rotate Ω _ u
  have n₁ := norm_eq_of_matrix_det_lem_3 h _ u
  have e : matrixDef_141 U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [matrixDef_141, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.aux_sym_5808 h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := AuxNs57.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.aux_sym_5808 h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := norm_eq_of_matrix_lem_2 h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem aux_lem_15611 (h : aux_sym_4990 Ω) : ∃ W, AuxNs143 W ∧ ReflTransGen AuxNs57 Ω W := by
  obtain ⟨t, ht⟩ := norm_le_lem_282 h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖aux_sym_4578 Ω a‖ ^ 4 ≤ 2 ^ k := fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := le_of_norm_lem_12 h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, aux_sym_3326, n⟩ := aux_lem_14067 h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, aux_sym_3326⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((AuxNs57.invert W i).aux_sym_5808 hW) fun c => by
      obtain ⟨a, ha⟩ := norm_eq_lem_69 hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), aux_lt_lem_291 hW i]
      have := hk b
      rw [show ‖aux_sym_4578 (matrixComplexDef_99 i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖aux_sym_4578 Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (aux_sym_4578 Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (AuxNs57.invert W i)).trans s'⟩

end AuxNs4304
