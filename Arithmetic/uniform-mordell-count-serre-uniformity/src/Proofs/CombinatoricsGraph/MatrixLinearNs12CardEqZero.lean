module
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticNs2520

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Matrix Polynomial
open scoped MatrixGroups

private lemma card_eq_zero_lem_40 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α β γ : F) (h : ¬(α = 0 ∧ β = 0 ∧ γ = 0)) :
    (Finset.univ.filter fun t : F => α * t ^ 2 + β * t + γ = 0).card ≤ 2 := by
  set P : F[X] := C α * X ^ 2 + C β * X + C γ with hP
  have hP0 : P ≠ 0 := by
    intro h0
    apply h
    have h2 := congrArg (fun P : F[X] => P.coeff 2) h0
    have h1 := congrArg (fun P : F[X] => P.coeff 1) h0
    have h_deriv_hyp_28 := congrArg (fun P : F[X] => P.coeff 0) h0
    simp [hP, coeff_X, coeff_C] at h2 h1 h_deriv_hyp_28
    exact ⟨h2, h1, h_deriv_hyp_28⟩
  calc (Finset.univ.filter fun t : F => α * t ^ 2 + β * t + γ = 0).card
      ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
        simp [hP, ht]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ ≤ 2 := natDegree_quadratic_le

private lemma card_le_lem_676 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (j₀ j₁ j₂ k a b c : F) (hD : j₀ ^ 2 + j₁ * j₂ ≠ 0) (hk : k ≠ 0)
    (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (Finset.univ.filter fun v : F × F =>
      -j₂ * v.1 ^ 2 + 2 * j₀ * v.1 * v.2 + j₁ * v.2 ^ 2 = k ∧ a * v.1 + b = c * v.2).card ≤ 2 := by
  by_cases hc : c = 0
  · by_cases ha : a = 0
    · have hb : b ≠ 0 := by tauto
      have : (Finset.univ.filter fun v : F × F =>
          -j₂ * v.1 ^ 2 + 2 * j₀ * v.1 * v.2 + j₁ * v.2 ^ 2 = k ∧ a * v.1 + b = c * v.2) = ∅ := by
        ext v
        simp [ha, hc, hb]
      rw [this, Finset.card_empty]
      exact Nat.zero_le 2
    refine le_trans (Finset.card_le_card_of_injOn (fun v : F × F => v.2) ?_ ?_)
      (card_eq_zero_lem_40 (j₁ * a ^ 2) (-2 * j₀ * a * b) (-j₂ * b ^ 2 - k * a ^ 2) ?_)
    · intro v core_arithmetic_eq_lem_15176
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
      obtain ⟨hq, hl⟩ := core_arithmetic_eq_lem_15176
      rw [hc, zero_mul] at hl
      linear_combination a ^ 2 * hq + (-j₂ * (b - a * v.1) - 2 * j₀ * a * v.2) * hl
    · intro v core_arithmetic_eq_lem_15176 w hw hvw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 hw
      have h1 : a * v.1 = a * w.1 := by
        have := core_arithmetic_eq_lem_15176.2; have := hw.2; rw [hc] at *; linear_combination core_arithmetic_eq_lem_15176.2 - hw.2
      exact Prod.ext (mul_left_cancel₀ ha h1) hvw
    · rintro ⟨hα, hβ, hγ⟩
      by_cases hb : b = 0
      · subst hb
        exact hk (by simpa [ha] using hγ)
      · have prop_fld_236 : j₀ = 0 := by
          have : (2 * a * b) * j₀ = 0 := by linear_combination -hβ
          exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero h2 ha) hb)
        have hj₁ : j₁ = 0 := (mul_eq_zero.1 hα).resolve_right (pow_ne_zero 2 ha)
        exact hD (by simp [prop_fld_236, hj₁])
  · refine le_trans (Finset.card_le_card_of_injOn (fun v : F × F => v.1) ?_ ?_)
      (card_eq_zero_lem_40 (-j₂ * c ^ 2 + 2 * j₀ * a * c + j₁ * a ^ 2)
        (2 * j₀ * b * c + 2 * j₁ * a * b) (j₁ * b ^ 2 - k * c ^ 2) ?_)
    · intro v core_arithmetic_eq_lem_15176
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
      obtain ⟨hq, hl⟩ := core_arithmetic_eq_lem_15176
      linear_combination c ^ 2 * hq + (2 * j₀ * c * v.1 + j₁ * (a * v.1 + b + c * v.2)) * hl
    · intro v core_arithmetic_eq_lem_15176 w hw hvw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 hw
      have h1 : c * v.2 = c * w.2 := by
        rw [← core_arithmetic_eq_lem_15176.2, ← hw.2]; simp only at hvw; rw [hvw]
      exact Prod.ext hvw (mul_left_cancel₀ hc h1)
    · rintro ⟨hα, hβ, hγ⟩
      by_cases hb : b = 0
      · subst hb
        exact hk (by simpa [hc] using hγ)
      · have hl : j₀ * c + j₁ * a = 0 := by
          have : (2 * b) * (j₀ * c + j₁ * a) = 0 := by linear_combination hβ
          exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h2 hb)
        have : (j₀ ^ 2 + j₁ * j₂) * c ^ 2 = 0 := by
          linear_combination (-j₁) * hα + (j₀ * c + j₁ * a) * hl
        exact mul_ne_zero hD (pow_ne_zero 2 hc) this

private lemma combinatorics_graph_eq_of_matrix_lem_74 {F : Type*} [CommRing F] {g J : Matrix (Fin 2) (Fin 2) F}
    (h : g * J = J * g) :
    g 0 0 * J 0 0 + g 0 1 * J 1 0 = J 0 0 * g 0 0 + J 0 1 * g 1 0 ∧
      g 1 0 * J 0 0 + g 1 1 * J 1 0 = J 1 0 * g 0 0 + J 1 1 * g 1 0 := by
  have h_step_hyp_49946 := congrFun (congrFun h 0) 0
  have h_step_hyp_48100 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h_step_hyp_49946 h_step_hyp_48100
  exact ⟨h_step_hyp_49946, h_step_hyp_48100⟩

private lemma combinatorics_graph_eq_of_matrix_lem_140 {F : Type*} [CommRing F] {g J : Matrix (Fin 2) (Fin 2) F}
    (h : g * J = -(J * g)) :
    g 0 0 * J 0 0 + g 0 1 * J 1 0 = -(J 0 0 * g 0 0 + J 0 1 * g 1 0) ∧
      g 1 0 * J 0 0 + g 1 1 * J 1 0 = -(J 1 0 * g 0 0 + J 1 1 * g 1 0) := by
  have h_step_hyp_49946 := congrFun (congrFun h 0) 0
  have h_step_hyp_48100 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at h_step_hyp_49946 h_step_hyp_48100
  exact ⟨h_step_hyp_49946, h_step_hyp_48100⟩

theorem zmod_ne_zero_lem_72 : IsMatrixDetPrimeNeZeroPred := by
  intro p _ hp J matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 h_step_hyp_48100 a b c habc
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have h_step_hyp_13094 : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at matrix_linear_mem_lem_1702
    linear_combination matrix_linear_mem_lem_1702
  have hD : J 0 0 ^ 2 + J 0 1 * J 1 0 ≠ 0 := by
    intro h
    apply diff_det_eq_of_matrix_lem_6
    rw [Matrix.det_fin_two, h_step_hyp_13094]
    linear_combination -h
  have h_det_hyp_78 : ∀ g : SL(2, ZMod p), g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := fun g => by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  set line : SL(2, ZMod p) → Prop := fun g => a * g 0 0 + b = c * g 1 0 with h_step_hyp_45128
  have hA : (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = J * g.1 ∧ line g).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun g : SL(2, ZMod p) => (g 0 0, g 1 0)) ?_ ?_)
      (card_le_lem_676 h2 (J 0 0) (J 0 1) (J 1 0) (-J 1 0) a b c hD (neg_ne_zero.2 h_step_hyp_48100) habc)
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, h_step_hyp_45128] at hg ⊢
      obtain ⟨matrix_linear_eq_lem_8896, artin_galois_ne_zero_lem_828⟩ := combinatorics_graph_eq_of_matrix_lem_74 hg.1
      rw [h_step_hyp_13094] at artin_galois_ne_zero_lem_828
      refine ⟨?_, hg.2⟩
      linear_combination g 0 0 * artin_galois_ne_zero_lem_828 - g 1 0 * matrix_linear_eq_lem_8896 - J 1 0 * h_det_hyp_78 g
    · intro g hg g' hg' hgg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
      simp only [Prod.mk.injEq] at hgg
      obtain ⟨matrix_linear_eq_lem_8896, artin_galois_ne_zero_lem_828⟩ := combinatorics_graph_eq_of_matrix_lem_74 hg.1
      obtain ⟨h_eq_hyp_6120, h_eq_hyp_7898⟩ := combinatorics_graph_eq_of_matrix_lem_74 hg'.1
      have matrix_linear_le_lem_662 : g 0 1 = g' 0 1 := mul_right_cancel₀ h_step_hyp_48100 (by
        linear_combination matrix_linear_eq_lem_8896 - h_eq_hyp_6120 + J 0 1 * hgg.2)
      have h_step_hyp_10164 : g 1 1 = g' 1 1 := mul_right_cancel₀ h_step_hyp_48100 (by
        linear_combination artin_galois_ne_zero_lem_828 - h_eq_hyp_7898 + J 1 0 * hgg.1 + (J 1 1 - J 0 0) * hgg.2)
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j
      exacts [hgg.1, matrix_linear_le_lem_662, hgg.2, h_step_hyp_10164]
  have hB : (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = -(J * g.1) ∧ line g).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun g : SL(2, ZMod p) => (g 0 0, g 1 0)) ?_ ?_)
      (card_le_lem_676 h2 (J 0 0) (J 0 1) (J 1 0) (J 1 0) a b c hD h_step_hyp_48100 habc)
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, h_step_hyp_45128] at hg ⊢
      obtain ⟨matrix_linear_eq_lem_8896, artin_galois_ne_zero_lem_828⟩ := combinatorics_graph_eq_of_matrix_lem_140 hg.1
      rw [h_step_hyp_13094] at artin_galois_ne_zero_lem_828
      refine ⟨?_, hg.2⟩
      linear_combination J 1 0 * h_det_hyp_78 g - g 0 0 * artin_galois_ne_zero_lem_828 + g 1 0 * matrix_linear_eq_lem_8896
    · intro g hg g' hg' hgg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
      simp only [Prod.mk.injEq] at hgg
      obtain ⟨matrix_linear_eq_lem_8896, artin_galois_ne_zero_lem_828⟩ := combinatorics_graph_eq_of_matrix_lem_140 hg.1
      obtain ⟨h_eq_hyp_6120, h_eq_hyp_7898⟩ := combinatorics_graph_eq_of_matrix_lem_140 hg'.1
      have matrix_linear_le_lem_662 : g 0 1 = g' 0 1 := mul_right_cancel₀ h_step_hyp_48100 (by
        linear_combination matrix_linear_eq_lem_8896 - h_eq_hyp_6120 - 2 * J 0 0 * hgg.1 - J 0 1 * hgg.2)
      have h_step_hyp_10164 : g 1 1 = g' 1 1 := mul_right_cancel₀ h_step_hyp_48100 (by
        linear_combination artin_galois_ne_zero_lem_828 - h_eq_hyp_7898 - J 1 0 * hgg.1 - (J 1 1 + J 0 0) * hgg.2)
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j
      exacts [hgg.1, matrix_linear_le_lem_662, hgg.2, h_step_hyp_10164]
  calc ((matrixZmodMatrixDef_20 J).filter fun g => a * g 0 0 + b = c * g 1 0).card
      ≤ ((Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = J * g.1 ∧ line g) ∪
          (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = -(J * g.1) ∧ line g)).card := by
        apply Finset.card_le_card
        intro g hg
        simp only [matrixZmodMatrixDef_20, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, h_step_hyp_45128]
        tauto
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 4 := by omega

end Arithmetic2.Variants.MatrixLinearNs12
