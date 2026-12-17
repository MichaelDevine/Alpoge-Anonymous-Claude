module

public import Proofs.Matrix.MatrixDetCoprimeEq
public import Proofs.Matrix.MatrixLinearMapLogEq
public import Proofs.Matrix.MatrixDetPrimeLe
public import Proofs.Matrix.MatrixLogFinset5

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_10020 aux_sym_279 Matrix AuxStruct26.Sub
variable {A : aux_sym_279}

def aux_decl_114 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem det_lem_35 (v : Fin 3) : (aux_decl_114 v).det = 1 := by fin_cases v <;> simp [aux_decl_114]

theorem det_ne_zero_lem_28 (v : Fin 3) : (aux_sym_9362 ℚ (aux_decl_114 v)).det ≠ 0 := by
  rw [aux_sym_9362, ← Int.cast_det, det_lem_35]
  simp

theorem aux_le_lem_6746 (v : Fin 3) : aux_sym_109 (aux_decl_114 v) ≤ 1 :=
  Finset.sup_le fun ⟨i, j⟩ _ => by fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [aux_decl_114]

namespace AuxNs391
variable {a b c : ℕ} {E : aux_sym_10033.AuxStruct29 A.M 4} {R₀ R₁ : ℕ} {ν : AuxNs3 A} (h : AuxNs391 a b c E R₀ R₁ ν)
include h

theorem aux_eq_lem_14299 (v : Fin 3) : aux_sym_9362 ℚ (aux_decl_114 v) 0 = E.g v.castSucc 0 := by
  rw [congrFun h.aux_sym_6674 v.castSucc]
  ext i
  fin_cases v <;> fin_cases i <;> simp [aux_decl_114]

theorem aux_sym_6434 : Pairwise fun v w : Fin 3 => aux_sym_9362 ℚ (aux_decl_114 v) 0 0 * aux_sym_9362 ℚ (aux_decl_114 w) 0 1 ≠
    aux_sym_9362 ℚ (aux_decl_114 v) 0 1 * aux_sym_9362 ℚ (aux_decl_114 w) 0 0 := fun v w hvw => by
  simpa only [h.aux_eq_lem_14299] using E.aux_sym_6434 ((Fin.castSucc_injective 3).ne hvw)

def aux_sym_162 : AuxNs3693 A 3 :=
  ⟨⟨fun v => aux_sym_9362 ℚ (aux_decl_114 v), det_ne_zero_lem_28, h.aux_sym_6434, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩, aux_decl_114,
    fun _ => rfl, det_lem_35, fun _ => h.fin _, 1, aux_le_lem_6746⟩

theorem aux_eq_lem_12829 : h.aux_sym_162.aux_sym_5734 = 3 * R₀ := by simp [aux_sym_162, aux_sym_10033.AuxStruct29.aux_sym_5734]

theorem aux_le_lem_6304 (e : ℕ) (v : Fin 3) : h.aux_sym_162.aux_decl_973 e ≤ aux_sym_118 (aux_sym_9362 ℚ (aux_decl_114 v)) (E.z v.castSucc) R₀ e := iInf_le _ v

theorem aux_lem_23946 {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.aux_decl_973 e = h.aux_sym_162.aux_decl_973 e ⊓ (aux_sym_10033.aux_sym_640 (E.z 3) R₁).aux_sym_254 (aux_sym_9362 ℚ (aux_decl_174 (a : ℤ) c (2 * R₁) e)) := by
  rw [aux_eq_lem_2580 E h.aux_sym_162.toAuxStruct29 h.aux_eq_lem_14299 (fun _ => rfl) (fun v => by rw [h.range]; fin_cases v <;> rfl),
    aux_eq_lem_13681 he, ← eq_of_det_lem_14 (Nat.cast_ne_zero.2 h.aux_sym_5045) (E.det 3) (congrFun h.aux_sym_6674 3) h.aux_sym_8160 he, h.range]
  rfl

theorem aux_le_lem_115 : 2 * R₁ ≤ 2 * E.aux_sym_5734 := by rw [h.aux_sym_5734]; omega

theorem aux_sym_1139 : aux_sym_4418 (fromCols (aux_decl_174 (a : ℤ) c (2 * R₁) (2 * E.aux_sym_5734)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (aux_decl_764 (h.aux_sym_162.aux_decl_973 (2 * E.aux_sym_5734)) (aux_sym_10033.aux_sym_640 (E.z 3) R₁)) = ⊤ := by
  refine matrix_eq_of_card_lem _ ?_
  rw [← h.aux_lem_23946 h.aux_le_lem_115, sum_eq_lem_274 E le_rfl, sum_eq_lem_274 h.aux_sym_162.toAuxStruct29 (by rw [h.aux_eq_lem_12829, h.aux_sym_5734]; omega),
    aux_eq_lem_4318 h.aux_sym_8160, h.aux_eq_lem_12829, A.mass, h.aux_sym_5734]
  simp [aux_sym_162, Fin.sum_univ_four, Fin.sum_univ_three, h.range]
  ring

variable (d : AuxNs273 A)

include d in
theorem matrix_log_le_lem_4 :
    A.aux_sym_5421 a (E.z 3) (E.z 0) + A.aux_sym_5421 b (E.z 3) (E.z 1) + A.aux_sym_5421 c (E.z 3) (E.z 2) +
      (Real.log a * ((R₀ - (E.z 0).aux_sym_181) * (R₁ - (E.z 3).aux_sym_181) - aux_sym_7527 (E.z 3) R₁) +
        Real.log b * ((R₀ - (E.z 1).aux_sym_181) * (R₁ - (E.z 3).aux_sym_181) - aux_sym_7527 (E.z 3) R₁) +
        Real.log c * ((R₀ - (E.z 2).aux_sym_181) * (R₁ - (E.z 3).aux_sym_181) - aux_sym_7527 (E.z 3) R₁)) ≤
    ∑ ℓ ∈ aux_sym_5528 a ∪ aux_sym_5528 b ∪ aux_sym_5528 c, Real.log ℓ * A.aux_sym_9836 ℓ
      (fromCols (aux_decl_174 (a : ℤ) c (2 * R₁) (2 * E.aux_sym_5734)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (aux_decl_764 (h.aux_sym_162.aux_decl_973 (2 * E.aux_sym_5734)) (aux_sym_10033.aux_sym_640 (E.z 3) R₁)) := by
  have one := fun (v : Fin 3) {u : ℕ} (hu : u ≠ 0) (e : aux_decl_114 v 0 0 * a + aux_decl_114 v 0 1 * c = u) =>
    matrix_log_le_of_det_lem d (aux_lem_26930 h.aux_sym_162.toAuxStruct29 h.aux_sym_162.fin _) (h.fin v.castSucc) (h.fin 3) h.aux_sym_8160 (det_lem_35 v)
      (h.aux_le_lem_6304 _ v) h.aux_sym_1139 hu fun j i => e ▸ aux_lem_5642 h.aux_le_lem_115 _ _ j i
  have h₀ := one 0 h.aux_sym_10138 (by simp [aux_decl_114])
  have h₁ := one 1 h.aux_ne_zero_lem_1132 (by simp [aux_decl_114, ← h.add])
  have h₂ := one 2 h.aux_sym_5045 (by simp [aux_decl_114])
  rw [sum_eq_lem_567 h.aux_sym_8160 (R₀ - aux_sym_6440.aux_sym_181 _) 1 fun _ => by rw [one_mul, sub_right_comm]] at h₀ h₁ h₂
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨aux_lem_5133 h.aux_sym_10138 h.aux_sym_5045 h.coprime_lem_13,
    aux_lem_5133 h.aux_ne_zero_lem_1132 h.aux_sym_5045 h.coprime_lem_8⟩), Finset.sum_union (aux_lem_5133 h.aux_sym_10138 h.aux_ne_zero_lem_1132 h.aux_sym_1175)]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc] at h₀ h₁ h₂
  linarith

theorem aux_sym_277 {m : ℝ} (h_step_27921 : d.matrixLogDef_4 (auxDef_3996 (E.z 0) R₀) (matrixDef_321 (c / a) R₀) ≤
      (E.z 0).aux_sym_181 * Real.log (c / a) + m) :
    d.logSumDef_23 ν (h.aux_sym_162.aux_decl_973 (2 * E.aux_sym_5734)) - d.aux_sym_7532 ν (E.z 3) + A.aux_sym_5421 a (E.z 3) (E.z 0) + A.aux_sym_5421 b (E.z 3) (E.z 1) +
        A.aux_sym_5421 c (E.z 3) (E.z 2) + d.aux_sym_8246 (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.aux_sym_5734 + ∑ v, (E.z v).aux_sym_181) * (R₁ - (E.z 3).aux_sym_181) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.aux_sym_5734 + R₀)) + aux_sym_9945 (2 * E.aux_sym_5734 + 2 * R₁) + 2 * R₁ * (m + 3 * aux_sym_9945 (4 * R₀ + 3)) +
          3 * aux_sym_9945 ((2 * R₀ + 2) * (2 * R₁) + (2 * E.aux_sym_5734 + 2 * R₁))) ≤
      d.logSumDef_23 ν (E.aux_decl_973 (2 * E.aux_sym_5734)) := by
  have hΓ := aux_lem_26930 h.aux_sym_162.toAuxStruct29 h.aux_sym_162.fin (2 * E.aux_sym_5734)
  have hS : ∀ j : Fin (2 * R₁), A.AuxNs457 ((E.z 3).step (R₁ - j)) := fun _ => (h.fin 3).2 _
  have aux_sym_1139 := h.aux_sym_1139
  rw [aux_sym_4418, matrix_lem_51, matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78, aux_eq_lem_13681 h.aux_le_lem_115] at aux_sym_1139
  have first : h.aux_sym_162.aux_decl_973 (2 * E.aux_sym_5734) ≤ aux_decl_4 (E.z 0) R₀ (2 * E.aux_sym_5734) := by
    simpa [aux_decl_114, aux_eq_lem_13415] using h.aux_le_lem_6304 (2 * E.aux_sym_5734) 0
  obtain ⟨q, hq, real⟩ := log_sum_le_lem_9 d h.a_pos (h.add ▸ Nat.le_add_right a b) h.aux_le_lem_115 hΓ (h.fin 0) (h.int 0)
    (h.fin 3) first aux_sym_1139 h_step_27921
  have h_step_37270 := matrix_log_le_of_finset_lem_2 d _ ν hΓ (aux_lem_25029 hS) h.aux_sym_1139 (aux_sym_5528 a ∪ aux_sym_5528 b ∪ aux_sym_5528 c)
    (by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨h.aux_lem_25 ⟨b * c * (a + c), by ring⟩ h.aux_sym_10138, h.aux_lem_25 ⟨a * c * (a + c), by ring⟩ h.aux_ne_zero_lem_1132⟩,
        h.aux_lem_25 ⟨a * b * (a + c), by ring⟩ h.aux_sym_5045⟩) hq
  have star : d.logSumDef_23 ν (aux_sym_10033.aux_sym_640 (E.z 3) R₁) = -d.aux_sym_7532 ν (E.z 3) := by
    rw [d.finset_sum_eq_lem_72 ν (h.fin 3) h.aux_sym_8160, neg_neg, finset_sum_eq_lem_166 R₁ fun i => d.logSumDef_23 ν ((E.z 3).step i)]
    exact d.sum_eq_lem_880 ν hS
  have loc := h.matrix_log_le_lem_4 d
  rw [← aux_sym_10033.aux_sym_640, ← h.aux_lem_23946 h.aux_le_lem_115, star, aux_eq_lem_13681 h.aux_le_lem_115, Fintype.card_fin, Fintype.card_fin] at h_step_37270
  have ha : (0 : ℝ) < a := Nat.cast_pos.2 h.a_pos
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.aux_ne_zero_lem_1132)
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.aux_sym_5045)
  have low : Real.log b ≤ Real.log c := Real.log_le_log hb (by exact_mod_cast h.add ▸ Nat.le_add_left b a)
  have high : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero hb.ne']
    exact Real.log_le_log hc (by exact_mod_cast (by have := h.add; have := h.le; omega : c ≤ 2 * b))
  rw [Real.log_div hc.ne' ha.ne', sum_eq_lem_567 h.aux_sym_8160 (((2 * E.aux_sym_5734 : ℕ) : ℝ) * Real.log 2 +
    (((2 * E.aux_sym_5734 : ℕ) : ℝ) - 1) * Real.log c - (R₀ - (E.z 0).aux_sym_181) * (Real.log c - Real.log a)) (Real.log a)
    fun _ => by ring] at real
  obtain ⟨m₃, m₃'⟩ := abs_le.1 (aux_le_lem_5372 h.aux_sym_8160)
  obtain ⟨m₁, m₁'⟩ := abs_le.1 (aux_le_lem_5372 (h.int 1))
  simp only [Fin.castSucc_one] at m₁ m₁'
  have Υ : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have W : (R₀ - (E.z 1).aux_sym_181) * (R₁ - (E.z 3).aux_sym_181) - aux_sym_7527 (E.z 3) R₁ ≤ 2 * R₀ * (2 * R₁) := by
    have := mul_le_mul (show R₀ - (E.z 1).aux_sym_181 ≤ 2 * R₀ by linarith) (show R₁ - (E.z 3).aux_sym_181 ≤ 2 * R₁ by linarith)
      (by linarith) (by positivity)
    linarith [aux_le_lem_4317 (z := E.z 3) (R := R₁)]
  have e₁ := mul_le_mul_of_nonneg_left W (sub_nonneg.2 low)
  have e₂ := mul_le_mul_of_nonneg_right (show Real.log c - Real.log b ≤ Real.log 2 by linarith)
    (show (0 : ℝ) ≤ 2 * R₀ * (2 * R₁) by positivity)
  have e₃ := mul_le_mul_of_nonneg_left (show R₁ - (E.z 3).aux_sym_181 ≤ 2 * R₁ by linarith)
    (show (0 : ℝ) ≤ 2 * E.aux_sym_5734 * Real.log 2 by positivity)
  have e₄ := mul_le_mul_of_nonneg_left (aux_le_lem_2969 (z := E.z 3) (R := R₁)) Υ
  have e₅ := mul_le_mul_of_nonneg_left
    (show (R₁ - (E.z 3).aux_sym_181) * (R₁ - 1 - (E.z 3).aux_sym_181) ≤ 4 * R₁ ^ 2 by nlinarith) Υ
  have aux_sym_5734 : (E.aux_sym_5734 : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast h.aux_sym_5734
  rw [Fin.sum_univ_four]
  push_cast at real
  rw [aux_sym_5734] at real e₃ ⊢
  linarith

end AuxNs391
end AuxNs2728
end aux_sym_4249
