module

public import Proofs.Matrix.MatrixDetCoprimeEq2
public import Proofs.Matrix.MatrixSubmoduleLogEq2
public import Proofs.Matrix.MatrixDetFilterLe2
public import Proofs.Matrix.MatrixLogFinset10

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_10020 aux_sym_279 Matrix AuxStruct26.Sub
variable {A : aux_sym_279}

def aux_decl_114 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem det_lem_35 (v : Fin 3) : (aux_decl_114 v).det = 1 := by
  fin_cases v <;> simp [aux_decl_114, Matrix.det_fin_two]
theorem det_ne_zero_lem_28 (v : Fin 3) : (aux_sym_9362 ℚ (aux_decl_114 v)).det ≠ 0 := by
  rw [aux_sym_9362, ← Int.cast_det, det_lem_35]
  simp
theorem aux_le_lem_6746 (v : Fin 3) : aux_sym_109 (aux_decl_114 v) ≤ 1 := by
  fin_cases v <;> decide
namespace AuxNs391
variable {a b c : ℕ} {E : aux_sym_10033.AuxStruct29 A.M 4} {R₀ R₁ : ℕ} {ν : AuxNs3 A} (h : AuxNs391 a b c E R₀ R₁ ν)
include h

theorem aux_eq_lem_14299 (v : Fin 3) : aux_sym_9362 ℚ (aux_decl_114 v) 0 = E.g v.castSucc 0 := by
  rw [show E.g v.castSucc 0 = _ from congrFun h.aux_sym_6674 v.castSucc]
  fin_cases v <;> ext i <;> fin_cases i <;> simp [aux_decl_114]
theorem aux_sym_6434 : Pairwise fun v w : Fin 3 => aux_sym_9362 ℚ (aux_decl_114 v) 0 0 * aux_sym_9362 ℚ (aux_decl_114 w) 0 1 ≠
    aux_sym_9362 ℚ (aux_decl_114 v) 0 1 * aux_sym_9362 ℚ (aux_decl_114 w) 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [aux_decl_114] at hvw ⊢
def aux_sym_162 : AuxNs3693 A 3 :=
  ⟨⟨fun v => aux_sym_9362 ℚ (aux_decl_114 v), det_ne_zero_lem_28, h.aux_sym_6434, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩,
    aux_decl_114, fun _ => rfl, det_lem_35, fun _ => h.fin _, 1, aux_le_lem_6746⟩

theorem aux_eq_lem_12829 : h.aux_sym_162.aux_sym_5734 = 3 * R₀ := by
  simp [aux_sym_162, aux_sym_10033.AuxStruct29.aux_sym_5734]
theorem aux_le_lem_6304 (e : ℕ) (v : Fin 3) :
    h.aux_sym_162.aux_decl_973 e ≤ aux_sym_118 (aux_sym_9362 ℚ (aux_decl_114 v)) (E.z v.castSucc) R₀ e :=
  iInf_le _ v
theorem aux_lem_23946 {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.aux_decl_973 e =
      h.aux_sym_162.aux_decl_973 e ⊓ (aux_sym_10033.aux_sym_640 (E.z 3) R₁).aux_sym_254 (aux_sym_9362 ℚ (aux_decl_174 (a : ℤ) c (2 * R₁) e)) := by
  have hR : E.R (Fin.last 3) = R₁ := by rw [h.range]; rfl
  rw [aux_eq_lem_2580 E h.aux_sym_162.toAuxStruct29 h.aux_eq_lem_14299 (fun _ => rfl)
      (fun v => by fin_cases v <;> simp [aux_sym_162, h.range]) e, aux_eq_lem_13681 he, hR,
    eq_of_det_lem_14 (Nat.cast_ne_zero.2 h.aux_sym_5045) (E.det _) (congrFun h.aux_sym_6674 (Fin.last 3))
      (hR ▸ h.aux_sym_8160) he]
  rfl
theorem aux_le_lem_115 : 2 * R₁ ≤ 2 * E.aux_sym_5734 := by
  rw [h.aux_sym_5734]
  omega
theorem aux_sym_1139 :
    aux_sym_4418 (fromCols (aux_decl_174 (a : ℤ) c (2 * R₁) (2 * E.aux_sym_5734))
      (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (aux_decl_764 (h.aux_sym_162.aux_decl_973 (2 * E.aux_sym_5734)) (aux_sym_10033.aux_sym_640 (E.z 3) R₁)) = ⊤ := by
  refine matrix_eq_of_card_lem _ ?_
  rw [← h.aux_lem_23946 h.aux_le_lem_115, sum_eq_lem_274 _ le_rfl, sum_eq_lem_274 _ (by rw [h.aux_eq_lem_12829, h.aux_sym_5734]; omega),
    aux_eq_lem_4318 h.aux_sym_8160, h.aux_eq_lem_12829]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, aux_sym_162, h.range, h.aux_sym_5734, A.mass]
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
  have key (v : Fin 3) (u : ℕ) (hu : u ≠ 0) (aux_sym_6589 : aux_decl_114 v 0 0 * a + aux_decl_114 v 0 1 * c = (u : ℤ)) := by
    have := matrix_log_le_of_det_lem d (aux_lem_26930 _ h.aux_sym_162.fin _) (h.fin _) (h.fin 3) h.aux_sym_8160 (det_lem_35 v)
      (h.aux_le_lem_6304 _ v) h.aux_sym_1139 hu fun j i => by rw [← aux_sym_6589]; exact aux_lem_5642 h.aux_le_lem_115 _ _ j i
    rwa [sum_eq_lem_567 h.aux_sym_8160 (R₀ - (E.z v.castSucc).aux_sym_181) 1
      (f := fun j => (R₀ : ℝ) - j - (E.z v.castSucc).aux_sym_181) fun j => by ring, one_mul] at this
  have ha := key 0 a h.aux_sym_10138 (by simp [aux_decl_114])
  have hb := key 1 b h.aux_ne_zero_lem_1132 (by simp [aux_decl_114]; have := h.add; omega)
  have hc := key 2 c h.aux_sym_5045 (by simp [aux_decl_114])
  simp only [Fin.reduceCastSucc] at ha hb hc
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨aux_lem_5133 h.aux_sym_10138 h.aux_sym_5045 h.coprime_lem_13,
    aux_lem_5133 h.aux_ne_zero_lem_1132 h.aux_sym_5045 h.coprime_lem_8⟩),
    Finset.sum_union (aux_lem_5133 h.aux_sym_10138 h.aux_ne_zero_lem_1132 h.aux_sym_1175)]
  linarith
theorem aux_sym_277 {m : ℝ} (h_step_27921 : d.matrixLogDef_4 (auxDef_3996 (E.z 0) R₀) (matrixDef_321 (c / a) R₀) ≤
      (E.z 0).aux_sym_181 * Real.log (c / a) + m) :
    d.logSumDef_23 ν (h.aux_sym_162.aux_decl_973 (2 * E.aux_sym_5734)) - d.aux_sym_7532 ν (E.z 3) + A.aux_sym_5421 a (E.z 3) (E.z 0) +
        A.aux_sym_5421 b (E.z 3) (E.z 1) + A.aux_sym_5421 c (E.z 3) (E.z 2) + d.aux_sym_8246 (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.aux_sym_5734 + ∑ v, (E.z v).aux_sym_181) * (R₁ - (E.z 3).aux_sym_181) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.aux_sym_5734 + R₀)) + aux_sym_9945 (2 * E.aux_sym_5734 + 2 * R₁) +
          2 * R₁ * (m + 3 * aux_sym_9945 (4 * R₀ + 3)) +
          3 * aux_sym_9945 ((2 * R₀ + 2) * (2 * R₁) + (2 * E.aux_sym_5734 + 2 * R₁))) ≤
      d.logSumDef_23 ν (E.aux_decl_973 (2 * E.aux_sym_5734)) := by
  have hΓ := aux_lem_26930 _ h.aux_sym_162.fin (2 * E.aux_sym_5734)
  have hS : A.AuxNs457 (aux_sym_10033.aux_sym_640 (E.z 3) R₁) := aux_lem_25029 fun j => (h.fin 3).2 _
  have hs := Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨h.aux_lem_25 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) c) _) h.aux_sym_10138,
      h.aux_lem_25 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) c) _) h.aux_ne_zero_lem_1132⟩,
      h.aux_lem_25 (dvd_mul_of_dvd_left (dvd_mul_left c _) _) h.aux_sym_5045⟩
  have aux_sym_7842 := h.aux_le_lem_6304 (2 * E.aux_sym_5734) 0
  rw [show aux_sym_9362 ℚ (aux_decl_114 0) = 1 by simp [aux_decl_114], aux_eq_lem_13415] at aux_sym_7842
  have top := h.aux_sym_1139
  rw [aux_sym_4418, matrix_lem_51, matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78, aux_eq_lem_13681 h.aux_le_lem_115] at top
  obtain ⟨q, hq, aux_sym_6589⟩ := log_sum_le_lem_9 d h.a_pos (by have := h.add; omega) h.aux_le_lem_115 hΓ (h.fin 0) (h.int 0)
    (h.fin 3) aux_sym_7842 top h_step_27921
  have h_step_37270 := matrix_log_le_of_finset_lem_2 d _ ν hΓ hS h.aux_sym_1139 _ hs hq
  rw [← h.aux_lem_23946 h.aux_le_lem_115, aux_eq_lem_13681 h.aux_le_lem_115] at h_step_37270
  have h_step_52804 : d.logSumDef_23 ν (aux_sym_10033.aux_sym_640 (E.z 3) R₁) = -d.aux_sym_7532 ν (E.z 3) := by
    rw [aux_sym_10033.aux_sym_640, d.sum_eq_lem_880 ν fun j => (h.fin 3).2 _, d.finset_sum_eq_lem_72 ν (h.fin 3) h.aux_sym_8160, neg_neg,
      finset_sum_eq_lem_166 R₁ fun x => d.logSumDef_23 ν ((E.z 3).step x)]
  have loc := h.matrix_log_le_lem_4 d
  have aux_sym_989 : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero h.aux_ne_zero_lem_1132
  have hc0 : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.aux_sym_5045
  rw [Real.log_div hc0.ne' (Nat.cast_ne_zero.2 h.aux_sym_10138)] at aux_sym_6589
  have hsum : ∑ j, auxDef_3518 (E.z 3) R₁ j * ((2 * E.aux_sym_5734 : ℕ) * Real.log 2 +
      ((2 * E.aux_sym_5734 : ℕ) - 1 - j) * Real.log c -
        (R₀ - j - (E.z 0).aux_sym_181) * (Real.log c - Real.log a)) = _ :=
    sum_eq_lem_567 h.aux_sym_8160 ((2 * E.aux_sym_5734 : ℕ) * Real.log 2 + ((2 * E.aux_sym_5734 : ℕ) - 1) * Real.log c -
      (R₀ - (E.z 0).aux_sym_181) * (Real.log c - Real.log a)) (Real.log a) fun j => by ring
  rw [hsum] at aux_sym_6589
  have h_step_11296 : Real.log b ≤ Real.log c :=
    Real.log_le_log aux_sym_989 (Nat.cast_le.2 (by have := h.add; omega))
  have h_step_9698 : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero aux_sym_989.ne']
    exact Real.log_le_log hc0
      (by exact_mod_cast (by have := h.le; have := h.add; omega : c ≤ 2 * b))
  have L2 := Real.log_nonneg one_le_two
  have aux_sym_7579 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  have aux_sym_6736 : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
  have aux_sym_9593 := Real.log_natCast_nonneg c
  have μ1 := abs_le.1 (aux_le_lem_5372 (h.int 1) : |(E.z 1).aux_sym_181| ≤ R₀)
  have h_step_31155 := abs_le.1 (aux_le_lem_5372 h.aux_sym_8160)
  have M0 := aux_le_lem_4317 (z := E.z 3) (R := R₁)
  have aux_sym_1090 := aux_le_lem_2969 (z := E.z 3) (R := R₁)
  have aux_sym_1531 := sub_nonneg.2 h_step_31155.2
  have D1 : (R₁ : ℝ) - (E.z 3).aux_sym_181 ≤ 2 * R₁ := by linarith
  have aux_sym_2679 := sub_nonneg.2 μ1.2
  have aux_sym_5369 := mul_le_mul_of_nonneg_right (by linarith : Real.log c - Real.log 2 ≤ Real.log b)
    (mul_nonneg aux_sym_2679 aux_sym_1531)
  have aux_sym_4354 := mul_le_mul_of_nonneg_right h_step_11296 M0
  have aux_sym_10335 := mul_le_mul_of_nonneg_left aux_sym_1090 aux_sym_9593
  have aux_sym_4995 :=
    mul_le_mul_of_nonneg_left (by nlinarith : ((R₁ : ℝ) - (E.z 3).aux_sym_181) ^ 2 ≤ 4 * R₁ ^ 2) aux_sym_9593
  have aux_sym_3149 := mul_nonneg aux_sym_9593 aux_sym_1531
  have aux_sym_6763 := mul_le_mul_of_nonneg_left (mul_le_mul D1
    (by linarith : 7 * (R₀ : ℝ) + 2 * R₁ - (E.z 1).aux_sym_181 ≤ 8 * R₀ + 2 * R₁) (by linarith)
    (by positivity)) L2
  push_cast [h.aux_sym_5734, Fintype.card_fin, Fin.sum_univ_four] at aux_sym_6589 h_step_37270 ⊢
  linarith
end AuxNs391
end AuxNs2728
end aux_sym_4249
