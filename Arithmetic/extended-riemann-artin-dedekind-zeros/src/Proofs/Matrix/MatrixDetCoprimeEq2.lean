module

public import Proofs.Measure.MeasureMatrixEventually3
public import Proofs.Polynomial.PolyMatrixDet49
public import Proofs.Prime.PrimeCoprimeLogEq5

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_10020 aux_sym_279 Matrix
variable {A : aux_sym_279}

theorem aux_lem_32000 {k : ℕ} (E : aux_sym_10033.AuxStruct29 A.M k) (fin : ∀ v, A.AuxNs1526 (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (aux_sym_6674 : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : AuxNs3693 A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose s t hst using prim
  let aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -t v, s v]
  have one : ∀ v, (aux_sym_9587 v).det = 1 := fun v => by
    rw [Matrix.det_fin_two_of]; linear_combination hst v
  have row : ∀ v j, aux_sym_9362 ℚ (aux_sym_9587 v) 0 j = E.g v 0 j := fun v j => by
    rw [aux_sym_6674 v]; fin_cases j <;> rfl
  have aux_sym_6395 : ∀ v, (aux_sym_9362 ℚ (aux_sym_9587 v)).det ≠ 0 := fun v => by
    rw [aux_sym_9362, ← Int.cast_det, one]; simp
  refine ⟨⟨⟨fun v => aux_sym_9362 ℚ (aux_sym_9587 v), aux_sym_6395, fun v w hvw => by simpa only [row] using E.aux_sym_6434 hvw,
    E.z, E.R, E.int⟩, aux_sym_9587, fun _ => rfl, one, fin, _, fun v =>
      Finset.le_sup (f := fun v => aux_sym_109 (aux_sym_9587 v)) (Finset.mem_univ v)⟩,
    fun v => funext (row v), rfl, rfl, fun v p => by simp [AuxNs3693.u, aux_sym_9587]⟩

structure AuxNs391 (a b c : ℕ) (E : aux_sym_10033.AuxStruct29 A.M 4) (R₀ R₁ : ℕ) (ν : AuxNs3 A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  aux_sym_1175 : Nat.Coprime a b
  aux_sym_7542 : 1 ≤ R₀
  aux_sym_5161 : 1 ≤ R₁
  fin : ∀ v, A.AuxNs1526 (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  aux_sym_6674 : (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace AuxNs391
variable {a b c : ℕ} {E : aux_sym_10033.AuxStruct29 A.M 4} {R₀ R₁ : ℕ} {ν : AuxNs3 A} (h : AuxNs391 a b c E R₀ R₁ ν)
include h

theorem aux_sym_5734 : E.aux_sym_5734 = 3 * R₀ + R₁ := by
  simp [aux_sym_10033.AuxStruct29.aux_sym_5734, h.range, Fin.sum_univ_four]; omega

theorem aux_sym_10138 : a ≠ 0 := by have := h.a_pos; omega

theorem aux_ne_zero_lem_1132 : b ≠ 0 := by have := h.a_pos; have := h.le; omega

theorem aux_sym_5045 : c ≠ 0 := by have := h.a_pos; have := h.add; omega

theorem coprime_lem_13 : Nat.Coprime a c := by
  rw [← h.add, Nat.coprime_self_add_right]; exact h.aux_sym_1175

theorem coprime_lem_8 : Nat.Coprime b c := by
  rw [← h.add, Nat.coprime_add_self_right]; exact h.aux_sym_1175.symm

theorem aux_sym_8160 : aux_sym_10033.AuxNs2652 (E.z 3) R₁ := by simpa [h.range] using E.int 3

theorem int (v : Fin 3) : aux_sym_10033.AuxNs2652 (E.z v.castSucc) R₀ := by
  have aux_sym_6589 := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using aux_sym_6589

theorem aux_lem_25 {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (h_step_22970 : u ≠ 0) :
    Disjoint (aux_sym_5528 u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ hℓ hν => h.off ℓ hν (((aux_iff_lem_533 h_step_22970).1 hℓ).trans hu)

theorem aux_lem_24052 : E.aux_sym_10349 (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have hc : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.aux_sym_5045
  rw [aux_sym_10033.AuxStruct29.aux_sym_378, congrFun h.aux_sym_6674 v]
  fin_cases v <;> simp; linarith

theorem aux_sym_325 (d : AuxNs273 A) {C : ℝ} (hC : d.logFinsetSumDef_19 C) :
    d.logSumDef_23 ν (E.aux_decl_973 (2 * E.aux_sym_5734)) +
        Real.log c * ((E.aux_sym_5734 + ∑ v, (E.z v).aux_sym_181) * (R₁ - (E.z 3).aux_sym_181)) ≤
      -d.aux_sym_7532 ν (E.aux_sym_347 (1, -1)) + Real.log c * aux_sym_2804 (E.z 3).aux_sym_2728 * aux_sym_2804 (E.aux_sym_347 (1, -1)).aux_sym_2728 +
        Real.log 2 * (R₁ * E.aux_sym_5734) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.aux_sym_5734) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.aux_sym_5045
  have hu0 : a + c ≠ 0 := by have := h.aux_sym_5045; omega
  obtain ⟨E', hg, hz, hR, hu⟩ :=
    aux_lem_32000 E h.fin ![(1, 0), (-1, 1), (0, 1), ((c : ℤ), -(a : ℤ))]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.coprime_lem_13.symm).neg_right])
    (fun v => by rw [congrFun h.aux_sym_6674 v]; fin_cases v <;> simp)
  have hoff := h.aux_lem_24052
  obtain ⟨h_step_18213, h_step_23817⟩ := aux_eq_lem_2577 (D' := E'.toAuxStruct29) hg hz hR hoff
  have h_step_39894 := aux_eq_lem_16205 (D' := E'.toAuxStruct29) hg hz hR (2 * E.aux_sym_5734)
  have h_step_10213 : E'.aux_sym_5734 = E.aux_sym_5734 := by simp only [aux_sym_10033.AuxStruct29.aux_sym_5734, hR]
  have hq : aux_sym_154 (1, -1) = (1, -1) := by simp [aux_sym_154]
  have h_step_43670 : ht ((1 : ℤ), (-1 : ℤ)) = 0 := by simp [ht]
  let P : Fin 4 → Finset Nat.Primes := ![∅, ∅, ∅, aux_sym_5528 (a + c)]
  have h_step_16059 : Pairwise fun v w => Disjoint (P v) (P w) := by
    intro v w hvw
    fin_cases v <;> fin_cases w <;> simp [P] at hvw ⊢
  have hdisj : ∀ v, Disjoint (P v) ν.supp := by
    intro v
    fin_cases v <;> first
      | exact Finset.disjoint_empty_left _
      | exact h.aux_lem_25 (dvd_mul_left _ _) hu0
  have key := (hC E' (1, -1) ν P isCoprime_one_left (by rw [hq]; exact h_step_18213) h_step_16059 hdisj).1
  rw [hq, h_step_23817, h_step_10213, h_step_39894, hz, hR, h_step_43670, zero_mul, add_zero] at key
  set y := E.aux_sym_347 ((1 : ℚ), (-1 : ℚ)) with hy
  have hu3 : E'.u 3 (1, -1) = ((a + c : ℕ) : ℤ) := by rw [hu]; simp; omega
  have h_step_49090 : E.R 3 = R₁ := by rw [h.range]; rfl
  have h_step_10028 : ∀ u, logFinsetSumDef_25 ∅ u = 0 := fun _ => Finset.sum_empty
  have h_step_29710 : logFinsetSumDef_25 (aux_sym_5528 (a + c)) ((a + c : ℕ) : ℤ) = Real.log (a + c : ℕ) := by
    simp only [logFinsetSumDef_25, ← log_sum_eq_lem_43 hu0, mul_comm]
  simp only [Fin.sum_univ_four, P, Matrix.cons_val, hu3, h_step_29710, h_step_49090, h_step_10028, Finset.sum_empty,
    mul_zero, zero_add, ← aux_lem_23968 hu0] at key
  have h_step_6147 : aux_sym_10033.AuxNs2652 y E.aux_sym_5734 := by rw [hy, ← E.aux_eq_lem_13012 hoff]; exact E.aux_lem_3719 hoff.1
  have h_step_18626 : y.aux_sym_181 = ∑ v, (E.z v).aux_sym_181 := by
    rw [hy, ← E.aux_eq_lem_13012 hoff]; exact E.sum_eq_lem_765 hoff.1
  have hP : 0 ≤ ((E.aux_sym_5734 : ℝ) + y.aux_sym_181) * ((R₁ : ℝ) - (E.z 3).aux_sym_181) :=
    mul_nonneg (by linarith [(abs_le.1 (aux_le_lem_5372 h_step_6147)).1])
      (by linarith [(abs_le.1 (aux_le_lem_5372 h.aux_sym_8160)).2])
  have hG := (abs_le.1 (log_le_lem_790 (Int.natCast_ne_zero.2 hu0) y (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at hG
  have hN : 0 ≤ aux_sym_2804 (E.z 3).aux_sym_2728 * aux_sym_2804 y.aux_sym_2728 := mul_nonneg (aux_sym_6881 _) (aux_sym_6881 _)
  have aux_sym_9303 : Real.log c ≤ Real.log (a + c : ℕ) :=
    Real.log_le_log hc (by exact_mod_cast (show c ≤ a + c by omega))
  have hL2 : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by positivity) ?_
    have := h.le; have := h.add
    exact_mod_cast (show a + c ≤ 2 * c by omega)
  rw [← h_step_18626]
  linarith [mul_le_mul_of_nonneg_right aux_sym_9303 hP, mul_le_mul_of_nonneg_right hL2 hN,
    mul_le_mul_of_nonneg_left (mul_le_mul (aux_le_lem_2853 h.aux_sym_8160) (aux_le_lem_2853 h_step_6147) (aux_sym_6881 _)
      (Nat.cast_nonneg _)) (Real.log_nonneg one_le_two)]

end AuxNs391
end AuxNs2728
end aux_sym_4249
