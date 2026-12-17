module

public import Proofs.Measure.MeasureMatrixEventually
public import Proofs.Polynomial.PolyMatrixDet16
public import Proofs.Prime.PrimeCoprimeLogEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_10020 aux_sym_279 Matrix
variable {A : aux_sym_279}

theorem aux_lem_32000 {k : ℕ} (E : aux_sym_10033.AuxStruct29 A.M k) (fin : ∀ v, A.AuxNs1526 (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (aux_sym_6674 : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : AuxNs3693 A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose x y h using prim
  let aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -y v, x v]
  have one : ∀ v, (aux_sym_9587 v).det = 1 := fun v => by
    rw [det_fin_two_of, ← h v]
    ring
  have first : ∀ v, aux_sym_9362 ℚ (aux_sym_9587 v) 0 = E.g v 0 := fun v => by
    rw [aux_sym_6674]
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨⟨fun v => aux_sym_9362 ℚ (aux_sym_9587 v), fun v => ?_, fun v w h => ?_, E.z, E.R, E.int⟩, aux_sym_9587, fun _ => rfl, one, fin,
    Finset.univ.sup fun v => aux_sym_109 (aux_sym_9587 v), fun v => Finset.le_sup (f := fun v => aux_sym_109 (aux_sym_9587 v))
      (Finset.mem_univ v)⟩, first, rfl, rfl, fun _ _ => rfl⟩
  · rw [aux_sym_9362, ← Int.cast_det, one]
    simp
  · simpa only [first] using E.aux_sym_6434 h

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
  simp [aux_sym_10033.AuxStruct29.aux_sym_5734, h.range, Fin.sum_univ_four]
  ring
theorem aux_sym_10138 : a ≠ 0 := by have := h.a_pos; omega
theorem aux_ne_zero_lem_1132 : b ≠ 0 := by have := h.a_pos; have := h.le; omega
theorem aux_sym_5045 : c ≠ 0 := by have := h.a_pos; have := h.add; omega
theorem coprime_lem_13 : Nat.Coprime a c := by rw [← h.add]; simpa using h.aux_sym_1175
theorem coprime_lem_8 : Nat.Coprime b c := by rw [← h.add]; simpa using h.aux_sym_1175.symm
theorem aux_sym_8160 : aux_sym_10033.AuxNs2652 (E.z 3) R₁ := by simpa [h.range] using E.int 3
theorem int (v : Fin 3) : aux_sym_10033.AuxNs2652 (E.z v.castSucc) R₀ := by
  have := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using this
theorem aux_lem_25 {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (h_step_22970 : u ≠ 0) : Disjoint (aux_sym_5528 u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ => h.off ℓ h₂ (((aux_iff_lem_533 h_step_22970).1 h₁).trans hu)

theorem aux_lem_24052 : E.aux_sym_10349 (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (c : ℚ) + a ≠ 0 := by have := h.a_pos; positivity
  rw [aux_sym_10033.AuxStruct29.aux_sym_378, congrFun h.aux_sym_6674 v]
  fin_cases v <;> simp [this]

theorem aux_sym_325 (d : AuxNs273 A) {C : ℝ} (hC : d.logFinsetSumDef_19 C) :
    d.logSumDef_23 ν (E.aux_decl_973 (2 * E.aux_sym_5734)) + Real.log c * ((E.aux_sym_5734 + ∑ v, (E.z v).aux_sym_181) * (R₁ - (E.z 3).aux_sym_181)) ≤
      -d.aux_sym_7532 ν (E.aux_sym_347 (1, -1)) + Real.log c * aux_sym_2804 (E.z 3).aux_sym_2728 * aux_sym_2804 (E.aux_sym_347 (1, -1)).aux_sym_2728 +
        Real.log 2 * (R₁ * E.aux_sym_5734) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.aux_sym_5734) := by
  obtain ⟨E', hg, hz, hR, hu⟩ := aux_lem_32000 E h.fin ![(1, 0), (-1, 1), (0, 1), (c, -a)]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.coprime_lem_13.symm).neg_right])
    (fun v => by rw [congrFun h.aux_sym_6674 v]; fin_cases v <;> simp)
  have pt : aux_sym_154 (1, -1) = (1, -1) := by simp [aux_sym_154]
  have hac : a + c ≠ 0 := by have := h.a_pos; omega
  obtain ⟨off, fib⟩ := aux_eq_lem_2577 hg hz hR h.aux_lem_24052
  have aux_sym_5734 : E'.aux_sym_5734 = E.aux_sym_5734 := by rw [aux_sym_10033.AuxStruct29.aux_sym_5734, hR]; rfl
  have u₃ : E'.u 3 (1, -1) = (a + c : ℕ) := by simp [hu, add_comm]
  have star := (hC E' (1, -1) ν (fun v => if v = 3 then aux_sym_5528 (a + c) else ∅) isCoprime_one_left (pt ▸ off)
    (fun v w hvw => by by_cases aux_sym_6589 : v = 3 <;> simp [aux_sym_6589, show v = 3 → w ≠ 3 from fun e e' => hvw (e.trans e'.symm)])
    (fun v => by
      split_ifs
      exacts [h.aux_lem_25 (dvd_mul_left _ _) hac, Finset.disjoint_empty_left _])).1
  have ln : logFinsetSumDef_25 (aux_sym_5528 (a + c)) (a + c : ℕ) = Real.log (a + c : ℕ) := by
    simp only [logFinsetSumDef_25, ← log_sum_eq_lem_43 hac, mul_comm]
  have h_step_36196 : ∀ u, logFinsetSumDef_25 ∅ u = 0 := fun _ => Finset.sum_empty
  have ht₀ : ht (1, -1) = 0 := by simp [ht]
  simp only [pt, fib, aux_sym_5734, aux_eq_lem_16205 hg hz hR, hz, hR, h.range, Fin.sum_univ_four, Fin.reduceEq, reduceIte, u₃, ln,
    h_step_36196, ht₀, ← aux_lem_23968 hac, Finset.sum_empty, mul_zero, zero_mul, zero_add, add_zero] at star
  have hp : ((1, -1) : ℚ × ℚ) ≠ 0 := h.aux_lem_24052.1
  have aux_sym_5829 : aux_sym_10033.AuxNs2652 (E.aux_sym_347 (1, -1)) E.aux_sym_5734 := E.aux_eq_lem_13012 h.aux_lem_24052 ▸ E.aux_lem_3719 hp
  have mean : (E.aux_sym_347 (1, -1)).aux_sym_181 = ∑ v, (E.z v).aux_sym_181 := E.aux_eq_lem_13012 h.aux_lem_24052 ▸ E.sum_eq_lem_765 hp
  have aux_sym_5421 := (abs_le.1 (log_le_lem_790 (Int.natCast_ne_zero.2 hac) (E.aux_sym_347 (1, -1)) (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at aux_sym_5421
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.aux_sym_5045)
  have low : Real.log c ≤ Real.log (a + c : ℕ) := Real.log_le_log hc (by exact_mod_cast Nat.le_add_left c a)
  have high : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hac) ?_
    exact_mod_cast (by have := h.add; omega : a + c ≤ 2 * c)
  have n₀ := mul_nonneg (aux_sym_6881 (E.z 3).aux_sym_2728) (aux_sym_6881 (E.aux_sym_347 (1, -1)).aux_sym_2728)
  have n₁ := mul_le_mul (aux_le_lem_2853 h.aux_sym_8160) (aux_le_lem_2853 aux_sym_5829) (aux_sym_6881 _) R₁.cast_nonneg
  have m₀ : 0 ≤ (E.aux_sym_5734 + (E.aux_sym_347 (1, -1)).aux_sym_181) * (R₁ - (E.z 3).aux_sym_181) :=
    mul_nonneg (by linarith [(abs_le.1 (aux_le_lem_5372 aux_sym_5829)).1]) (by linarith [(abs_le.1 (aux_le_lem_5372 h.aux_sym_8160)).2])
  have h₁ := mul_le_mul_of_nonneg_right low m₀
  have h₂ := mul_le_mul_of_nonneg_right high n₀
  have h₃ := mul_le_mul_of_nonneg_left n₁ (Real.log_nonneg one_le_two)
  rw [← mean]
  simp only [cons_val] at star
  rw [aux_sym_5734] at star
  linarith

end AuxNs391
end AuxNs2728
end aux_sym_4249
