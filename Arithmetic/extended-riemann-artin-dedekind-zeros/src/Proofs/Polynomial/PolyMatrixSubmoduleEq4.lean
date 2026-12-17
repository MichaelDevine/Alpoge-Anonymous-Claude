module
public import Proofs.Polynomial.PolyMatrix4
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Measure.MeasureIntegrableIntegralEq46
public import Proofs.Matrix.MatrixSubmoduleFinsetEq4
public import Proofs.Measure.MeasureFilterDist26
public import Proofs.Measure.MeasureFilterEnnrealLe7

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_12013 {z : M.F} {aux_sym_7579 : ℕ} (hz : AuxNs2652 z aux_sym_7579) {a : ℝ} (ha : (aux_sym_7579 : ℝ) + 1 ≤ a) :
    z.step a = ⊥ := by
  have h := z.anti ha
  rw [hz.2.2] at h
  exact le_bot_iff.1 h

theorem aux_eq_lem_15121 {z : M.F} {aux_sym_7579 : ℕ} (hz : AuxNs2652 z aux_sym_7579) {a : ℝ} (ha : a ≤ -(aux_sym_7579 : ℝ)) :
    z.step a = ⊤ := by
  have h := z.anti ha
  rw [hz.2.1] at h
  exact top_le_iff.1 h

theorem aux_eq_lem_730 (z : M.F) (aux_sym_7579 q : ℕ) (a : ℝ) :
    (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step a = aux_sym_3244 fun i : Fin q => z.step (a - (i : ℕ) - aux_sym_7579) := by
  rw [aux_eq_lem_14953]
  congr 1

theorem poly_le_lem_39 (k e q : ℕ) (y : Fin e → M.W) (i : Fin q) :
    aux_sym_47 M.W (polyMatrixCoeffDef_3 ((X : K[X]) ^ k) e q) y i =
      if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k < e then y ⟨(i : ℕ) - k, h.2⟩ else 0 := by
  rw [aux_sym_9294]
  simp only [polyMatrixCoeffDef_3, ← pow_add, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - k, h.2⟩]
    · rw [if_pos (by simp only; omega), one_smul]
    · intro j _ hj
      rw [if_neg, zero_smul]
      intro hij
      apply hj
      ext
      simp only
      omega
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg, zero_smul]
    intro hij
    exact h ⟨by omega, by have := j.isLt; omega⟩

theorem aux_eq_zero_lem_1195 {S : M.Sub Unit} (hS : S = ⊥) {w : M.W} (hw : (fun _ : Unit => w) ∈ S.1) :
    w = 0 := by
  subst hS
  exact congrFun (AuxStruct26.Sub.aux_sym_334.1 hw) ()

theorem aux_eq_lem_381 {z : M.F} {aux_sym_7579 : ℕ} (hz : AuxNs2652 z aux_sym_7579) {q c : ℕ} (hc : 2 * aux_sym_7579 ≤ c) (h_step_9736 : c ≤ q) :
    (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step (c : ℝ) = polyDef_51 q aux_sym_7579 (c - 2 * aux_sym_7579) (aux_sym_640 z aux_sym_7579) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 * aux_sym_7579 := ⟨c - 2 * aux_sym_7579, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold polyDef_51 aux_sym_640
  rw [aux_eq_lem_730, aux_eq_lem_14953]
  apply AuxStruct26.Sub.aux_eq_lem_16641
  intro x
  rw [aux_sym_10033.aux_iff_lem_857, AuxStruct26.Sub.aux_iff_lem_4]
  constructor
  · intro hx
    refine ⟨aux_sym_47 M.W (polyMatrixCoeffDef_3 ((X : K[X]) ^ k) (2 * aux_sym_7579) q)
      (fun j => if h : k + (j : ℕ) < q then x ⟨k + j, h⟩ else 0), ?_,
      fun i => if k + 2 * aux_sym_7579 ≤ (i : ℕ) then x i else 0, ?_, ?_⟩
    · refine Submodule.mem_map_of_mem ((aux_sym_10033.aux_iff_lem_857 _ _).2 fun j => ?_)
      have h : k + (j : ℕ) < q := by have := j.isLt; omega
      have hj := hx ⟨k + j, h⟩
      have e : ((k + 2 * aux_sym_7579 : ℕ) : ℝ) - (((⟨k + j, h⟩ : Fin q) : ℕ) : ℝ) - aux_sym_7579 = aux_sym_7579 - ((j : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e] at hj
      simpa only [dif_pos h] using hj
    · rw [aux_sym_10033.aux_iff_lem_857]
      intro i
      by_cases hi : k + 2 * aux_sym_7579 ≤ (i : ℕ)
      · have hle : ((k + 2 * aux_sym_7579 : ℕ) : ℝ) - ((i : ℕ) : ℝ) ≤ 0 := by
          have : ((k + 2 * aux_sym_7579 : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
          linarith
        rw [aux_sym_6440.aux_sym_8603, if_pos hle]
        exact AuxStruct26.Sub.aux_lem_554 _
      · simp only [if_neg hi]
        exact Submodule.zero_mem _
    · funext i
      rw [Pi.add_apply, poly_le_lem_39]
      by_cases hi : k + 2 * aux_sym_7579 ≤ (i : ℕ)
      · rw [dif_neg (by omega), if_pos hi, zero_add]
      · rw [if_neg hi, add_zero]
        by_cases hk : k ≤ (i : ℕ)
        · rw [dif_pos ⟨hk, by omega⟩, dif_pos (by omega)]
          congr 1
          ext
          simp only
          omega
        · rw [dif_neg (by omega)]
          refine (aux_eq_zero_lem_1195 (aux_eq_lem_12013 hz ?_) (hx i)).symm
          have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (i : ℕ) + 1 ≤ k)
          push_cast
          linarith
  · rintro ⟨u, hu, w, hw, rfl⟩ i
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hu
    rw [aux_sym_10033.aux_iff_lem_857] at hy hw
    have hsplit : (fun _ : Unit => (aux_sym_47 M.W (polyMatrixCoeffDef_3 ((X : K[X]) ^ k) (2 * aux_sym_7579) q) y + w) i) =
        (fun _ : Unit => aux_sym_47 M.W (polyMatrixCoeffDef_3 ((X : K[X]) ^ k) (2 * aux_sym_7579) q) y i) + fun _ : Unit => w i := rfl
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · rw [poly_le_lem_39]
      split_ifs with h
      · have h_step_52459 := hy ⟨(i : ℕ) - k, h.2⟩
        have e : (aux_sym_7579 : ℝ) - (((⟨(i : ℕ) - k, h.2⟩ : Fin (2 * aux_sym_7579)) : ℕ) : ℝ) =
            ((k + 2 * aux_sym_7579 : ℕ) : ℝ) - ((i : ℕ) : ℝ) - aux_sym_7579 := by
          simp only [Nat.cast_sub h.1]
          push_cast
          ring
        rw [e] at h_step_52459
        exact h_step_52459
      · exact Submodule.zero_mem _
    · have hle : (0 : M.F).step (((k + 2 * aux_sym_7579 : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ≤
          z.step (((k + 2 * aux_sym_7579 : ℕ) : ℝ) - ((i : ℕ) : ℝ) - aux_sym_7579) := by
        rw [aux_sym_6440.aux_sym_8603]
        split_ifs with h0
        · rw [aux_eq_lem_15121 hz (by linarith)]
        · exact bot_le
      exact AuxStruct26.Sub.aux_iff_lem_969.1 hle _ (hw i)

theorem aux_eq_lem_10061 {z : M.F} {aux_sym_7579 : ℕ} (hz : AuxNs2652 z aux_sym_7579) (q : ℕ) (a : ℝ) :
    (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step a = (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [aux_eq_lem_730, aux_eq_lem_730]
  congr 1
  funext i
  rw [hz.1 (a - ((i : ℕ) : ℝ) - aux_sym_7579), hz.1 (((⌈a⌉ : ℤ) : ℝ) - ((i : ℕ) : ℝ) - aux_sym_7579)]
  simp only [Int.ceil_sub_natCast, Int.ceil_intCast]

end aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675
