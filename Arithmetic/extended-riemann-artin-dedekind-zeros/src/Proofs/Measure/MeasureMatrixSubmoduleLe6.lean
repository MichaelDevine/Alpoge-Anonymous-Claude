module

public import Proofs.Matrix.MatrixSubmoduleLog4
public import Proofs.Measure.MeasurableMeasureIntegrableEq43

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs3892
open aux_sym_279 AuxStruct26.Sub Matrix
open aux_sym_10020 (aux_sym_6129 aux_sym_876)
variable {A : aux_sym_279} (d : AuxNs273 A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem log_card_le_of_matrix_lem_4 {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.AuxNs457 S) (hV : A.AuxNs457 V)
    (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : matrixDef_16 g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.matrixLogDef_4 (aux_decl_764 S V) (fromCols t (x • (t * g))) ≤ d.matrixLogDef_4 S t + aux_sym_3844.aux_sym_6360 V * Real.log |(x : ℝ)| +
      4 * aux_sym_9945 (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have h_step_52900 := aux_lem_33532 hS hV
  have hle : (V.map (t * g) : A.M.Sub κ) ≤ S.map t := by
    rw [← AuxStruct26.Sub.aux_eq_lem_195]; exact AuxStruct26.Sub.aux_lem_91 t h
  have h1 := aux_sym_43 d hS hV hle hx
  have h2 := aux_lem_28698 d hS h_step_52900 (t := t) (t' := fromCols t (t * g))
    (g := fromCols (1 : Matrix ι ι ℚ) g)
    (fun k j => by
      rcases j with i | i
      exacts [by simpa using aux_sym_11026 k i, by simpa using hg k i])
    (by rw [AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78]; exact sup_le le_rfl h)
    (by rw [Matrix.mul_fromCols, Matrix.mul_one, sub_self, AuxStruct26.Sub.matrix_eq_lem]; exact le_top)
    (by rw [AuxStruct26.Sub.matrix_eq_lem_72]; exact sup_eq_left.2 hle)
  simp only [Fintype.card_sum, ← add_assoc, ← two_mul] at h2
  linarith [aux_lem_27594 (Nat.add_le_add_right (Nat.le_mul_of_pos_left (Fintype.card ι) two_pos)
      (Fintype.card ι')),
    aux_le_lem_949 (2 * Fintype.card ι + Fintype.card ι')]
theorem eq_of_matrix_lem_50 (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.AuxNs457 S) (t : Matrix κ ι' ℚ) :
    d.matrixLogDef_4 (aux_decl_290 e S) t = d.matrixLogDef_4 S (t.submatrix id e) := by
  simpa [Matrix.submatrix_submatrix] using d.eq_of_matrix_lem_158 e (Equiv.refl κ) hS (t.submatrix id e)
def auxDef_9233 (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev aux_sym_8097 (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := aux_sym_10033.aux_sym_3244 fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

private def matrixDef_74 (n : ℕ) : Matrix (Fin (n + 1)) Unit ℚ :=
  fun i _ => if i = Fin.last n then 1 else 0

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem log_eq_lem_91 (hU : A.AuxNs457 (U 0)) (hr : r 0 ≠ 0) :
    d.matrixLogDef_4 (aux_sym_8097 U 0) (row r 0) = aux_sym_3844.aux_sym_6360 (U 0) * Real.log |(r 0 : ℝ)| := by
  have e : aux_sym_8097 U 0 = aux_decl_290 (Equiv.ofUnique Unit (Fin 1)) (U 0) := aux_eq_lem_16641 fun y => by
    rw [aux_iff_lem_857, aux_iff_lem_1709]
    simp [Fin.forall_fin_one]
  have aux_sym_10077 : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by ext; simp [row]
  rw [e, eq_of_matrix_lem_50 d _ hU, aux_sym_10077, d.log_eq_of_matrix_lem_2 hU _ hr, d.matrix_eq_zero_lem_4 hU, AuxStruct26.Sub.aux_lem_78, zero_add]
theorem log_le_lem_278 (hU : ∀ i, A.AuxNs457 (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) :
    d.matrixLogDef_4 (aux_sym_8097 U (n + 1)) (row r (n + 1)) ≤ d.matrixLogDef_4 (aux_sym_8097 U n) (row r n) +
      aux_sym_3844.aux_sym_6360 (U (n + 1)) * Real.log |(x : ℝ)| + 4 * aux_sym_9945 (2 * (n + 1) + 1) := by
  classical
  have hS : A.AuxNs457 (aux_sym_8097 U n) := aux_lem_25029 fun j => hU j
  have h_step_3546 : aux_sym_8097 U (n + 1) = aux_decl_290 (auxDef_9233 (n + 1)) (aux_decl_764 (aux_sym_8097 U n) (U (n + 1))) := by
    refine aux_eq_lem_16641 fun y => ?_
    rw [aux_iff_lem_857, Fin.forall_fin_succ', aux_iff_lem_1709]
    simp only [aux_decl_764, aux_iff_lem_1132, aux_iff_lem_857]
    simp [auxDef_9233]
  have aux_sym_10077 : (row r (n + 1)).submatrix id (auxDef_9233 (n + 1)) =
      fromCols (row r n) (x • (row r n * matrixDef_74 n)) := by
    ext _ (i | _) <;> simp [row, auxDef_9233, matrixDef_74, Matrix.mul_apply, hr]
  have hnorm : matrixDef_16 (matrixDef_74 n) 1 := fun i _ => by unfold matrixDef_74; split_ifs <;> simp
  have aux_sym_5060 : ((U (n + 1)).map (matrixDef_74 n) : A.M.Sub (Fin (n + 1))) ≤ aux_sym_8097 U n := by
    rintro _ ⟨v, aux_sym_6589, rfl⟩
    refine aux_iff_lem_857.2 fun j => ?_
    by_cases hj : j = Fin.last n
    · subst hj
      have e : (fun _ : Unit => aux_sym_47 A.M.W (matrixDef_74 n) v (Fin.last n)) = v :=
        funext fun u => by cases u; simp [aux_sym_9294, matrixDef_74]
      rw [e]
      simpa using anti (Nat.le_succ n) aux_sym_6589
    · have e : (fun _ : Unit => aux_sym_47 A.M.W (matrixDef_74 n) v j) = 0 :=
        funext fun u => by simp [aux_sym_9294, matrixDef_74, hj]
      rw [e]
      exact Submodule.zero_mem _
  rw [h_step_3546, eq_of_matrix_lem_50 d _ (aux_lem_33532 hS (hU _)), aux_sym_10077]
  have := log_card_le_of_matrix_lem_4 d hS (hU (n + 1)) (row r n) hnorm aux_sym_5060 hx
  simp only [Fintype.card_fin, Fintype.card_unit] at this
  exact this
theorem log_finset_le_lem_12 (hU : ∀ i, A.AuxNs457 (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0)
    (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.matrixLogDef_4 (aux_sym_8097 U n) (row r n) ≤ aux_sym_3844.aux_sym_6360 (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, aux_sym_3844.aux_sym_6360 (U (i + 1))) * Real.log |(x : ℝ)| +
      n * (4 * aux_sym_9945 (2 * n + 1)) := by
  induction n with
  | zero => rw [log_eq_lem_91 d (hU 0) hr₀]; simp
  | succ n ih =>
    have step := log_le_lem_278 d hU anti hr hx n
    have hm : (n : ℝ) * (4 * aux_sym_9945 (2 * n + 1)) ≤ n * (4 * aux_sym_9945 (2 * (n + 1) + 1)) := by
      have := aux_lem_27594 (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)
      gcongr
    rw [Finset.sum_range_succ]
    push_cast at step hm ⊢
    nlinarith [step, ih, hm]
theorem finset_sum_eq_lem_91 {z : A.M.F} {R : ℕ} (hz : aux_sym_10033.AuxNs2652 z R) :
    ∑ i ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.aux_sym_181 := by
  have h := hz.aux_sym_5814
  rw [A.mass, mul_one] at h
  rw [← Finset.sum_range_reflect, add_comm (R : ℝ), h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 2
  rw [show 2 * R - 1 - j + 1 = 2 * R - j by omega, Nat.cast_sub hj.le]
  push_cast
  ring
theorem aux_le_lem_7763 (R : ℕ) :
    (2 * R : ℕ) * (4 * aux_sym_9945 (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  unfold aux_sym_9945
  push_cast
  have h_step_14704 : 0 ≤ Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) := Real.log_nonneg (by linarith)
  have hL : Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) ≤ 4 * Real.log (2 * R) := by
    have e : 4 * Real.log (2 * (R : ℝ)) = Real.log ((2 * R) ^ 4) := by rw [Real.log_pow]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have h3 : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR1
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ R)
    nlinarith
  have key := mul_le_mul (show 2 * (2 * (R : ℝ)) + 1 ≤ 5 * R by linarith) hL h_step_14704 (by positivity)
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 8 * R)
  nlinarith
theorem log_le_lem_195 {z : A.M.F} {R : ℕ} (hfin : A.AuxNs1526 z) (hz : aux_sym_10033.AuxNs2652 z R) (hx : 1 ≤ |x|) :
    d.matrixLogDef_4 (auxDef_3996 z R) (matrixDef_321 x R) ≤
      z.aux_sym_181 * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  refine (log_finset_le_lem_12 d (U := fun i => z.step (((i : ℕ) : ℝ) - R))
    (r := fun i => x ^ ((i : ℤ) - R)) (fun i => hfin.2 _)
    (fun i j hij => z.anti (sub_le_sub_right (Nat.cast_le.2 hij) _)) (zpow_ne_zero _ hx0)
    (fun i => by
      rw [show ((i + 1 : ℕ) : ℤ) - R = ((i : ℤ) - R) + 1 by push_cast; ring, zpow_add_one₀ hx0,
        mul_comm])
    hx (2 * R)).trans ?_
  have h0 : aux_sym_3844.aux_sym_6360 (z.step (((0 : ℕ) : ℝ) - R)) = 1 := by
    rw [Nat.cast_zero, zero_sub, hz.2.1, aux_sym_3844.aux_eq_lem_930, A.mass]; simp
  have hl : Real.log |((x ^ (((0 : ℕ) : ℤ) - R) : ℚ) : ℝ)| = -R * Real.log |(x : ℝ)| := by
    rw [Rat.cast_zpow, abs_zpow, Real.log_zpow]; push_cast; ring
  rw [h0, hl, finset_sum_eq_lem_91 hz]
  linarith [aux_le_lem_7763 R]
theorem aux_eq_lem_753 {z : A.M.F} {R : ℕ} (hz : aux_sym_10033.AuxNs2652 z R) (hx : x ≠ 0) :
    ((auxDef_3996 z R).map (matrixDef_321 x R) : A.M.Sub Unit) = ⊤ := by
  classical
  unfold aux_sym_279.auxDef_3996
  refine le_antisymm (fun _ _ => aux_lem_554 _) fun w _ => ?_
  refine AuxStruct26.Sub.aux_sym_206.2 ⟨fun i => if i = 0 then (x ^ (R : ℤ)) • w () else 0,
    aux_iff_lem_857.2 fun j => ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      have e : (((0 : Fin (2 * R + 1)) : ℕ) : ℝ) - R = -R := by simp
      rw [e, hz.2.1]
      exact aux_lem_554 _
    · simp only [hj, ↓reduceIte]
      exact Submodule.zero_mem _
  · funext u
    cases u
    simp [aux_sym_9294, matrixDef_321, smul_smul, inv_mul_cancel₀ (pow_ne_zero R hx)]
end AuxNs3892
end aux_sym_4249
