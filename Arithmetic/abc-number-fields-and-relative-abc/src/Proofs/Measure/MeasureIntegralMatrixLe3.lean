module

public import Proofs.Matrix.MatrixLogCard
public import Proofs.Measure.MeasurableMeasureIntegrableEq13

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs3892
open aux_sym_279 AuxStruct26.Sub Matrix
open aux_sym_10020 (aux_sym_6129 aux_sym_876)
variable {A : aux_sym_279} (d : AuxNs273 A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem log_card_le_of_matrix_lem_4 {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.AuxNs457 S) (hV : A.AuxNs457 V) (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : matrixDef_16 g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.matrixLogDef_4 (aux_decl_764 S V) (fromCols t (x • (t * g))) ≤ d.matrixLogDef_4 S t + aux_sym_3844.aux_sym_6360 V * Real.log |(x : ℝ)| +
      4 * aux_sym_9945 (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have le : V.map (t * g) ≤ S.map t := (AuxStruct26.Sub.aux_eq_lem_195 t g V).ge.trans (aux_lem_91 t h)
  have add := aux_sym_176 d hS (aux_lem_33532 hS hV) (t := t) (t' := fromCols t (t * g)) (g := fromCols 1 g) one_pos
    (by rintro k (i | i); exacts [aux_sym_11026 k i, hg k i])
    (by rw [matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78]; exact sup_le le_rfl h)
    (by rw [mul_fromCols, Matrix.mul_one, sub_self, matrix_eq_lem]; exact le_top)
    (by rw [matrix_eq_lem_72, sup_eq_left.2 le])
  have raise := aux_sym_43 d hS hV le hx
  have := aux_lem_27594 (show Fintype.card ι + Fintype.card ι' ≤ 2 * Fintype.card ι + Fintype.card ι' by omega)
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, ← add_assoc, ← two_mul] at add
  linarith

theorem eq_of_matrix_lem_50 (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.AuxNs457 S) (t : Matrix κ ι' ℚ) :
    d.matrixLogDef_4 (aux_decl_290 e S) t = d.matrixLogDef_4 S (t.submatrix id e) := by
  rw [← d.eq_of_matrix_lem_158 e (Equiv.refl κ) hS]
  congr 1
  ext k i
  simp

def auxDef_9233 (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev aux_sym_8097 (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := aux_sym_10033.aux_sym_3244 fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem log_eq_lem_91 (hU : A.AuxNs457 (U 0)) (hr : r 0 ≠ 0) :
    d.matrixLogDef_4 (aux_sym_8097 U 0) (row r 0) = aux_sym_3844.aux_sym_6360 (U 0) * Real.log |(r 0 : ℝ)| := by
  have e₁ : aux_sym_8097 U 0 = aux_decl_290 (Equiv.ofUnique Unit (Fin 1)) (U 0) := aux_eq_lem_16641 fun y => by
    rw [aux_iff_lem_857, aux_iff_lem_1709, Fin.forall_fin_one]; rfl
  have e₂ : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by
    ext k i; simp [row]
  rw [e₁, eq_of_matrix_lem_50 d _ hU, e₂, d.log_eq_of_matrix_lem_2 hU _ hr, d.matrix_eq_zero_lem_4 hU, AuxStruct26.Sub.aux_lem_78, zero_add]

theorem log_le_lem_278 (hU : ∀ i, A.AuxNs457 (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.matrixLogDef_4 (aux_sym_8097 U (n + 1)) (row r (n + 1)) ≤ d.matrixLogDef_4 (aux_sym_8097 U n) (row r n) +
      aux_sym_3844.aux_sym_6360 (U (n + 1)) * Real.log |(x : ℝ)| + 4 * aux_sym_9945 (2 * (n + 1) + 1) := by
  let g : Matrix (Fin (n + 1)) Unit ℚ := Matrix.of fun i _ => if i = Fin.last n then 1 else 0
  have hT : A.AuxNs457 (aux_sym_8097 U n) := aux_lem_25029 fun _ => hU _
  have e₁ : aux_sym_8097 U (n + 1) = aux_decl_290 (auxDef_9233 (n + 1)) (aux_decl_764 (aux_sym_8097 U n) (U (n + 1))) := aux_eq_lem_16641 fun y => by
    rw [aux_iff_lem_857, aux_iff_lem_1709, aux_iff_lem_1132, aux_iff_lem_857, Fin.forall_fin_succ']; rfl
  have e₂ : (row r (n + 1)).submatrix id (auxDef_9233 (n + 1)) = fromCols (row r n) (x • (row r n * g)) := by
    ext k (i | i) <;> simp [row, auxDef_9233, g, mul_apply, hr]
  have hg : matrixDef_16 g 1 := fun k i => by simp only [g, of_apply]; split_ifs <;> simp
  have le : (U (n + 1)).map g ≤ aux_sym_8097 U n := by
    rintro _ ⟨u, hu, rfl⟩
    refine aux_iff_lem_857.2 fun j => ?_
    by_cases h : j = Fin.last n
    · have : (fun _ : Unit => aux_sym_47 A.M.W g u j) = u := by ext; simp [aux_sym_9294, g, h]
      rw [this, h]
      exact anti n.le_succ hu
    · have : (fun _ : Unit => aux_sym_47 A.M.W g u j) = 0 := by ext; simp [aux_sym_9294, g, h]
      rw [this]
      exact (U j).1.zero_mem
  have := log_card_le_of_matrix_lem_4 d hT (hU (n + 1)) (row r n) hg le hx
  rwa [Fintype.card_fin, Fintype.card_unit, ← e₂, ← eq_of_matrix_lem_50 d _ (aux_lem_33532 hT (hU _)), ← e₁] at this

theorem log_finset_le_lem_12 (hU : ∀ i, A.AuxNs457 (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.matrixLogDef_4 (aux_sym_8097 U n) (row r n) ≤ aux_sym_3844.aux_sym_6360 (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, aux_sym_3844.aux_sym_6360 (U (i + 1))) * Real.log |(x : ℝ)| + n * (4 * aux_sym_9945 (2 * n + 1)) := by
  induction n with
  | zero => simp [log_eq_lem_91 d (hU 0) hr₀]
  | succ n ih =>
    have step := log_le_lem_278 d hU anti hr hx n
    have mono := mul_le_mul_of_nonneg_left (aux_lem_27594 (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)) n.cast_nonneg
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

theorem finset_sum_eq_lem_91 {z : A.M.F} {R : ℕ} (hz : aux_sym_10033.AuxNs2652 z R) :
    ∑ i ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.aux_sym_181 := by
  have high : ∀ a > (R : ℝ), z.step a = ⊥ := fun a ha => by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [hz.1 a, ← le_bot_iff, ← hz.2.2]
    exact z.anti (by exact_mod_cast this)
  have aux_sym_8131 := aux_sym_6440.integral_eq_lem_85 R.cast_nonneg hz.2.1 high (aux_sym_6440.const 1)
  have aux_sym_5798 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * R)
    (a := fun k => (k : ℝ) - R) (f := fun a => aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step a)) (aux_sym_6440.const 1))
    fun k _ => aux_sym_6440.measure_lem_19 _ _ _ _
  have aux_sym_2433 : ∀ k : ℕ, ∫ a in ((k : ℝ) - R)..((k + 1 : ℕ) - R), aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step a)) (aux_sym_6440.const 1) =
      aux_sym_3844.aux_sym_6360 (z.step (((k + 1 : ℕ) : ℝ) - R)) := fun k => by
    rw [intervalIntegral.integral_of_le (by push_cast; linarith),
      setIntegral_congr_fun (g := fun _ => aux_sym_3844.aux_sym_6360 (z.step (((k + 1 : ℕ) : ℝ) - R))) measurableSet_Ioc]
    · simp
    · intro a ha
      have : ⌈a⌉ = (k + 1 : ℕ) - R := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      simp only [aux_sym_876 _ (aux_sym_6440.const 1), aux_sym_6440.aux_eq_lem_2372, aux_sym_6440.aux_eq_lem_8348, one_mul]
      rw [hz.1 a, this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, aux_sym_3844.aux_eq_lem_4150]
  have mass : aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  simp only [aux_sym_2433] at aux_sym_5798
  rw [aux_sym_876, aux_sym_6440.aux_eq_lem_2372, aux_sym_6440.aux_eq_lem_12277, mass] at aux_sym_8131
  rw [aux_sym_5798, Nat.cast_zero, zero_sub, Nat.cast_mul, Nat.cast_two, two_mul, add_sub_cancel_right]
  linarith

theorem aux_le_lem_7763 (R : ℕ) : (2 * R : ℕ) * (4 * aux_sym_9945 (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h₃ : aux_sym_9945 (2 * (2 * R) + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    have : ((2 * (2 * R) + 1 : ℕ) : ℝ) = 4 * R + 1 := by push_cast; ring
    rw [aux_sym_9945, this]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

theorem log_le_lem_195 {z : A.M.F} {R : ℕ} (hfin : A.AuxNs1526 z) (hz : aux_sym_10033.AuxNs2652 z R) (hx : 1 ≤ |x|) :
    d.matrixLogDef_4 (auxDef_3996 z R) (matrixDef_321 x R) ≤ z.aux_sym_181 * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have := log_finset_le_lem_12 d (U := fun i => z.step ((i : ℝ) - R)) (r := fun i => x ^ ((i : ℤ) - R))
    (fun _ => hfin.2 _) (fun i j h => z.anti (sub_le_sub_right (Nat.cast_le.2 h) _)) (zpow_ne_zero _ hx₀)
    (fun i => by rw [Nat.cast_succ, add_sub_right_comm, zpow_add_one₀ hx₀, mul_comm]) hx (2 * R)
  have mass : aux_sym_3844.aux_sym_6360 (⊤ : A.M.Sub Unit) = 1 := A.mass
  have aux_sym_2476 := aux_le_lem_7763 R
  simp only [Nat.cast_zero, zero_sub, hz.2.1, mass, finset_sum_eq_lem_91 hz, Rat.cast_zpow, abs_zpow, Real.log_zpow,
    Int.cast_neg, Int.cast_natCast] at this
  change d.matrixLogDef_4 (auxDef_3996 z R) (matrixDef_321 x R) ≤ _ at this
  linarith

theorem aux_eq_lem_753 {z : A.M.F} {R : ℕ} (hz : aux_sym_10033.AuxNs2652 z R) (hx : x ≠ 0) :
    ((auxDef_3996 z R).map (matrixDef_321 x R) : A.M.Sub Unit) = ⊤ := by
  refine top_le_iff.1 fun y _ => ⟨Pi.single 0 (x ^ (R : ℤ) • y ()), aux_iff_lem_857.2 fun j => ?_, ?_⟩
  · by_cases h : j = 0
    · simp only [h, Fin.val_zero, Nat.cast_zero, zero_sub, hz.2.1]
      exact aux_lem_554 _
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · ext k
    rw [aux_sym_9294, Finset.sum_eq_single 0 (fun j _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp)]
    simp [matrixDef_321, smul_smul, hx]

end AuxNs3892
end aux_sym_4249
