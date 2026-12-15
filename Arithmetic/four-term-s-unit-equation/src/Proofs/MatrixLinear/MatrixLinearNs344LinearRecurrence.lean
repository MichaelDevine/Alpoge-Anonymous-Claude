module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
open ConvexMeasureNs2026 ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def linearRecurrenceDef (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem matrix_linear_iff_lem_936 {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ linearRecurrenceDef A := Iff.rfl
theorem matrix_linear_le_lem_818 {A B : M.Sub Unit} (h : A ≤ B) : linearRecurrenceDef A ≤ linearRecurrenceDef B := fun _ hw => h hw

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def sumDef_528 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def val_iff_lem_160 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem sum_eq_zero_lem_94 {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem sum_eq_lem_676 {e : ℕ} (f : Fin e → M.W) : arithmeticAction M.W (ev K e) f () = ∑ i, f i := by simp [matrix_sum_iff_lem_12, ev]

theorem sum_lt_lem_74 {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem matrix_linear_lt_of_sum_lem_8 {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    arithmeticAction M.W (val_iff_lem_160 K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by simp [matrix_sum_iff_lem_12, val_iff_lem_160]

private theorem matrix_linear_lt_of_sum_lem_6 {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  have : ∀ k, ∑ i ∈ Finset.range k, i.choose j = k.choose (j + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
  rw [← this, Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_eq_zero_lem_18 {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (arithmeticAction M.W (val_iff_lem_160 K e) f) = co (j + 1) f := by
  simp only [co, matrix_linear_lt_of_sum_lem_8, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← matrix_linear_lt_of_sum_lem_6 (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem sum_eq_zero_lem_26 {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : arithmeticAction M.W (val_iff_lem_160 K e) f = 0) : f = 0 := by
  have tail : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ k then f k else 0) = 0 := fun n => by
    cases n with
    | zero => simpa using h₀
    | succ n =>
      rcases lt_or_ge n e with hn | hn
      · exact (matrix_linear_lt_of_sum_lem_8 f ⟨n, hn⟩).symm.trans (congrFun h _)
      · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by have := k.2; omega)
  funext i
  have : ∑ k : Fin (e + 1), (if (i : ℕ) ≤ k then f k else 0) =
      f i + ∑ k : Fin (e + 1), (if (i : ℕ) + 1 ≤ k then f k else 0) := by
    rw [← Fintype.sum_ite_eq i f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy i k with hk | rfl | hk
    · simp [hk.ne, hk.le, Nat.succ_le_of_lt hk]
    · simp
    · have : (k : ℕ) < i := hk
      rw [ite_eq_right (by omega), ite_eq_right hk.ne', ite_eq_right (by omega), add_zero]
  rwa [tail, tail, add_zero, eq_comm] at this

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def CoreArithmeticStepNs2 (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  sum_eq_of_has_deriv_lem (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (sum_eq_of_has_deriv_lem fun j : Fin e => P (l - j)).tensorLiouvilleDef_10 (sumDef_528 K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (CoreArithmeticStepNs2 A A' P e l).map (ev K e)

variable {A A' P}
theorem matrix_linear_mem_lem_2462 {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (CoreArithmeticStepNs2 A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ linearRecurrenceDef (A i) ∧ f i ∈ linearRecurrenceDef (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ linearRecurrenceDef (P (l - j)) := by
  refine and_congr (matrix_linear_iff_lem_502 _ _) ((matrix_linear_iff_lem_502 _ _).trans ⟨fun h j => ?_, fun h j => h j⟩)
  rcases lt_or_ge j e with hj | hj
  · exact h ⟨j, hj⟩
  · rw [sum_eq_zero_lem_94 hj]; exact zero_mem _

theorem sum_iff_lem_72 {e : ℕ} {l : ℤ} {y : M.W} : y ∈ linearRecurrenceDef (Val A A' P e l) ↔ ∃ f ∈ (CoreArithmeticStepNs2 A A' P e l).1, ∑ i, f i = y :=
  ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (sum_eq_lem_676 f).symm.trans (congrFun h ())⟩,
    fun ⟨f, hf, h⟩ => ⟨f, hf, funext fun _ => (sum_eq_lem_676 f).trans h⟩⟩

theorem matrix_linear_le_lem_1492 (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := fun y hy => by
  obtain ⟨f, hf, h⟩ := sum_iff_lem_72.1 (matrix_linear_iff_lem_936.1 hy)
  have := (matrix_linear_mem_lem_2462.1 hf).2 0
  rwa [sum_lt_lem_74, h, Nat.cast_zero, sub_zero] at this

theorem matrix_linear_mem_lem_1422 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : CoreArithmeticStepNs2 A A' P e l = ⊥ :=
  le_bot_iff.1 fun f hf => funext fun i => by
    have : (fun _ => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (matrix_linear_mem_lem_2462.1 hf).1 i
    rw [h i i.2] at this
    exact congrFun this ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem matrix_linear_mem_of_sum_lem_14 {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (CoreArithmeticStepNs2 A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    arithmeticAction M.W (val_iff_lem_160 K e) f ∈ (CoreArithmeticStepNs2 A A' P e (l - 1)).1 := by
  obtain ⟨h₁, h₂⟩ := matrix_linear_mem_lem_2462.1 hf
  refine matrix_linear_mem_lem_2462.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · have : arithmeticAction M.W (val_iff_lem_160 K e) f i = -∑ k : Fin (e + 1), if (i : ℕ) < k then 0 else f k := by
      rw [eq_neg_iff_add_eq_zero, matrix_linear_lt_of_sum_lem_8, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> simp).trans h₀
    rw [this]
    refine neg_mem (sum_mem fun k _ => ?_)
    split_ifs with hk
    exacts [zero_mem _, matrix_linear_le_lem_818 (hA (not_lt.1 hk)) (h₁ k).1]
  · rw [matrix_linear_lt_of_sum_lem_8]
    refine sum_mem fun k _ => ?_
    split_ifs with hk
    exacts [matrix_linear_le_lem_818 (hA' (by omega)) (h₁ k).2, zero_mem _]
  · rw [sum_eq_zero_lem_18, show l - 1 - j = l - (j + 1 : ℕ) by push_cast; ring]
    exact h₂ (j + 1)

theorem matrix_linear_le_lem_976 (e : ℕ) (l : ℤ) :
    matrixLinearDef_900 (CoreArithmeticStepNs2 A A' P (e + 1) l) ≤ matrixLinearDef_900 (Val A A' P (e + 1) l) + matrixLinearDef_900 (CoreArithmeticStepNs2 A A' P e (l - 1)) := by
  set Z : M.Sub (Fin (e + 1)) := CoreArithmeticStepNs2 A A' P (e + 1) l ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ev K (e + 1)) ⊥ with IsConvexMeasureExistsPred82
  have zero : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (sum_eq_lem_676 f).symm.trans (congrFun hf.2 ())
  have ker : Z ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (val_iff_lem_160 K e) ⊥ = ⊥ := le_bot_iff.1 fun f hf => sum_eq_zero_lem_26 (zero f hf.1) hf.2
  have im : Z.map (val_iff_lem_160 K e) ≤ CoreArithmeticStepNs2 A A' P e (l - 1) := by
    rintro _ ⟨f, hf, rfl⟩
    exact matrix_linear_mem_of_sum_lem_14 hA hA' hf.1 (zero f hf)
  rw [convex_measure_eq_of_matrix_lem_64 (ev K (e + 1)), ← IsConvexMeasureExistsPred82, convex_measure_eq_of_matrix_lem_64 (val_iff_lem_160 K e) Z, ker, convex_measure_eq_zero_lem_754, add_zero]
  exact add_le_add le_rfl (core_arithmetic_le_lem_1328 im)

theorem sum_le_lem_1098 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    matrixLinearDef_900 (CoreArithmeticStepNs2 A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, matrixLinearDef_900 (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => simp [matrix_linear_mem_lem_1422 h, convex_measure_eq_zero_lem_754]
  | succ t ih =>
    rw [Finset.sum_range_succ', add_comm (∑ s ∈ Finset.range t, _), Nat.sub_zero, Nat.cast_zero, sub_zero]
    refine (matrix_linear_le_lem_976 hA hA' (e + t) l).trans (add_le_add le_rfl ((ih _).trans_eq ?_))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_add_right, show l - 1 - s = l - (s + 1 : ℕ) by push_cast; ring]

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
