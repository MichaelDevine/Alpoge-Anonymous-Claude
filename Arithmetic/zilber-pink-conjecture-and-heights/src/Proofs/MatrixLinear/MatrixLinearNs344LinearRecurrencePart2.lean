module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
open ConvexMeasureNs2026 ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def linearRecurrenceDef (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem matrix_linear_iff_lem_936 {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ linearRecurrenceDef A := Iff.rfl
theorem matrix_linear_le_lem_818 {A B : M.Sub Unit} (h : A ≤ B) : linearRecurrenceDef A ≤ linearRecurrenceDef B := fun _ hx => h hx

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def sumDef_528 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def val_iff_lem_160 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem sum_eq_zero_lem_94 {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem sum_eq_lem_676 {e : ℕ} (f : Fin e → M.W) : arithmeticAction M.W (ev K e) f () = ∑ i, f i := by
  simp [matrix_sum_iff_lem_12, ev]

theorem sum_lt_lem_74 {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem matrix_linear_lt_of_sum_lem_8 {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    arithmeticAction M.W (val_iff_lem_160 K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by
  simp only [matrix_sum_iff_lem_12, val_iff_lem_160]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

private theorem matrix_linear_lt_of_sum_lem_6 {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h2 : ∑ x ∈ Finset.range m, (if k + x < k then (k + x).choose j else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [Finset.sum_range_add, h2, add_zero, Finset.sum_congr rfl fun i hi =>
    (by simp [Finset.mem_range.1 hi] : (if i < k then i.choose j else 0) = i.choose j)]
  clear hk h2
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

theorem sum_eq_zero_lem_18 {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (arithmeticAction M.W (val_iff_lem_160 K e) f) = co (j + 1) f := by
  simp only [co, matrix_linear_lt_of_sum_lem_8, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← matrix_linear_lt_of_sum_lem_6 (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem sum_eq_zero_lem_26 {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : arithmeticAction M.W (val_iff_lem_160 K e) f = 0) : f = 0 := by
  have S : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ (k : ℕ) then f k else 0) = 0 := by
    rintro (_ | m)
    · simpa using h₀
    · by_cases hm : m < e
      · have := congrFun h ⟨m, hm⟩
        rw [matrix_linear_lt_of_sum_lem_8] at this
        simpa only [Nat.add_one_le_iff, Pi.zero_apply] using this
      · exact Finset.sum_eq_zero fun k _ => by simp; omega
  funext i
  have := (S i).trans (S (i + 1)).symm
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at this
  · simpa using this
  · intro k _ hk
    have : (k : ℕ) ≠ i := fun e => hk (Fin.ext e)
    split_ifs <;> first | omega | simp
  · simp

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def CoreArithmeticStepNs2 (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  sum_eq_of_has_deriv_lem (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (sum_eq_of_has_deriv_lem fun j : Fin e => P (l - j)).tensorLiouvilleDef_10 (sumDef_528 K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (CoreArithmeticStepNs2 A A' P e l).map (ev K e)

variable {A A' P}
theorem matrix_linear_mem_lem_2462 {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (CoreArithmeticStepNs2 A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ linearRecurrenceDef (A i) ∧ f i ∈ linearRecurrenceDef (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ linearRecurrenceDef (P (l - j)) := by
  change f ∈ (sum_eq_of_has_deriv_lem _).1 ∧ arithmeticAction M.W (sumDef_528 K e) f ∈ (sum_eq_of_has_deriv_lem _).1 ↔ _
  rw [matrix_linear_iff_lem_502, matrix_linear_iff_lem_502]
  refine and_congr Iff.rfl ⟨fun h j => ?_, fun h j => h j⟩
  by_cases hj : j < e
  · exact h ⟨j, hj⟩
  · rw [sum_eq_zero_lem_94 (not_lt.1 hj)]
    exact zero_mem _

theorem sum_iff_lem_72 {e : ℕ} {l : ℤ} {y : M.W} : y ∈ linearRecurrenceDef (Val A A' P e l) ↔ ∃ f ∈ (CoreArithmeticStepNs2 A A' P e l).1, ∑ i, f i = y := by
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, (sum_eq_lem_676 f).symm.trans (congrFun h ())⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, funext fun _ => sum_eq_lem_676 f⟩

theorem matrix_linear_le_lem_1492 (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := by
  rintro _ ⟨f, hf, rfl⟩
  have := (matrix_linear_mem_lem_2462.1 hf).2 0
  rw [sum_lt_lem_74, Nat.cast_zero, sub_zero] at this
  rw [matrix_linear_iff_lem_936, sum_eq_lem_676]
  exact this

theorem matrix_linear_mem_lem_1422 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : CoreArithmeticStepNs2 A A' P e l = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (funext fun i => ?_)
  have : (fun _ : Unit => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (matrix_linear_mem_lem_2462.1 hf).1 i
  rw [h i i.2] at this
  exact congrFun ((Submodule.mem_bot K).1 this) ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem matrix_linear_mem_of_sum_lem_14 {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (CoreArithmeticStepNs2 A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    arithmeticAction M.W (val_iff_lem_160 K e) f ∈ (CoreArithmeticStepNs2 A A' P e (l - 1)).1 := by
  have hf' := matrix_linear_mem_lem_2462.1 hf
  refine matrix_linear_mem_lem_2462.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  ·
    have hs : arithmeticAction M.W (val_iff_lem_160 K e) f i = -∑ k : Fin (e + 1), if (k : ℕ) ≤ i then f k else 0 := by
      rw [matrix_linear_lt_of_sum_lem_8, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> first | omega | simp).trans h₀
    rw [hs]
    refine neg_mem (Submodule.sum_mem _ fun k _ => ?_)
    split_ifs with hk
    · exact matrix_linear_le_lem_818 (hA hk) (hf'.1 k).1
    · exact zero_mem _
  · rw [matrix_linear_lt_of_sum_lem_8]
    refine Submodule.sum_mem _ fun k _ => ?_
    split_ifs with hk
    · exact matrix_linear_le_lem_818 (hA' (by omega)) (hf'.1 k).2
    · exact zero_mem _
  · rw [sum_eq_zero_lem_18, show l - 1 - (j : ℤ) = l - ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    exact hf'.2 (j + 1)

theorem matrix_linear_le_lem_976 (e : ℕ) (l : ℤ) :
    matrixLinearDef_900 (CoreArithmeticStepNs2 A A' P (e + 1) l) ≤ matrixLinearDef_900 (Val A A' P (e + 1) l) + matrixLinearDef_900 (CoreArithmeticStepNs2 A A' P e (l - 1)) := by
  set S := CoreArithmeticStepNs2 A A' P (e + 1) l
  set Z := S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ev K (e + 1)) ⊥
  have h0 : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (sum_eq_lem_676 f).symm.trans (congrFun ((Submodule.mem_bot K).1 hf.2) ())
  have IsConvexMeasureExistsPred82 : Z ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (val_iff_lem_160 K e) ⊥ = ⊥ :=
    eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (sum_eq_zero_lem_26 (h0 f hf.1) ((Submodule.mem_bot K).1 hf.2))
  rw [convex_measure_eq_of_matrix_lem_64 (ev K (e + 1)) S, convex_measure_eq_of_matrix_lem_64 (val_iff_lem_160 K e) Z, IsConvexMeasureExistsPred82, convex_measure_eq_zero_lem_754, add_zero]
  refine add_le_add le_rfl (core_arithmetic_le_lem_1328 ?_)
  rintro _ ⟨f, hf, rfl⟩
  exact matrix_linear_mem_of_sum_lem_14 hA hA' hf.1 (h0 f hf)

theorem sum_le_lem_1098 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    matrixLinearDef_900 (CoreArithmeticStepNs2 A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, matrixLinearDef_900 (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => rw [Finset.sum_range_zero, add_zero, matrix_linear_mem_lem_1422 h, convex_measure_eq_zero_lem_754]
  | succ t ih =>
    have key : matrixLinearDef_900 (CoreArithmeticStepNs2 A A' P (e + (t + 1)) l) ≤ matrixLinearDef_900 (Val A A' P (e + (t + 1)) l) + matrixLinearDef_900 (CoreArithmeticStepNs2 A A' P (e + t) (l - 1)) :=
      matrix_linear_le_lem_976 hA hA' (e + t) l
    rw [Finset.sum_range_succ']
    have hs : ∀ s ∈ Finset.range t, matrixLinearDef_900 (Val A A' P (e + (t + 1 - (s + 1))) (l - ((s + 1 : ℕ) : ℤ))) =
        matrixLinearDef_900 (Val A A' P (e + (t - s)) (l - 1 - s)) := fun s _ => by
      rw [show t + 1 - (s + 1) = t - s by omega, show l - ((s + 1 : ℕ) : ℤ) = l - 1 - s by push_cast; ring]
    rw [Finset.sum_congr rfl hs, Nat.sub_zero, Nat.cast_zero, sub_zero]
    linarith [ih (l - 1)]

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
