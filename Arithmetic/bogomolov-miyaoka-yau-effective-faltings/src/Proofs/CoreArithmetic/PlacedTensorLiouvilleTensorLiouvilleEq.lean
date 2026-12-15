module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticExists
public import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleMatrixSumPart2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs110
open MatrixLinearNs2678
variable {A : MatrixLinearNs110} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem ConvexMeasureNs846.tensor_liouville_eq_of_matrix_lem {S : A.M.Sub ι} {T : A.M.Sub κ} {a : ι → ℝ} {b : κ → ℝ} {X y} (h : A.ConvexMeasureNs846 ι S a 0 X y)
    (e : ι ≃ κ) (hT : MatrixLinearNs110.combinatoricsGraphDef_24 e S = T) (hb : ∀ i, b (e i) = a i) : A.ConvexMeasureNs846 κ T b 0 X y := by
  have hab : (fun k => a (e.symm k)) = b := funext fun k => by rw [← hb, e.apply_symm_apply]
  have h' := h.combinatoricsGraphDef_24 e
  rwa [hT, hab] at h'

theorem core_arithmetic_le_lem_4602 (S : A.M.Sub (ι ⊕ κ)) (T : A.M.Sub μ) (T' : A.M.Sub ν) :
    A.logPrimeSumDef_10 (matrixDef_212 ι κ) S ≤
      A.logPrimeSumDef_10 (matrixDef_212 (ι ⊕ μ) (κ ⊕ ν)) (combinatoricsGraphDef_24 (Equiv.sumSumSumComm ι κ μ ν) (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  rw [matrix_eq_lem_2370, witt_subspace_eq_of_matrix_lem_4, matrix_eq_lem_1186]
  exact le_self_add

theorem ConvexMeasureNs846.core_arithmetic_exists_lem_976 {S : A.M.Sub (ι ⊕ κ)} {T : A.M.Sub μ} {T' : A.M.Sub ν} {a : ι → ℝ} {a' : κ → ℝ}
    {b : μ → ℝ} {b' : ν → ℝ} {X X' y y'} (h' : A.ConvexMeasureNs846 (κ ⊕ ν) (matrix_linear_prop_lem_1388 (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.ConvexMeasureNs846 (ι ⊕ μ) (matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.logPrimeSumDef_10 (matrixDef_212 ι κ) S + X ≤ X'' ∧ A.ConvexMeasureNs846 ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← convex_measure_mem_lem_68 (V := T)] at h'
  rw [← matrix_linear_lt_lem_360 (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := h'.core_arithmetic_exists_lem_4 h
  refine ⟨X'', le_trans ?_ hX, ?_⟩
  · gcongr
    exact core_arithmetic_le_lem_4602 S T T'
  · rw [Sum.elim_zero_zero] at hc
    refine hc.tensor_liouville_eq_of_matrix_lem (Equiv.sumSumSumComm ι κ μ ν).symm (matrix_linear_eq_lem_11524 rfl) ?_
    rintro ((i | i) | (i | i)) <;> rfl

variable (A) in
def ConvexMeasureNs16 (S : A.M.Sub ι) (a : ι → ℝ) (T : A.M.Sub κ) (b : κ → ℝ) (d : ℝ) : Prop :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.ConvexMeasureNs846 ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.ConvexMeasureNs846 κ T b 0 X' y'

namespace ConvexMeasureNs16
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ} {d d' : ℝ}

theorem mono (h : A.ConvexMeasureNs16 S a T b d) (hd : d' ≤ d) : A.ConvexMeasureNs16 S a T b d' := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  exact ⟨X', y', hX, by linarith, hc'⟩

theorem trans (h : A.ConvexMeasureNs16 S a T b d) (h' : A.ConvexMeasureNs16 T b V c d') : A.ConvexMeasureNs16 S a V c (d + d') := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  obtain ⟨X'', y'', hX', hy', prop_fld_290⟩ := h' X' y' hc'
  exact ⟨X'', y'', hX.trans hX', by linarith, prop_fld_290⟩

theorem tensor_liouville_eq_of_matrix_lem (e : ι ≃ κ) (hT : combinatoricsGraphDef_24 e S = T) (hb : ∀ i, b (e i) = a i) : A.ConvexMeasureNs16 S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.tensor_liouville_eq_of_matrix_lem e hT hb⟩

theorem convex_measure_eq_lem_18 : A.ConvexMeasureNs16 (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S T) V) (Sum.elim (Sum.elim a b) c)
    (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  tensor_liouville_eq_of_matrix_lem (Equiv.sumAssoc ι κ μ) matrix_linear_eq_lem_9680 (by rintro ((i | i) | i) <;> rfl)

theorem core_arithmetic_prop_lem_2858 : A.ConvexMeasureNs16 (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 T V)) (Sum.elim a (Sum.elim b c))
    (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  tensor_liouville_eq_of_matrix_lem (Equiv.sumAssoc ι κ μ).symm (matrix_linear_eq_lem_11524 matrix_linear_eq_lem_9680) (by rintro (i | i | i) <;> rfl)

theorem swap : A.ConvexMeasureNs16 (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 T V)) (Sum.elim a (Sum.elim b c))
    (matrix_linear_prop_lem_1388 T (matrix_linear_prop_lem_1388 S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  tensor_liouville_eq_of_matrix_lem (matrixLinearDef_1416 ι κ μ) matrix_linear_eq_lem_1404 (by rintro (i | i | i) <;> rfl)

theorem left (e : ι ≃ κ) (hT : combinatoricsGraphDef_24 e S = T) (hb : ∀ i, b (e i) = a i) :
    A.ConvexMeasureNs16 (matrix_linear_prop_lem_1388 S V) (Sum.elim a c) (matrix_linear_prop_lem_1388 T V) (Sum.elim b c) 0 :=
  tensor_liouville_eq_of_matrix_lem (e.sumCongr (Equiv.refl μ)) (by rw [matrix_linear_eq_lem_11850, hT, matrix_linear_eq_lem_1576])
    (by rintro (i | i); exacts [hb i, rfl])

theorem right (e : ι ≃ κ) (hT : combinatoricsGraphDef_24 e S = T) (hb : ∀ i, b (e i) = a i) :
    A.ConvexMeasureNs16 (matrix_linear_prop_lem_1388 V S) (Sum.elim c a) (matrix_linear_prop_lem_1388 V T) (Sum.elim c b) 0 :=
  tensor_liouville_eq_of_matrix_lem ((Equiv.refl μ).sumCongr e) (by rw [matrix_linear_eq_lem_11850, hT, matrix_linear_eq_lem_1576])
    (by rintro (i | i); exacts [rfl, hb i])

theorem shift (α : ℝ) {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.ConvexMeasureNs16 S a S a' (α * ConvexMeasureNs826.matrixLinearDef_900 S) := fun X y hc => by
  obtain rfl : a' = fun i => a i + α := funext hb
  exact ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem core_arithmetic_prop_of_matrix_log_lem {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.ConvexMeasureNs16 (matrix_linear_prop_lem_1388 (IsAbsExistsPred156 g S) V) (Sum.elim b c) (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S ⊥) V) (Sum.elim (Sum.elim a b) c) (-matrixLogPrimeDef g) :=
  fun X y hc => by
    obtain ⟨X', y', hX, hy, hc'⟩ := hc.core_arithmetic_prop_of_matrix_log_lem hg hab
    exact ⟨X', y', le_self_add.trans hX, by linarith, hc'⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) : A.ConvexMeasureNs16 (matrix_linear_prop_lem_1388 (flat Q) V) (Sum.elim 0 c) (matrix_linear_prop_lem_1388 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := ConvexMeasureNs846.matrix_log_inj_exists_lem (matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : ι ⊕ Empty → ℝ) = Sum.elim (0 : ι → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := hc.core_arithmetic_exists_lem_976 h₀
  refine ⟨X', _, (le_self_add.trans le_self_add).trans hX, by simp, hc'.tensor_liouville_eq_of_matrix_lem
    ((Equiv.refl _).sumCongr ((Equiv.sumComm _ _).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [matrix_linear_eq_lem_11850, matrix_linear_eq_lem_1576, matrix_linear_eq_lem_7504, matrix_linear_eq_lem_9454, matrix_linear_eq_lem_10230]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, i.elim, rfl]

theorem core_arithmetic_eq_lem_20108 (Q : A.M.Sub (ι ⊕ κ)) : A.ConvexMeasureNs16 (matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 Q) V) (Sum.elim 0 c) (matrix_linear_prop_lem_1388 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := ConvexMeasureNs846.matrix_log_inj_exists_lem (matrix_linear_prop_lem_1388 (MatrixLinearNs110.flat Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : κ ⊕ Empty → ℝ) = Sum.elim (0 : κ → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := h₀.core_arithmetic_exists_lem_976 hc
  refine ⟨X', _, le_add_self.trans hX, by simp, hc'.tensor_liouville_eq_of_matrix_lem
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [matrix_linear_eq_lem_11850, matrix_linear_eq_lem_1576, matrix_linear_eq_lem_10230]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, rfl, i.elim]

end ConvexMeasureNs16

theorem core_arithmetic_eq_lem_1212 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) (a : ι → ℝ) (a' : κ → ℝ) :
    A.sumDef_354 (Sum.elim U U') (Sum.elim a a') = A.sumDef_354 U a + A.sumDef_354 U' a' := by
  simp [sumDef_354, Fintype.sum_sum_type]

theorem core_arithmetic_eq_lem_21462 (e : κ ≃ ι) (U : ι → A.M.Sub Unit) (a : ι → ℝ) :
    A.sumDef_354 (U ∘ e) (a ∘ e) = A.sumDef_354 U a :=
  e.sum_comp fun j => a j * ConvexMeasureNs826.matrixLinearDef_900 (U j) + Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 (U j))

theorem core_arithmetic_eq_zero_lem_24 (a : ι → ℝ) : A.sumDef_354 (fun _ => ⊥) a = 0 := by
  simp [sumDef_354, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]

theorem core_arithmetic_eq_zero_lem_354 [IsEmpty ι] (U : ι → A.M.Sub Unit) (a : ι → ℝ) : A.sumDef_354 U a = 0 := by
  simp [sumDef_354]

end MatrixLinearNs110
end PlacedTensorLiouville
