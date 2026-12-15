module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1812
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart3
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs786
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : CoreArithmeticNs170.{u} R}

theorem convex_measure_eq_lem_2866 (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (matrixDef_76 R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => core_arithmetic_iff_lem_32.2 (submodule_iff_lem_6.1 hx j))
    (core_arithmetic_le_of_matrix_sum_lem _ _ (core_arithmetic_eq_of_sum_lem R ι) fun j =>
      Finset.le_sup (f := fun j : ι => U.map (matrixDef_76 R fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [matrix_mem_lem_262] using sum_le_of_matrix_lem_28 (matrixDef_76 R fun _ : Unit => j).transpose U

theorem matrix_eq_lem_1318 [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.convex_measure_eq_lem_4092 B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← matrix_eq_lem_624, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.matrix_eq_lem]

theorem matrix_eq_lem_180 (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (Matrix.fromCols v v') U = submodule_abs_le_of_matrix_lem v (fun i => U (.inl i)) ⊔ submodule_abs_le_of_matrix_lem v' fun i => U (.inr i) := by
  classical
  simp only [submodule_abs_le_of_matrix_lem, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem core_arithmetic_prop_of_matrix_lem_128 (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (submodule_abs_le_of_matrix_lem v fun i => U i ⊔ V i) = submodule_abs_le_of_matrix_lem v U ⊔ submodule_abs_le_of_matrix_lem v V := by
  simp only [submodule_abs_le_of_matrix_lem, suppSumDef, Sub.core_arithmetic_prop_of_matrix_lem_2]
  exact Finset.sup_sup

theorem matrix_le_lem_28 (v : ι → R) (U : M.Sub Unit) : U.suppSumDef v ≤ U.pow ι := by
  have h := sum_le_of_matrix_lem_28 (Matrix.of fun i (_ : Unit) => v i) U
  rwa [matrix_mem_lem_262] at h

omit [Fintype ι] in
theorem matrix_eq_lem_1648 [DecidableEq ι] {v : Matrix ι κ R} : CoreArithmeticEvalNs v ↔ ∃ s : Matrix κ ι R, v * s = 1 := by
  refine exists_congr fun s => ?_
  simp only [← Matrix.ext_iff, Matrix.one_apply]
  congr!

theorem matrix_eq_lem_1922 [DecidableEq ι] (t : Matrix ι κ R) : CoreArithmeticEvalNs (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  matrix_eq_lem_1648.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : ConvexMeasureNs1682.{u} R}

theorem core_arithmetic_ne_of_matrix_lem (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin _ A.2).1, (N.fin _ B.2).2⟩) (N.convex_measure_le_lem_2974 _ _ _)

theorem core_arithmetic_eq_lem_10086 (A B : N.L ι) : (N.rel A.1 B.1).toReal = ConvexMeasureNs2062.rel A B := by
  let O : N.L ι := ⟨_, N.matrix_mem_lem_52 ι⟩
  let C := A ⊓ B
  have h₁ : N.rel A.1 C.1 + N.rel C.1 O.1 = N.rel A.1 O.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.prop_fld_2318 C.1, ← N.prop_fld_2318 A.1 O.1]
    exact (N.rel_add inf_le_left inf_le_left).symm.trans
      (N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_left)
  have h₂ : N.rel O.1 C.1 = N.rel O.1 A.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.prop_fld_2318 O.1 C.1, ← N.prop_fld_2318 O.1 A.1, inf_comm O.1, inf_comm O.1]
    exact N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_right
  have h₁' := congrArg ENNReal.toReal h₁
  have h₂' := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add (core_arithmetic_ne_of_matrix_lem _ _) (core_arithmetic_ne_of_matrix_lem _ _)] at h₁' h₂'
  rw [ENNReal.toReal_add (core_arithmetic_ne_of_matrix_lem _ _) (core_arithmetic_ne_of_matrix_lem _ _)] at h₁'
  rw [← N.prop_fld_2318]
  change (N.rel A.1 C.1).toReal = (N.rel A.1 O.1).toReal - (N.rel O.1 A.1).toReal -
    ((N.rel C.1 O.1).toReal - (N.rel O.1 C.1).toReal)
  linarith

theorem tendsto_exists_lem_68 (A B : N.L ι) : ENNReal.ofReal (ConvexMeasureNs2062.convexMeasureDef_34 A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [ConvexMeasureNs2062.convex_measure_le_lem_906, ← core_arithmetic_eq_lem_10086, ← core_arithmetic_eq_lem_10086, ← ENNReal.toReal_add (core_arithmetic_ne_of_matrix_lem _ _) (core_arithmetic_ne_of_matrix_lem _ _),
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨core_arithmetic_ne_of_matrix_lem _ _, core_arithmetic_ne_of_matrix_lem _ _⟩)]

theorem tendsto_eq_lem_416 (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := ConvexMeasureNs2062.tendsto_eq_lem_416 a fun ε hε => by
    obtain ⟨k, hk⟩ := h (.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨k, fun m hm n hn => (ENNReal.ofReal_lt_ofReal_iff hε).1 (tendsto_exists_lem_68 (a m) (a n) ▸ hk m hm n hn)⟩
  exact ⟨b, by simpa only [tendsto_exists_lem_68, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb⟩

theorem convex_measure_exists_lem_48 {a : ℕ → N.toCoreArithmeticNs170.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := N.complete.down a anti
    (ne_top_of_le_ne_top (core_arithmetic_ne_of_matrix_lem ⟨_, ha 0⟩ c) (iSup_le fun n => N.convex_measure_le_lem_3936 _ (hc n)))
  exact ⟨b, N.closed a b ha (by simpa only [hb, add_zero] using hb'), fun n => N.strict (hb n), hb'⟩

theorem convex_measure_eq_lem_4136 (A : N.L ι) : N.shift 0 ι A = A := ConvexMeasureNs1242.convex_measure_eq_lem_4136 A

def coreArithmeticDef_1892 (N : ConvexMeasureNs1682.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.matrix_mem_lem_52 ι⟩

@[simp] theorem core_arithmetic_mem_lem_768 (φ : ℝ) : (coreArithmeticDef_1892 N φ ι).1 = N.convexMeasureDef_204 φ ι := rfl

theorem core_arithmetic_mem_lem_930 (φ : ℝ) : N.convexMeasureDef_204 φ ι ∈ N.L ι := (coreArithmeticDef_1892 N φ ι).2

theorem core_arithmetic_eq_lem_11204 : N.convexMeasureDef_204 0 ι = N.o.pow ι := by rw [ConvexMeasureNs1682.convexMeasureDef_204, neg_zero, convex_measure_eq_lem_4136]

theorem core_arithmetic_eq_lem_11690 (s φ : ℝ) : N.shift s ι (coreArithmeticDef_1892 N φ ι) = coreArithmeticDef_1892 N (φ - s) ι := by
  rw [coreArithmeticDef_1892, coreArithmeticDef_1892, ← N.shift_add, neg_sub, sub_eq_add_neg]

theorem core_arithmetic_eq_lem_3852 : Antitone fun φ => N.convexMeasureDef_204 φ ι := fun φ φ' h => by
  have := (N.shift (-φ') ι).monotone (show (⟨_, N.matrix_mem_lem_52 ι⟩ : N.L ι) ≤ N.shift (φ' - φ) ι ⟨_, N.matrix_mem_lem_52 ι⟩ from
    (N.prop_fld_1018 (φ' - φ) ι (sub_nonneg.2 h)).1)
  rwa [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this

theorem core_arithmetic_le_of_matrix_lem_64 (t : Matrix κ ι R) (φ : ℝ) : (N.convexMeasureDef_204 φ ι).map t ≤ N.convexMeasureDef_204 φ κ := by
  have h := N.linear_recurrence_eq_lem_956 (-φ) t ⟨_, N.matrix_mem_lem_52 ι⟩ ⟨_, N.matrix_mem_lem_52 κ⟩
  simp only [sup_eq_right.2 (sum_le_of_matrix_lem_28 t N.o)] at h
  exact le_sup_left.trans h.ge

theorem core_arithmetic_eq_lem_2274 (φ : ℝ) : (N.convexMeasureDef_204 φ Unit).pow ι = N.convexMeasureDef_204 φ ι := by
  refine le_antisymm ?_ fun x hx => submodule_iff_lem_6.2 fun j => ?_
  · rw [convex_measure_eq_lem_2866]
    exact Finset.sup_le fun j _ => core_arithmetic_le_of_matrix_lem_64 _ φ
  · exact core_arithmetic_iff_lem_32.1 (matrix_iff_lem_18.1 (core_arithmetic_le_of_matrix_lem_64 (matrixDef_76 R fun _ : Unit => j) φ) hx)

theorem core_arithmetic_eq_lem_7198 (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ coreArithmeticDef_1892 N φ ι)).1 = (N.shift s ι A).1 ⊔ N.convexMeasureDef_204 (φ - s) ι := by
  rw [OrderIso.map_sup, core_arithmetic_eq_lem_11690]
  rfl

end PlacedTensorLiouville.CoreArithmeticNs786
