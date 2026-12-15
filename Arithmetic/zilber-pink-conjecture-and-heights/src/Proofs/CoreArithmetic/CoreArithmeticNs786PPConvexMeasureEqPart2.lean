module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1812
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart13
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11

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
  refine le_antisymm ?_ (Finset.sup_le fun j _ => by
    simpa only [matrix_mem_lem_262] using sum_le_of_matrix_lem_28 (matrixDef_76 R fun _ : Unit => j).transpose U)
  have h : U.pow ι ≤ Finset.univ.inf fun j : ι => U.tensorLiouvilleDef_10 (matrixDef_76 R fun _ : Unit => j) :=
    fun x hx => core_arithmetic_iff_lem_1006.2 fun j _ => core_arithmetic_iff_lem_32.2 (submodule_iff_lem_6.1 hx j)
  exact h.trans (core_arithmetic_le_of_matrix_sum_lem _ _ (core_arithmetic_eq_of_sum_lem R ι) fun j =>
    Finset.le_sup (f := fun j : ι => U.map (matrixDef_76 R fun _ : Unit => j).transpose) (Finset.mem_univ j))

theorem matrix_eq_lem_1318 [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.convex_measure_eq_lem_4092 B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← matrix_eq_lem_624, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.matrix_eq_lem]

theorem matrix_eq_lem_180 (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (Matrix.fromCols v v') U = submodule_abs_le_of_matrix_lem v (fun i => U (.inl i)) ⊔ submodule_abs_le_of_matrix_lem v' fun i => U (.inr i) := by
  delta Sub.submodule_abs_le_of_matrix_lem
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem core_arithmetic_prop_of_matrix_lem_128 (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (submodule_abs_le_of_matrix_lem v fun i => U i ⊔ V i) = submodule_abs_le_of_matrix_lem v U ⊔ submodule_abs_le_of_matrix_lem v V := by
  delta Sub.submodule_abs_le_of_matrix_lem
  simp only [suppSumDef, Sub.core_arithmetic_prop_of_matrix_lem_2]
  exact Finset.sup_sup (f := fun i => (U i).map (Matrix.of fun j (_ : Unit) => v j i))
    (g := fun i => (V i).map (Matrix.of fun j (_ : Unit) => v j i))

theorem matrix_le_lem_28 (v : ι → R) (U : M.Sub Unit) : U.suppSumDef v ≤ U.pow ι := by
  have h := sum_le_of_matrix_lem_28 (Matrix.of fun i (_ : Unit) => v i) U
  rwa [matrix_mem_lem_262] at h

omit [Fintype ι] in
theorem matrix_eq_lem_1648 [DecidableEq ι] {v : Matrix ι κ R} : CoreArithmeticEvalNs v ↔ ∃ s : Matrix κ ι R, v * s = 1 :=
  exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => by rw [h, Matrix.one_apply]; congr,
    fun h j j' => by rw [h, Matrix.one_apply]; congr⟩

theorem matrix_eq_lem_1922 [DecidableEq ι] (t : Matrix ι κ R) : CoreArithmeticEvalNs (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  matrix_eq_lem_1648.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : ConvexMeasureNs1682.{u} R}

theorem core_arithmetic_ne_of_matrix_lem (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem A B

private theorem core_arithmetic_le_lem_5368 (A B : N.L ι) : 0 ≤ ConvexMeasureNs2062.rel A B :=
  sub_nonneg.2 (ConvexMeasureNs2062.strict.monotone inf_le_left)

theorem core_arithmetic_eq_lem_10086 (A B : N.L ι) : (N.rel A.1 B.1).toReal = ConvexMeasureNs2062.rel A B := by
  rw [ConvexMeasureNs1682.convex_measure_eq_lem_6992, ENNReal.toReal_ofReal (core_arithmetic_le_lem_5368 A B)]

theorem tendsto_exists_lem_68 (A B : N.L ι) : ENNReal.ofReal (ConvexMeasureNs2062.convexMeasureDef_34 A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [ConvexMeasureNs1682.convex_measure_eq_lem_6992, ConvexMeasureNs1682.convex_measure_eq_lem_6992, ← ENNReal.ofReal_add (core_arithmetic_le_lem_5368 A B) (core_arithmetic_le_lem_5368 B A)]
  congr 1
  have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 A B
  simp only [ConvexMeasureNs2062.convexMeasureDef_34, ConvexMeasureNs2062.rel, inf_comm B A]
  linarith

theorem tendsto_eq_lem_416 (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := N.complete.tendsto_eq_lem_416 (fun n => (a n).1) fun ε hε => (h ε hε).imp
    fun _ hk m hm n hn => (le_self_add).trans (hk m hm n hn).le
  exact ⟨⟨B, N.closed _ B (fun n => (a n).2) hB⟩, hB⟩

theorem convex_measure_exists_lem_48 {a : ℕ → N.toCoreArithmeticNs170.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := N.complete.down a anti (ne_top_of_le_ne_top (ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem ⟨a 0, ha 0⟩ c)
    (iSup_le fun n => N.convex_measure_le_lem_3936 _ (hc n)))
  exact ⟨B, N.closed a B ha (by simpa only [h0, add_zero] using hB), fun n => N.strict (h0 n), hB⟩

theorem convex_measure_eq_lem_4136 (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, zero_add])

def coreArithmeticDef_1892 (N : ConvexMeasureNs1682.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.matrix_mem_lem_52 ι⟩

@[simp] theorem core_arithmetic_mem_lem_768 (φ : ℝ) : (coreArithmeticDef_1892 N φ ι).1 = N.convexMeasureDef_204 φ ι := rfl

theorem core_arithmetic_mem_lem_930 (φ : ℝ) : N.convexMeasureDef_204 φ ι ∈ N.L ι := (coreArithmeticDef_1892 N φ ι).2

theorem core_arithmetic_eq_lem_11204 : N.convexMeasureDef_204 0 ι = N.o.pow ι := by
  delta ConvexMeasureNs1682.convexMeasureDef_204
  rw [neg_zero, convex_measure_eq_lem_4136]

theorem core_arithmetic_eq_lem_11690 (s φ : ℝ) : N.shift s ι (coreArithmeticDef_1892 N φ ι) = coreArithmeticDef_1892 N (φ - s) ι := by
  rw [coreArithmeticDef_1892, coreArithmeticDef_1892, ← N.shift_add, show s + -φ = -(φ - s) by ring]

theorem core_arithmetic_eq_lem_3852 : Antitone fun φ => N.convexMeasureDef_204 φ ι := fun φ φ' h => by
  have e : N.shift (-φ) ι ⟨_, N.matrix_mem_lem_52 ι⟩ = N.shift (-φ') ι (N.shift (φ' - φ) ι ⟨_, N.matrix_mem_lem_52 ι⟩) := by
    rw [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring]
  show (N.shift (-φ') ι ⟨_, N.matrix_mem_lem_52 ι⟩).1 ≤ (N.shift (-φ) ι ⟨_, N.matrix_mem_lem_52 ι⟩).1
  rw [e]
  exact (N.shift (-φ') ι).monotone (N.prop_fld_1018 _ ι (sub_nonneg.2 h)).1

theorem core_arithmetic_le_of_matrix_lem_64 (t : Matrix κ ι R) (φ : ℝ) : (N.convexMeasureDef_204 φ ι).map t ≤ N.convexMeasureDef_204 φ κ := by
  have h := N.linear_recurrence_eq_lem_956 (-φ) t ⟨_, N.matrix_mem_lem_52 ι⟩ ⟨_, N.matrix_mem_lem_52 κ⟩
  simp only [sup_eq_right.2 (sum_le_of_matrix_lem_28 t N.o)] at h
  delta ConvexMeasureNs1682.convexMeasureDef_204
  rw [h]
  exact le_sup_left

theorem core_arithmetic_eq_lem_2274 (φ : ℝ) : (N.convexMeasureDef_204 φ Unit).pow ι = N.convexMeasureDef_204 φ ι := by
  refine le_antisymm ?_ fun x hx => submodule_iff_lem_6.2 fun j => ?_
  · rw [convex_measure_eq_lem_2866]
    exact Finset.sup_le fun j _ => core_arithmetic_le_of_matrix_lem_64 _ φ
  · have := core_arithmetic_le_of_matrix_lem_64 (matrixDef_76 R fun _ : Unit => j) φ ⟨x, hx, rfl⟩
    rwa [core_arithmetic_iff_lem_188] at this

theorem core_arithmetic_eq_lem_7198 (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ coreArithmeticDef_1892 N φ ι)).1 = (N.shift s ι A).1 ⊔ N.convexMeasureDef_204 (φ - s) ι := by
  rw [(N.shift s ι).map_sup, Sublattice.coe_sup, core_arithmetic_eq_lem_11690, core_arithmetic_mem_lem_768]

end PlacedTensorLiouville.CoreArithmeticNs786
