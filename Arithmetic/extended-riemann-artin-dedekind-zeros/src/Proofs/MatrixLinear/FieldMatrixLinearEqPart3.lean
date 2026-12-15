module
public import Proofs.MatrixLinear.FieldSumMemSubmodule

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem matrix_linear_eq_of_matrix_lem_818 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (A : M.Sub ι) :
    A.tensorLiouvilleDef_10 s = (A ⊓ (⊥ : M.Sub ι).tensorLiouvilleDef_10 (1 - s * t)).map t := by
  ext y
  simp only [CoreArithmeticNs170.Sub.matrix_iff_lem_148, CoreArithmeticNs170.Sub.matrix_eq_lem_12, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_comap,
    Submodule.mem_map, Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · intro hy
    refine ⟨arithmeticAction M.W s y, ⟨hy, ?_⟩, ?_⟩
    · rw [matrix_eq_lem_788, core_arithmetic_eq_lem_248, ← core_arithmetic_eq_lem_6568, core_arithmetic_eq_lem_6568 t s, h, core_arithmetic_eq_lem_248, sub_self]
    · rw [core_arithmetic_eq_lem_6568, h, core_arithmetic_eq_lem_248]
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    rw [matrix_eq_lem_788, core_arithmetic_eq_lem_248, sub_eq_zero] at hx0
    rw [core_arithmetic_eq_lem_6568, ← hx0]
    exact hx

theorem MatrixLinearNs1482.matrix_linear_ne_lem_38 {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} (B : MatrixLinearNs1482 T ω f) {κ : Type}
    [Fintype κ] {X : T.Sub (κ × D)} (h : B.ArtinGaloisNs846 X) : T.rel X (B.u κ) ≠ ∞ := by
  obtain ⟨φ, hφ, h_ne_zero_hyp_34⟩ := ((h.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (0 : ℝ))).exists
  have h2 : T.rel (T.tensorPower (-φ) (B.u κ)) (B.u κ) ≠ ∞ := by
    have e := Closed2.convex_measure_eq_lem_4098 φ (T.submodule_lt_lem_10 (-φ) _ (B.core_arithmetic_mem_lem_318 (κ := κ))) (B.core_arithmetic_mem_lem_318 (κ := κ))
    rw [← Closed2.core_arithmetic_eq_lem_15122 _ _ B.core_arithmetic_mem_lem_318, add_neg_cancel, Closed2.convex_measure_mem_lem_46 B.core_arithmetic_mem_lem_318] at e
    rw [← e, (B.pure κ).convex_measure_eq_lem_4098 h_ne_zero_hyp_34]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_lt hφ, h2⟩) (T.convex_measure_le_lem_2974 _ _ _)

namespace CoreArithmeticNs994
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} (h_ne_hyp_174 : CoreArithmeticStableNs T ω f) (B : MatrixLinearNs1482 T ω f)

def IsTendstoNeZeroPred2 (κ : Type) [Fintype κ] : Sublattice (h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ) where
  carrier := {A | h_ne_hyp_174.J κ A ∈ T.C (κ × D) ∧ B.ArtinGaloisNs846 (h_ne_hyp_174.J κ A)}
  supClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [h_ne_hyp_174.core_arithmetic_eq_lem_650]
    exacts [(T.C _).sup_mem hA.1 hA'.1, MatrixLinearNs1482.ArtinGaloisNs846.abs_eq_lem_14 B hA.2 hA'.2]
  infClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [h_ne_hyp_174.core_arithmetic_eq_lem_17202]
    exacts [(T.C _).inf_mem hA.1 hA'.1, MatrixLinearNs1482.ArtinGaloisNs846.mono B hA.2 inf_le_left]

def matrixLinearDef_298 (κ : Type) [Fintype κ] : Sublattice (h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ) where
  carrier := {A | A ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ ∧ T.rel (B.u κ) (h_ne_hyp_174.J κ A) ≠ ∞}
  supClosed' := fun A hA A' hA' => by
    refine ⟨(IsTendstoNeZeroPred2 h_ne_hyp_174 B κ).sup_mem hA.1 hA'.1, ?_⟩
    rw [h_ne_hyp_174.core_arithmetic_eq_lem_650]
    exact ne_top_of_le_ne_top hA.2 (core_arithmetic_le_lem_2124 _ le_sup_left)
  infClosed' := fun A hA A' hA' => by
    refine ⟨(IsTendstoNeZeroPred2 h_ne_hyp_174 B κ).inf_mem hA.1 hA'.1, ?_⟩
    rw [h_ne_hyp_174.core_arithmetic_eq_lem_17202]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩) (core_arithmetic_le_lem_4462 _ _ _)

def matrixLinearDef_270 (r : ℝ) {κ : Type} [Fintype κ] (A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ) : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ := h_ne_hyp_174.IsIdealPrimeIffPred4 (T.tensorPower r (h_ne_hyp_174.J κ A))

variable {h_ne_hyp_174 B}

theorem matrix_linear_eq_lem_8652 {κ : Type} [Fintype κ] {A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ} (hA : A ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ) (r : ℝ) :
    h_ne_hyp_174.J κ (matrixLinearDef_270 h_ne_hyp_174 r A) = T.tensorPower r (h_ne_hyp_174.J κ A) := by
  classical
  exact h_ne_hyp_174.core_arithmetic_eq_lem_3298 (core_arithmetic_prop_lem_2086 hA.1 (h_ne_hyp_174.core_arithmetic_exists_lem_1260 A) r)

theorem matrix_linear_mem_lem_2304 {κ : Type} [Fintype κ] {A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ} (hA : A ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ) (r : ℝ) :
    matrixLinearDef_270 h_ne_hyp_174 r A ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [matrix_linear_eq_lem_8652 hA]
  exacts [T.submodule_lt_lem_10 _ _ hA.1, MatrixLinearNs1482.ArtinGaloisNs846.tensorPower B hA.1 hA.2 r]

theorem matrix_linear_lt_lem_66 (κ : Type) [Fintype κ] : (h_ne_hyp_174.matrixLinearDef_1018 B).pow κ ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [h_ne_hyp_174.matrix_linear_eq_lem_8206]
  exacts [B.core_arithmetic_mem_lem_318, MatrixLinearNs1482.core_arithmetic_eq_lem_15882 B]

theorem matrix_linear_mem_lem_1784 (κ : Type) [Fintype κ] : (h_ne_hyp_174.matrixLinearDef_1018 B).pow κ ∈ matrixLinearDef_298 h_ne_hyp_174 B κ :=
  ⟨matrix_linear_lt_lem_66 κ, by rw [h_ne_hyp_174.matrix_linear_eq_lem_8206, T.convex_measure_eq_zero_lem_766 le_rfl]; exact ENNReal.zero_ne_top⟩

theorem matrix_linear_eq_lem_11894 (κ : Type) [Fintype κ] (r : ℝ) :
    h_ne_hyp_174.J κ (matrixLinearDef_270 h_ne_hyp_174 r ((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ)) = T.tensorPower r (B.u κ) := by
  rw [matrix_linear_eq_lem_8652 (matrix_linear_lt_lem_66 κ), h_ne_hyp_174.matrix_linear_eq_lem_8206]

end CoreArithmeticNs994

end AnalyticZeroFree.Field
