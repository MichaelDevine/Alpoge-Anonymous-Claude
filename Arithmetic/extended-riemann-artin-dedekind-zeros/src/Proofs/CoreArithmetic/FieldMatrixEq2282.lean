module
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart7

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace CoreArithmeticNs994
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} {h_ne_hyp_174 : CoreArithmeticStableNs T ω f} {B : MatrixLinearNs1482 T ω f}

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_eq_lem_2282 (κ : Type) [Fintype κ] : h_ne_hyp_174.J κ ((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ) = B.u κ := h_ne_hyp_174.matrix_linear_eq_lem_8206 B κ

theorem core_arithmetic_eq_of_matrix_lem_774 (t : Matrix κ ι ℤ) (A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub ι) :
    h_ne_hyp_174.J κ (A.map t) = (h_ne_hyp_174.J ι A).map (matrixDef_8 ω (toCoreArithmeticNs16 t)) := h_ne_hyp_174.abs_lt_lem_276 t A

theorem core_arithmetic_eq_of_matrix_lem_828 (t : Matrix κ ι ℤ) (A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ) :
    h_ne_hyp_174.J ι (A.tensorLiouvilleDef_10 t) = (h_ne_hyp_174.J κ A).tensorLiouvilleDef_10 (matrixDef_8 ω (toCoreArithmeticNs16 t)) := h_ne_hyp_174.matrix_fld_28 t A

theorem core_arithmetic_eq_lem_6952 {A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ} (hA : h_ne_hyp_174.J κ A ∈ T.C (κ × D)) (r : ℝ) :
    h_ne_hyp_174.J κ (matrixLinearDef_270 h_ne_hyp_174 r A) = T.tensorPower r (h_ne_hyp_174.J κ A) := by
  classical
  exact h_ne_hyp_174.core_arithmetic_eq_lem_3298 (core_arithmetic_prop_lem_2086 hA (h_ne_hyp_174.core_arithmetic_exists_lem_1260 A) r)

theorem core_arithmetic_le_of_matrix_lem_34 (t : Matrix κ ι ℤ) : B.u ι ≤ (B.u κ).tensorLiouvilleDef_10 (matrixDef_8 ω (toCoreArithmeticNs16 t)) :=
  CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (B.op (toCoreArithmeticNs16 t))

theorem matrix_lt_lem_20 : (⊥ : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ) ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [h_ne_hyp_174.core_arithmetic_eq_lem_368]
  exacts [T.bot_mem' _, MatrixLinearNs1482.core_arithmetic_mem_lem_1276 B]

theorem matrix_lt_lem_144 (t : Matrix κ ι ℤ) : ∀ S ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B ι, S.map t ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [core_arithmetic_eq_of_matrix_lem_774]
  exacts [T.matrix_mem_fld_2 _ _ hS.1, MatrixLinearNs1482.ArtinGaloisNs846.polynomial_rings_le_of_nat_deg_lem B hS.2 (toCoreArithmeticNs16 t)]

theorem core_arithmetic_ne_of_matrix_lem_2 (t : Matrix κ ι ℤ) : ∀ S ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B ι, ∀ S' ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ, S ⊓ S'.tensorLiouvilleDef_10 t ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B ι := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [h_ne_hyp_174.core_arithmetic_eq_lem_17202, core_arithmetic_eq_of_matrix_lem_828]
  exacts [T.convex_measure_prop_of_matrix_lem_4 _ _ hS.1 _ hS'.1, MatrixLinearNs1482.ArtinGaloisNs846.mono B hS.2 inf_le_left]

theorem core_arithmetic_ne_lem_210 (hf : 0 < f) : ∀ A ∈ matrixLinearDef_298 h_ne_hyp_174 B κ,
    h_ne_hyp_174.Q.rel A ((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ) ≠ ∞ ∧ h_ne_hyp_174.Q.rel ((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ) A ≠ ∞ := by
  intro A hA
  rw [h_ne_hyp_174.core_arithmetic_iff_lem_208 hf, h_ne_hyp_174.core_arithmetic_iff_lem_208 hf, matrix_eq_lem_2282]
  exact ⟨B.matrix_linear_ne_lem_38 hA.1.2, hA.2⟩

theorem matrix_mem_lem_214 (t : Matrix κ ι ℤ) : ∀ A ∈ matrixLinearDef_298 h_ne_hyp_174 B ι, ∀ A' ∈ matrixLinearDef_298 h_ne_hyp_174 B κ, A ⊓ A'.tensorLiouvilleDef_10 t ∈ matrixLinearDef_298 h_ne_hyp_174 B ι := by
  intro A hA A' hA'
  refine ⟨core_arithmetic_ne_of_matrix_lem_2 t A hA.1 A' hA'.1, ?_⟩
  rw [h_ne_hyp_174.core_arithmetic_eq_lem_17202, core_arithmetic_eq_of_matrix_lem_828]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, ?_⟩) (core_arithmetic_le_lem_4462 _ _ _)
  exact ne_top_of_le_ne_top hA'.2 ((core_arithmetic_le_lem_4302 (core_arithmetic_le_of_matrix_lem_34 t) _).trans (CoreArithmeticNs3730.matrix_linear_le_of_matrix_lem_42 _ _ _ _))

theorem matrix_mem_lem_268 (t : Matrix κ ι ℤ) : ∀ A ∈ matrixLinearDef_298 h_ne_hyp_174 B ι, ∀ A' ∈ matrixLinearDef_298 h_ne_hyp_174 B κ, A.map t ⊔ A' ∈ matrixLinearDef_298 h_ne_hyp_174 B κ := by
  intro A hA A' hA'
  refine ⟨(IsTendstoNeZeroPred2 h_ne_hyp_174 B κ).sup_mem (matrix_lt_lem_144 t A hA.1) hA'.1, ?_⟩
  rw [h_ne_hyp_174.core_arithmetic_eq_lem_650]
  exact ne_top_of_le_ne_top hA'.2 (core_arithmetic_le_lem_2124 _ le_sup_right)

theorem core_arithmetic_mem_of_matrix_lem_2 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ matrixLinearDef_298 h_ne_hyp_174 B ι, A.map t ∈ matrixLinearDef_298 h_ne_hyp_174 B κ) ∧ ∀ A ∈ matrixLinearDef_298 h_ne_hyp_174 B ι, A.tensorLiouvilleDef_10 s ∈ matrixLinearDef_298 h_ne_hyp_174 B κ := by
  refine ⟨fun A hA => ⟨matrix_lt_lem_144 t A hA.1, ?_⟩, fun A hA => ⟨?_, ?_⟩⟩
  · have hle : (h_ne_hyp_174.matrixLinearDef_1018 B).pow κ ≤ ((h_ne_hyp_174.matrixLinearDef_1018 B).pow ι).map t := by
      calc (h_ne_hyp_174.matrixLinearDef_1018 B).pow κ = ((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ).map (t * s) := by rw [h, CoreArithmeticNs170.Sub.matrix_eq_lem]
        _ = (((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ).map s).map t := (CoreArithmeticNs170.Sub.matrix_eq_lem_46 _ _ _).symm
        _ ≤ ((h_ne_hyp_174.matrixLinearDef_1018 B).pow ι).map t := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (by
          rw [← (h_ne_hyp_174.J ι).le_iff_le, core_arithmetic_eq_of_matrix_lem_774, matrix_eq_lem_2282, matrix_eq_lem_2282]
          exact B.op (toCoreArithmeticNs16 s))
    have h1 := core_arithmetic_le_lem_4302 ((h_ne_hyp_174.J κ).monotone hle) (h_ne_hyp_174.J κ (A.map t))
    rw [matrix_eq_lem_2282, core_arithmetic_eq_of_matrix_lem_774, core_arithmetic_eq_of_matrix_lem_774, matrix_eq_lem_2282] at h1
    rw [core_arithmetic_eq_of_matrix_lem_774]
    exact ne_top_of_le_ne_top hA.2 (h1.trans (CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _))
  · rw [matrix_linear_eq_of_matrix_lem_818 h]
    exact matrix_lt_lem_144 t _ (core_arithmetic_ne_of_matrix_lem_2 _ A hA.1 ⊥ matrix_lt_lem_20)
  · rw [core_arithmetic_eq_of_matrix_lem_828]
    exact ne_top_of_le_ne_top hA.2 ((core_arithmetic_le_lem_4302 (core_arithmetic_le_of_matrix_lem_34 s) _).trans (CoreArithmeticNs3730.matrix_linear_le_of_matrix_lem_42 _ _ _ _))

theorem core_arithmetic_le_lem_1178 (κ : Type) [Fintype κ] : matrixLinearDef_298 h_ne_hyp_174 B κ ≤ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ := fun _ hA => hA.1

theorem core_arithmetic_le_lem_6030 (t : ℝ) (ht : 0 ≤ t) : ∀ S ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ, matrixLinearDef_270 h_ne_hyp_174 t S ≤ S := by
  intro S hS
  rw [← (h_ne_hyp_174.J κ).le_iff_le, matrix_linear_eq_lem_8652 hS]
  exact T.polynomial_rings_le_lem_388 t ht _ hS.1

theorem core_arithmetic_mem_lem_590 (t φ : ℝ) : ∀ S ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ, matrixLinearDef_270 h_ne_hyp_174 t S ⊔ matrixLinearDef_270 h_ne_hyp_174 φ ((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ) =
    matrixLinearDef_270 h_ne_hyp_174 t (S ⊔ matrixLinearDef_270 h_ne_hyp_174 (φ - t) ((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ)) := by
  intro S hS
  have ho := matrix_linear_lt_lem_66 (h_ne_hyp_174 := h_ne_hyp_174) (B := B) κ
  have hs : S ⊔ matrixLinearDef_270 h_ne_hyp_174 (φ - t) ((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ) ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ := (IsTendstoNeZeroPred2 h_ne_hyp_174 B κ).sup_mem hS (matrix_linear_mem_lem_2304 ho _)
  apply (h_ne_hyp_174.J κ).injective
  rw [h_ne_hyp_174.core_arithmetic_eq_lem_650, matrix_linear_eq_lem_8652 hS, matrix_linear_eq_lem_8652 ho, matrix_linear_eq_lem_8652 hs, h_ne_hyp_174.core_arithmetic_eq_lem_650, matrix_linear_eq_lem_8652 ho, matrix_eq_lem_2282,
    Closed2.convex_measure_eq_lem_2176 _ hS.1 (T.submodule_lt_lem_10 _ _ B.core_arithmetic_mem_lem_318), ← Closed2.core_arithmetic_eq_lem_15122 _ _ B.core_arithmetic_mem_lem_318, add_sub_cancel]

theorem core_arithmetic_mem_lem_276 (φ : ℝ) : ∀ S ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ, S ⊔ matrixLinearDef_270 h_ne_hyp_174 φ ((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ) ∈ matrixLinearDef_298 h_ne_hyp_174 B κ := by
  intro S hS
  refine ⟨(IsTendstoNeZeroPred2 h_ne_hyp_174 B κ).sup_mem hS (matrix_linear_mem_lem_2304 (matrix_linear_lt_lem_66 κ) _), ?_⟩
  rw [h_ne_hyp_174.core_arithmetic_eq_lem_650, matrix_linear_eq_lem_11894]
  exact ne_top_of_le_ne_top (abs_ne_lem_64 φ) (core_arithmetic_le_lem_2124 _ le_sup_right)

theorem core_arithmetic_eq_lem_10330 (r : ℝ) {A A' : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ} (hA : A ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ) (hA' : A' ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ) :
    matrixLinearDef_270 h_ne_hyp_174 r (A ⊔ A') = matrixLinearDef_270 h_ne_hyp_174 r A ⊔ matrixLinearDef_270 h_ne_hyp_174 r A' := by
  apply (h_ne_hyp_174.J κ).injective
  rw [matrix_linear_eq_lem_8652 ((IsTendstoNeZeroPred2 h_ne_hyp_174 B κ).sup_mem hA hA'), h_ne_hyp_174.core_arithmetic_eq_lem_650, h_ne_hyp_174.core_arithmetic_eq_lem_650, matrix_linear_eq_lem_8652 hA, matrix_linear_eq_lem_8652 hA', Closed2.convex_measure_eq_lem_2176 _ hA.1 hA'.1]

theorem core_arithmetic_eq_of_matrix_lem_506 (r : ℝ) (t : Matrix κ ι ℤ) {A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub ι} (hA : A ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B ι) :
    matrixLinearDef_270 h_ne_hyp_174 r (A.map t) = (matrixLinearDef_270 h_ne_hyp_174 r A).map t := by
  apply (h_ne_hyp_174.J κ).injective
  rw [matrix_linear_eq_lem_8652 (matrix_lt_lem_144 t A hA), core_arithmetic_eq_of_matrix_lem_774, core_arithmetic_eq_of_matrix_lem_774, matrix_linear_eq_lem_8652 hA, Closed2.convex_measure_eq_of_matrix_lem_154 _ _ hA.1]

theorem core_arithmetic_eq_of_matrix_lem_514 (r : ℝ) (t : Matrix κ ι ℤ) {A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub ι} (hA : A ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B ι)
    {A' : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ} (hA' : A' ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ) :
    matrixLinearDef_270 h_ne_hyp_174 r (A ⊓ A'.tensorLiouvilleDef_10 t) = matrixLinearDef_270 h_ne_hyp_174 r A ⊓ (matrixLinearDef_270 h_ne_hyp_174 r A').tensorLiouvilleDef_10 t := by
  apply (h_ne_hyp_174.J ι).injective
  rw [matrix_linear_eq_lem_8652 (core_arithmetic_ne_of_matrix_lem_2 t A hA A' hA'), h_ne_hyp_174.core_arithmetic_eq_lem_17202, h_ne_hyp_174.core_arithmetic_eq_lem_17202, core_arithmetic_eq_of_matrix_lem_828, core_arithmetic_eq_of_matrix_lem_828, matrix_linear_eq_lem_8652 hA, matrix_linear_eq_lem_8652 hA',
    Closed2.convex_measure_eq_of_matrix_lem_60 _ _ hA.1 hA'.1]

theorem matrix_mem_lem_202 (r : ℝ) : matrixLinearDef_270 h_ne_hyp_174 r (⊥ : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ) = ⊥ := by
  apply (h_ne_hyp_174.J κ).injective
  rw [core_arithmetic_eq_lem_6952 (by rw [h_ne_hyp_174.core_arithmetic_eq_lem_368]; exact T.bot_mem' _), h_ne_hyp_174.core_arithmetic_eq_lem_368, Closed2.convex_measure_mem_lem_446]

theorem core_arithmetic_eq_of_matrix_lem_704 [DecidableEq ι] [DecidableEq κ] (r : ℝ) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : t * s = 1) {A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub ι} (hA : A ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B ι) :
    matrixLinearDef_270 h_ne_hyp_174 r (A.tensorLiouvilleDef_10 s) = (matrixLinearDef_270 h_ne_hyp_174 r A).tensorLiouvilleDef_10 s := by
  rw [matrix_linear_eq_of_matrix_lem_818 h, matrix_linear_eq_of_matrix_lem_818 h, core_arithmetic_eq_of_matrix_lem_506 r t (core_arithmetic_ne_of_matrix_lem_2 _ A hA ⊥ matrix_lt_lem_20),
    core_arithmetic_eq_of_matrix_lem_514 r _ hA matrix_lt_lem_20, matrix_mem_lem_202]

theorem core_arithmetic_eq_lem_10306 (r : ℝ) {A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub ι} (hA : A ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B ι) {A' : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ}
    (hA' : A' ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ) : matrixLinearDef_270 h_ne_hyp_174 r (A.convex_measure_eq_lem_4092 A') = (matrixLinearDef_270 h_ne_hyp_174 r A).convex_measure_eq_lem_4092 (matrixLinearDef_270 h_ne_hyp_174 r A') := by
  classical
  have hC : h_ne_hyp_174.J (ι ⊕ κ) (A.convex_measure_eq_lem_4092 A') ∈ T.C ((ι ⊕ κ) × D) := by
    rw [h_ne_hyp_174.prop_fld_1868]
    exact T.matrix_mem_fld_2 _ _ (T.prop_fld_1370 _ hA.1 _ hA'.1)
  apply (h_ne_hyp_174.J (ι ⊕ κ)).injective
  rw [core_arithmetic_eq_lem_6952 hC, h_ne_hyp_174.prop_fld_1868, h_ne_hyp_174.prop_fld_1868, matrix_linear_eq_lem_8652 hA, matrix_linear_eq_lem_8652 hA',
    Closed2.convex_measure_eq_of_matrix_lem_154 _ _ (T.prop_fld_1370 _ hA.1 _ hA'.1), Closed2.convex_measure_eq_lem_2482 _ hA.1 hA'.1]

theorem core_arithmetic_eq_lem_16032 (s t : ℝ) (κ : Type) [Fintype κ] (A : matrixLinearDef_298 h_ne_hyp_174 B κ) :
    coreArithmeticDef_716 h_ne_hyp_174 B (s + t) κ A = coreArithmeticDef_716 h_ne_hyp_174 B s κ (coreArithmeticDef_716 h_ne_hyp_174 B t κ A) := by
  apply Subtype.ext
  rw [core_arithmetic_eq_lem_10624, core_arithmetic_eq_lem_10624, core_arithmetic_eq_lem_10624, neg_add, core_arithmetic_eq_lem_9054 _ _ A.2.1]

theorem core_arithmetic_eq_lem_23208 (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (A A' : matrixLinearDef_298 h_ne_hyp_174 B κ) :
    h_ne_hyp_174.Q.rel (coreArithmeticDef_716 h_ne_hyp_174 B s κ A).1 (coreArithmeticDef_716 h_ne_hyp_174 B s κ A').1 = h_ne_hyp_174.Q.rel A.1 A'.1 := by
  rw [core_arithmetic_eq_lem_10624, core_arithmetic_eq_lem_10624, h_ne_hyp_174.tensor_liouville_eq_of_matrix_lem_4 hf, h_ne_hyp_174.tensor_liouville_eq_of_matrix_lem_4 hf, matrix_linear_eq_lem_8652 A.2.1, matrix_linear_eq_lem_8652 A'.2.1,
    Closed2.convex_measure_eq_lem_4098 _ A.2.1.1 A'.2.1.1]

theorem card_le_lem_884 (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (hs : 0 ≤ s) :
    (h_ne_hyp_174.matrixLinearDef_1018 B).pow κ ≤ (coreArithmeticDef_716 h_ne_hyp_174 B s κ ⟨_, matrix_linear_mem_lem_1784 κ⟩).1 ∧
    h_ne_hyp_174.Q.rel (coreArithmeticDef_716 h_ne_hyp_174 B s κ ⟨_, matrix_linear_mem_lem_1784 κ⟩).1 ((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ) = ENNReal.ofReal (s * Fintype.card κ) := by
  rw [core_arithmetic_eq_lem_10624]
  have hm : T.tensorPower (-s) (B.u κ) ∈ T.C (κ × D) := T.submodule_lt_lem_10 _ _ B.core_arithmetic_mem_lem_318
  have e : B.u κ = T.tensorPower s (T.tensorPower (-s) (B.u κ)) := by
    rw [← Closed2.core_arithmetic_eq_lem_15122 _ _ B.core_arithmetic_mem_lem_318, add_neg_cancel, Closed2.convex_measure_mem_lem_46 B.core_arithmetic_mem_lem_318]
  refine ⟨?_, ?_⟩
  · rw [← (h_ne_hyp_174.J κ).le_iff_le, matrix_linear_eq_lem_11894, matrix_eq_lem_2282]
    calc B.u κ = T.tensorPower s (T.tensorPower (-s) (B.u κ)) := e
      _ ≤ T.tensorPower (-s) (B.u κ) := T.polynomial_rings_le_lem_388 s hs _ hm
  · rw [h_ne_hyp_174.tensor_liouville_eq_of_matrix_lem_4 hf, matrix_linear_eq_lem_11894, matrix_eq_lem_2282]
    have e2 : T.rel (T.tensorPower (-s) (B.u κ)) (B.u κ) = T.rel (B.u κ) (T.tensorPower s (B.u κ)) := by
      rw [← Closed2.convex_measure_eq_lem_4098 s hm B.core_arithmetic_mem_lem_318, ← e]
    rw [e2, (B.pure κ).convex_measure_eq_lem_4098 hs, B.rk]
    have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    rw [show s * ((f : ℝ) * (Fintype.card κ : ℝ)) = (f : ℝ) * (s * Fintype.card κ) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

end CoreArithmeticNs994

end AnalyticZeroFree.Field
