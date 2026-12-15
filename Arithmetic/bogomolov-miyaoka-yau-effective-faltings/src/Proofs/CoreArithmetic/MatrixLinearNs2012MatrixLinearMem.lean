import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.CoreArithmetic.CoreArithmeticNs50WittSubspaceMem

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V IsLocalRing

namespace CoreArithmeticNs366
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem matrix_linear_mem_lem_400 {U : ValuationSubring L} (hf : f ∈ U) : gen W.toSubring {f} ≤ core_arithmetic_eq_lem_236 W f U := fun x hx =>
  Subring.subset_closure ⟨f, .inl rfl, hf, 1, one_mem _, map_one _, by
    rw [one_mul]
    exact core_arithmetic_iff_lem_894.2 (isIntegral_algebraMap (R := gen W.toSubring {f}) (x := ⟨x, hx⟩))⟩

theorem core_arithmetic_eq_lem_23094 [IsAlgClosed K] [CoreArithmeticNs2252 K L] (P : CoreArithmeticNs226 K L) (a : K) (h : P.1 (f - algebraMap K L a) ≤ 1) :
    convexMeasureDef_242 P f = convexMeasureDef_242 P (f - algebraMap K L a) := by
  have e : P.ev f = a + P.ev (f - algebraMap K L a) := P.mvpoly_poly_eq_lem_994 (by
    rw [map_add, ← sub_sub]
    exact P.schemes_curves_le_lem_178 h)
  rw [convexMeasureDef_242, e, map_add, ← sub_sub]

end CoreArithmeticNs366

theorem core_arithmetic_eq_lem_16676 (h : WittSubspaceStruct20) : MatrixLinearNs2012.IsWittSubspaceIffPred := by
  intro K L _ _ _ _ _ _ W hW f m Q ν core_arithmetic_prop_of_prime_lem_8 i
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, hV, hb, hs⟩ := h.basic K L W hW
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q ν
  have on := ν.prop_fld_576 i
  have lw := h.val_fld_5898 K L W hW f ν.tr
  have lb := lw _ (hb (ν.core_arithmetic_eq_lem_14220 i)).1
  have hQ : IsConvexMeasureEventuallyPred28 ν i (Q i) := (ν.centre i).symm
  have only : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b.core_arithmetic_eq_lem_236 f = wittSubspaceDef_1042 ν i → b = ν.core_arithmetic_eq_lem_14220 i := fun b val_fld_6358 e =>
    by_contra fun ne => ν.off i (huniq _ b on val_fld_6358 e.symm (Ne.symm ne)).1
  have coreArithmeticDef_2492 : ∀ z ∈ wittSubspaceDef_1042 ν i, z ∈ (ν.core_arithmetic_eq_lem_14220 i).1.V ∧ (ν.core_arithmetic_eq_lem_14220 i).2.1 ((ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef z) ≤ 1 := fun z hz =>
    ((hb _).2 z).2.1.1 (lb.2.2.1 hz)
  have matrix_linear_mem_lem_2048 : ∀ P, IsConvexMeasureEventuallyPred28 ν i P → ∀ z ∈ wittSubspaceDef_1042 ν i, P.1 z ≤ 1 ∧ P.ev z ∈ W := fun P e z hz =>
    ((hs P).2 z).2.1.1 ((lw _ (hs P).1).2.2.1 (e.ge hz))
  have small : ∀ P, IsConvexMeasureEventuallyPred28 ν i P → ∀ z ∈ wittSubspaceDef_1042 ν i,
      (W.valuation (P.ev z) < 1 ↔ (ν.core_arithmetic_eq_lem_14220 i).2.1 ((ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef z) < 1) := fun P e z hz =>
    ⟨fun s => (((hb _).2 z).2.2.1 ((((lw _ (hs P).1).2.2.2.2.2.2.2.1 _ (hb _).1).1 e z (e.ge hz)).2
      (((hs P).2 z).2.2.2 ⟨(matrix_linear_mem_lem_2048 P e z hz).1, s⟩))).2,
    fun s => (((hs P).2 z).2.2.1 (((lb.2.2.2.2.2.2.2.1 _ (hs P).1).1 e.symm z hz).2
      (((hb _).2 z).2.2.2 ⟨(coreArithmeticDef_2492 z hz).1, s⟩))).2⟩
  have matrix_linear_le_lem_170 : ∀ z, z ∈ wittSubspaceDef_1042 ν i ↔ z ∈ (ν.core_arithmetic_eq_lem_14220 i).1.V ∧ ∀ P : CoreArithmeticNs226 K L, IsConvexMeasureEventuallyPred28 ν i P → P.1 z ≤ 1 := fun z =>
    ⟨fun hz => ⟨(coreArithmeticDef_2492 z hz).1, fun P e => (matrix_linear_mem_lem_2048 P e z hz).1⟩, fun hz =>
      h.locality K L W hW f ν.tr _ (hb (ν.core_arithmetic_eq_lem_14220 i)).1 ((hb _).2 f).1 z (fun b val_fld_6358 e => only b val_fld_6358 e ▸ hz.1) hz.2⟩
  obtain ⟨a, a1, o⟩ := core_arithmetic_prop_of_prime_lem_8.1 (ν.core_arithmetic_eq_lem_14220 i) (.inr ⟨i, rfl⟩)
  have convexMeasureDef_756 : a ∈ W := (W.valuation_le_one_iff _).1 a1.le
  have abelianHeightsDef_526 : (ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef (f - algebraMap K L a) ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at o
  have lt : (ν.core_arithmetic_eq_lem_14220 i).2.1 ((ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef (f - algebraMap K L a)) < 1 := (CoreArithmeticNs226.val_lt_lem_2 _ abelianHeightsDef_526).1 (by omega)
  have polynomial_rings_eq_lem_1896 : f - algebraMap K L a ∈ (ν.core_arithmetic_eq_lem_14220 i).1.V := sub_mem on.1 (((ν.core_arithmetic_eq_lem_14220 i).1.above a).2 convexMeasureDef_756)
  have fb : f ∈ (ν.core_arithmetic_eq_lem_14220 i).ring := by
    have := add_mem (((hb _).2 _).2.1.2 ⟨polynomial_rings_eq_lem_1896, lt.le⟩) (((hb (ν.core_arithmetic_eq_lem_14220 i)).1 a).2 convexMeasureDef_756)
    rwa [sub_add_cancel] at this
  have h_mem_hyp_3274 : ∀ c ∈ W, algebraMap K L c ∈ wittSubspaceDef_1042 ν i := fun c hc => CoreArithmeticNs366.matrix_linear_mem_lem_400 fb (core_arithmetic_iff_lem_466 hc)
  have mvpolyPolyInjDef_2 : f ∈ wittSubspaceDef_1042 ν i := CoreArithmeticNs366.matrix_linear_mem_lem_400 fb (witt_subspace_mem_lem_370 rfl)
  have ce : ∀ P, IsConvexMeasureEventuallyPred28 ν i P → ∀ z ∈ wittSubspaceDef_1042 ν i, convexMeasureDef_242 P z ∈ wittSubspaceDef_1042 ν i := fun P e z hz =>
    sub_mem hz (h_mem_hyp_3274 _ (matrix_linear_mem_lem_2048 P e z hz).2)
  have h_eq_hyp_7666 := sub_mem mvpolyPolyInjDef_2 (h_mem_hyp_3274 a convexMeasureDef_756)
  have red : ∀ P, IsConvexMeasureEventuallyPred28 ν i P → (ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef (convexMeasureDef_242 P f) = (ν.core_arithmetic_eq_lem_14220 i).1.zmodZmodDef (f - algebraMap K L a) :=
    fun P e => by
      obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := matrix_linear_mem_lem_2048 P e _ h_eq_hyp_7666
      rw [CoreArithmeticNs366.core_arithmetic_eq_lem_23094 P a witt_subspace_eq_lem_336, convexMeasureDef_242, (ν.core_arithmetic_eq_lem_14220 i).1.core_arithmetic_eq_lem_7778 polynomial_rings_eq_lem_1896 (((ν.core_arithmetic_eq_lem_14220 i).1.above _).2 core_arithmetic_exists_lem_182),
        (ν.core_arithmetic_eq_lem_14220 i).1.val_iff_lem_208 ⟨_, core_arithmetic_exists_lem_182⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 ((small P e _ h_eq_hyp_7666).2 lt)), map_zero, sub_zero]
  have par := fun P (e : IsConvexMeasureEventuallyPred28 ν i P) => ((h.combinatorics_graph_eq_lem_462 K L W hW f m Q ν).2 _ on (ν.off i) P e).2 _ (ce P e f mvpolyPolyInjDef_2)
    (by rw [red P e, o]) (P.schemes_curves_le_lem_178 (matrix_linear_mem_lem_2048 P e f mvpolyPolyInjDef_2).1)
  have away : ∀ P, IsConvexMeasureEventuallyPred28 ν i P → P ≠ Q i → P.1 (convexMeasureDef_242 (Q i) f) = 1 := fun P e ne =>
    (matrix_linear_mem_lem_2048 P e _ (ce _ hQ f mvpolyPolyInjDef_2)).1.eq_of_not_lt fun s => ne ((par _ hQ).2 P e s)
  refine ⟨⟨(par _ hQ).1, ce _ hQ f mvpolyPolyInjDef_2, by rw [red _ hQ, o]⟩, only, matrix_linear_le_lem_170,
    fun P e => ⟨(par P e).1, fun ne => ⟨away P e ne, ?_⟩⟩,
    fun z hz => ⟨(matrix_linear_mem_lem_2048 _ hQ z hz).2, (matrix_linear_le_lem_170 _).2 ⟨?_, fun P e => ?_⟩, (coreArithmeticDef_2492 z hz).2, small _ hQ z hz⟩⟩
  · rintro ⟨j, rfl⟩
    exact ne (congrArg Q (ν.inj (only _ (ν.prop_fld_576 j) ((ν.centre j).trans e))))
  · rw [← ValuationSubring.valuation_le_one_iff, map_div₀, (ν.core_arithmetic_eq_lem_14220 i).1.val_iff_lem_198.1 ((red _ hQ).trans_ne abelianHeightsDef_526),
      div_one, ValuationSubring.valuation_le_one_iff]
    exact (coreArithmeticDef_2492 _ (ce _ hQ z hz)).1
  · rw [map_div₀]
    by_cases ne : P = Q i
    · subst ne
      have matrix_linear_le_lem_2040 := (par _ hQ).1
      have u0 : convexMeasureDef_242 (Q i) f ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at matrix_linear_le_lem_2040
      refine div_le_one_of_le₀ ?_ zero_le
      rw [(Q i).sum_eq_zero_lem_206 u0, matrix_linear_le_lem_2040]
      exact MatrixLinearNs398.val_lt_of_irred_lem.1 ((Q i).schemes_curves_le_lem_178 (matrix_linear_mem_lem_2048 _ hQ z hz).1)
    · rw [away P e ne, div_one]
      exact (matrix_linear_mem_lem_2048 P e _ (ce _ hQ z hz)).1

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
