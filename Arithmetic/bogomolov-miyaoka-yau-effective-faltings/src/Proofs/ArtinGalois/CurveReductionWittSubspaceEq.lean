module
public import Proofs.WittSubspace.CurveReductionWittSubspaceNat
public import Proofs.ArtinGalois.CurveReductionCombinatoricsGraphLe
public import Proofs.ArtinGalois.CurveReductionNeZero52

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs1470.ArtinGaloisNs766

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} {C : ArtinGaloisNs1470 la X e} {f : CoreArithmeticStruct508 s.σ.g → X.K} {b : CoreArithmeticNs1012 s X.F}
  (h : C.ArtinGaloisNs766 f b) (sc : CoreArithmeticStruct444 s.σ.g → X.F) (η : s.CoreArithmeticStruct60)
include h

theorem witt_subspace_eq_of_fin_place_lem_36 {q : CoreArithmeticNs2110 (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) : b.artin_galois_eq_lem_56 q = WittSubspaceNs32.wittSubspaceDef_328 C.a q := by
  rw [CoreArithmeticNs1012.witt_subspace_eq_of_fin_place_lem_36 h.artin_galois_prop_lem_1308.branch hq, h.value]

private theorem artin_galois_prop_lem_2892 :
    ArtinGaloisNs1122 (C.artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) (C.artinGaloisDef_428 (s.coreArithmeticDef_2152 η)) (b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)) := by
  rw [h.mvpolyPolyDef_636]
  exact (C.schemes_curves_mem_lem_198 _).artin_galois_eq_lem_3658

theorem artin_galois_eq_lem_3658 : ArtinGaloisNs1122 (C.artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) (C.artinGaloisDef_428 (s.coreArithmeticDef_2152 η)) (b.matrixDef_10 sc η).G :=
  h.artin_galois_prop_lem_2892 η

theorem artin_galois_ne_zero_lem_708 : (b.matrixDef_10 sc η).ArtinGaloisNs664 s.σ.coreArithmeticDef_362 (s.coreArithmeticDef_238 η) :=
  CoreArithmeticNs1012.core_arithmetic_prop_lem_1332 h.artin_galois_prop_lem_1308.branch sc η

theorem convex_measure_ne_zero_of_norm_lem : (b.matrixDef_10 sc η).D ≠ 0 := by
  intro h0
  have h1 := h.artin_galois_prop_lem_1308.nonzero η
  change b.denom η = 0 at h0
  rw [CoreArithmeticNs3932, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

private theorem combinatorics_graph_prop_of_sum_lem_12 : aeval (C.artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) (b.mvpolyPolyDef_630 η) = C.schemesCurvesDef_380 η := by
  rcases η with c | v
  · simp [CoreArithmeticNs1012.mvpolyPolyDef_630, CoreArithmeticNs1012.coreArithmeticDef_2306, CoreArithmeticNs1012.coreArithmeticDef_1302, CoreArithmeticNs1012.polynomial_rings_prop_lem_22, ArtinGaloisNs1470.schemesCurvesDef_380,
      ArtinGaloisNs502.coreArithmeticDef_2152]
  · rw [CoreArithmeticNs1012.artin_galois_eq_lem_7404 h.artin_galois_prop_lem_1308.branch, h.poly, h.value]
    rfl

theorem combinatorics_graph_le_lem_650 : (b.matrixDef_10 sc η).artinGaloisDef_50 (C.artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) = C.schemesCurvesDef_380 η :=
  h.combinatorics_graph_prop_of_sum_lem_12 η

private theorem artin_galois_eq_lem_5310 :
    aevalAeval (C.artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) (C.artinGaloisDef_428 (s.coreArithmeticDef_2152 η)) (b.derivAbsDef_16 η) = C.IsAbsLtPred36 η := by
  rcases η with c | v
  · simp only [CoreArithmeticNs1012.derivAbsDef_16, map_pow, ArtinGaloisNs1470.IsAbsLtPred36, ArtinGaloisNs1470.matrixDef_20, ArtinGaloisNs502.coreArithmeticDef_2152, Sum.elim_inl,
      id, h.mvpolyPolyDef_636]
  · rw [CoreArithmeticNs1012.artin_galois_eq_lem_4824, CoreArithmeticNs1012.artin_galois_eq_lem_8998 h.artin_galois_prop_lem_1308.branch, h.value,
      h.combinatorics_graph_prop_of_sum_lem_12]
    rfl

theorem tensor_liouville_eq_lem_180 (c : CoreArithmeticStruct444 s.σ.g) :
    (b.matrixDef_10 sc η).value_2 (C.artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) (C.artinGaloisDef_428 (s.coreArithmeticDef_2152 η)) c = sc c • C.artin_galois_prop_lem_426 f η c := by
  rcases c with i | _ | _
  · have hx := h.artin_galois_prop_lem_2892 η
    have hG : aevalAeval (C.artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) (C.artinGaloisDef_428 (s.coreArithmeticDef_2152 η))
        (derivative (b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η))) ≠ 0 := by
      have hm := C.abs_ne_zero_lem_324 (.inl (s.coreArithmeticDef_2152 η))
      simp only [ArtinGaloisNs1470.IsAbsLtPred36, ArtinGaloisNs1470.matrixDef_20] at hm
      rw [h.mvpolyPolyDef_636]
      exact ne_zero_pow (by have := WittSubspaceNs8.polynomial_rings_le_lem_472 s.σ; omega) hm
    have hnum := h.coreArithmeticDef_472 (s.coreArithmeticDef_2152 η) i
    simp only [ArtinGaloisNs1470.matrixDef_20, ← h.mvpolyPolyDef_636] at hnum
    have key := h.artin_galois_prop_lem_1308.artin_galois_eq_of_deriv_lem_4 (sc := sc) hx hG (matrixLinearDef_196 X.F X.x) i hnum
    rw [h.combinatorics_graph_prop_of_sum_lem_12, h.artin_galois_eq_lem_5310] at key
    obtain ⟨-, hinv⟩ := C.witt_subspace_ne_zero_lem_286 η
    have hw : (matrixLinearDef_196 X.F (C.schemesCurvesDef_380 η) X.x * matrixLinearDef_196 X.F X.x (C.schemesCurvesDef_380 η)) ^ i.1.1 = 1 := by
      rw [hinv, one_pow]
    simp only [ArtinGaloisNs1470.artin_galois_prop_lem_426, Frame.triv, ArtinGaloisNs1470.matrixDef_10, LinearMap.mulRight_apply, Algebra.smul_def]
    linear_combination
      (-(b.matrixDef_10 sc η).value_2 (C.artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) (C.artinGaloisDef_428 (s.coreArithmeticDef_2152 η)) (.inl i)) * hw +
        matrixLinearDef_196 X.F (C.schemesCurvesDef_380 η) X.x ^ i.1.1 * key
  · rw [CoreArithmeticNs1012.deriv_eq_lem_410, Algebra.smul_def]
    rfl
  · rw [CoreArithmeticNs1012.artin_galois_eq_lem_2244, h.artin_galois_eq_lem_5310, Algebra.smul_def]
    rfl

end ArtinGaloisNs1470.ArtinGaloisNs766

end Arithmetic2.CurveReduction
