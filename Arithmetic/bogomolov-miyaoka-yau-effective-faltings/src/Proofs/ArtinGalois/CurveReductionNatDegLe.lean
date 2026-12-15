module
public import Proofs.ArtinGalois.CurveReductionMatrixMvpolyPoly
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart13
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart27

@[expose] public section

noncomputable section

open PlacedTensorLiouville ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module Arithmetic2.CurveReduction.WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] {b : CoreArithmeticNs1012 s A} {x : ArtinGaloisNs1010 p A}

omit [Fact p.Prime] in
private theorem nat_deg_le_of_witt_lem {R : Type} [CommRing R] (w : WittVector p R) :
    (WittSubspaceNs32.coeffWittDef p w).natDegree ≤ p := by
  unfold WittSubspaceNs32.coeffWittDef WittSubspaceNs32.sumDef_32
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  rw [natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' := (Finset.mem_Ioo.1 hm).2
  refine natDegree_mul_le.trans ?_
  have h1 : (((p.choose m / p : ℕ) : (R)[X]) * (X - C (w.coeff 0)) ^ m).natDegree ≤ m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_natCast, zero_add]
    refine natDegree_pow_le.trans ?_
    have := natDegree_X_sub_C_le (w.coeff 0)
    nlinarith
  have h2 : (C (w.coeff 0) ^ (p - m)).natDegree = 0 := by rw [← C_pow, natDegree_C]
  omega

private theorem artin_galois_eq_of_witt_lem {k K : Type} [Field k] [Field K] [Algebra k K] (w : WittVector p k) (t : K) :
    coreArithmeticDef_1944 (trunc w) t = aeval t (WittSubspaceNs32.coeffWittDef p w) := by
  simp only [coreArithmeticDef_1944, WittSubspaceNs32.coeffWittDef, WittSubspaceNs32.sumDef_32, Arithmetic2.CurveReduction.sumDef_32, witt_coeff_eq_lem_118, witt_coeff_eq_lem_64, map_add,
    map_neg, map_sum, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_natCast]
  congr 2
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem artin_galois_eq_lem_4764 {k K : Type} [Field k] [Field K] [Algebra k K] {M M' : IntermediateField k K}
    (e : M = M') (y : K) : algebraMap M K (Algebra.trace M K y) = algebraMap M' K (Algebra.trace M' K y) := by
  subst e
  rfl

namespace ArtinGaloisNs1914

variable (C : ArtinGaloisNs1914 b x)

abbrev artinGaloisDef_54 : C.polynomial_rings_mem_of_has_deriv_deriv_lem.K := (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_1356 C.polynomial_rings_mem_of_has_deriv_deriv_lem

def artinGaloisDef_1554 (u : MatrixLinearNs370.AlgClosureLoc6 p) (i j : CoreArithmeticStruct508 s.σ.g) (m : ℕ) : (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ :=
  Algebra.trace (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K
    (u • (C.SchemesCurvesStruct118 i ^ m * C.SchemesCurvesStruct118 j) / matrixLinearDef_196 (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.ξ C.artinGaloisDef_54 ^ (p + 1))

variable (hb : b.ArtinGaloisNs2492)
include hb

theorem artin_galois_lt_lem_174 : IsDerivCoeffExistsPred2 (MatrixLinearNs370.AlgClosureLoc6 p) C.artinGaloisDef_54 :=
  ((hb.map x.combinatoricsGraphDef_30).core_arithmetic_prop_lem_1658 C.polynomial_rings_mem_of_has_deriv_deriv_lem).IsMvpolyPolyExistsPred114

theorem sum_eq_lem_1826 (hp : s.σ.coreArithmeticDef_362 * s.β.d < p)
    {res : MatrixLinearNs370.AlgClosureLoc6 p → (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ →ₗ[MatrixLinearNs370.AlgClosureLoc6 p] MatrixLinearNs370.AlgClosureLoc6 p}
    (hres : ∀ a g, sumDef_82 (MatrixLinearNs370.AlgClosureLoc6 p) C.artinGaloisDef_54 (IsCoreArithmeticEqZeroPred12 C.artinGaloisDef_54 a g) =
      res a (Algebra.trace (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K g))
    (u : MatrixLinearNs370.AlgClosureLoc6 p) {i j : CoreArithmeticStruct508 s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) (l₀ : Fin s.β.r) :
    u * C.artinGaloisDef_550 i j m = ∑ l, res ((x (b.value_2 l)).coeff 0) (C.artinGaloisDef_1554 u i j m *
      aeval (AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) C.artinGaloisDef_54)
        (WittSubspaceNs32.coeffWittDef p (x (b.value_2 l)) - WittSubspaceNs32.coeffWittDef p (x (b.value_2 l₀)))) := by
  classical
  have hk : ArtinGaloisNs1268 (MatrixLinearNs370.AlgClosureLoc6 p) (s.σ.coreArithmeticDef_362 * s.β.d) := matrix_linear_eq_lem_13626 _ hp
  have core_arithmetic_prop_of_abs_lem_6 : s.β.d < p := by
    have h_dvd_hyp_98 : 8 ≤ s.σ.coreArithmeticDef_362 := by
      have := s.σ.two_le
      unfold WittSubspaceNs8.coreArithmeticDef_362
      omega
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hp
  have hd : ((s.β.d : ℕ) : MatrixLinearNs370.AlgClosureLoc6 p) ≠ 0 := matrix_linear_eq_lem_13626 _ core_arithmetic_prop_of_abs_lem_6 _ s.β.d_pos le_rfl
  have hf := C.artin_galois_mem_lem hm
  have hW := C.val_fld_4152.sum_eq_lem_2384 (hb.map x.matrixMvpolyPolyDef).branch hk C.family (C.convex_measure_mem_lem_62 ▸ hf)
  rw [artin_galois_exists_lem_214, C.convex_measure_mem_lem_62] at hW
  have zmodDef_48 : ∀ l, CoreArithmeticNs2576.coreArithmeticDef_1636 (b.schemesCurvesDef_528 x.matrixMvpolyPolyDef).branch l = trunc (x (b.value_2 l)) :=
    fun _ => rfl
  simp only [zmodDef_48, witt_coeff_eq_lem_118, artin_galois_eq_of_witt_lem] at hW
  have h0 := ((hb.map x.combinatoricsGraphDef_30).core_arithmetic_prop_lem_1658 C.polynomial_rings_mem_of_has_deriv_deriv_lem).sum_eq_zero_of_nat_deg_lem_2
    ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artin_galois_eq_lem_6484 C.polynomial_rings_mem_of_has_deriv_deriv_lem) hd hf (nat_deg_le_of_witt_lem (x (b.value_2 l₀)))
  have h_step_hyp_14118 : ∀ l, (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).value_2 l = (x (b.value_2 l)).coeff 0 := fun _ => rfl
  simp only [h_step_hyp_14118] at h0
  have matrix_linear_mem_lem_1702 : ∀ (g : C.polynomial_rings_mem_of_has_deriv_deriv_lem.K) (E : (MatrixLinearNs370.AlgClosureLoc6 p)[X]),
      Algebra.trace (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K (g * aeval C.artinGaloisDef_54 E) =
        Algebra.trace (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K g *
          aeval (AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) C.artinGaloisDef_54) E := by
    intro g E
    have hE : aeval C.artinGaloisDef_54 E = algebraMap (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K
        (aeval (AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) C.artinGaloisDef_54) E) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [hE, mul_comm g, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hmt : C.artinGaloisDef_1554 u i j m = u • Algebra.trace (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K
      (C.SchemesCurvesStruct118 i ^ m * C.SchemesCurvesStruct118 j / matrixLinearDef_196 (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.ξ C.artinGaloisDef_54 ^ (p + 1)) := by
    rw [artinGaloisDef_1554, smul_div_assoc, LinearMap.map_smul_of_tower]
  simp only [hres, matrix_linear_mem_lem_1702] at h0
  rw [artinGaloisDef_550, hW, hmt]
  simp only [hres, matrix_linear_mem_lem_1702]
  have key : ∀ l, res ((x (b.value_2 l)).coeff 0) (u • Algebra.trace (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K
      (C.SchemesCurvesStruct118 i ^ m * C.SchemesCurvesStruct118 j / matrixLinearDef_196 (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.ξ C.artinGaloisDef_54 ^ (p + 1)) *
        aeval (AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) C.artinGaloisDef_54)
          (WittSubspaceNs32.coeffWittDef p (x (b.value_2 l)) - WittSubspaceNs32.coeffWittDef p (x (b.value_2 l₀)))) =
      u * res ((x (b.value_2 l)).coeff 0) (Algebra.trace (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K
        (C.SchemesCurvesStruct118 i ^ m * C.SchemesCurvesStruct118 j / matrixLinearDef_196 (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.ξ C.artinGaloisDef_54 ^ (p + 1)) *
          aeval (AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) C.artinGaloisDef_54) (WittSubspaceNs32.coeffWittDef p (x (b.value_2 l)))) -
      u * res ((x (b.value_2 l)).coeff 0) (Algebra.trace (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K
        (C.SchemesCurvesStruct118 i ^ m * C.SchemesCurvesStruct118 j / matrixLinearDef_196 (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.ξ C.artinGaloisDef_54 ^ (p + 1)) *
          aeval (AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) C.artinGaloisDef_54) (WittSubspaceNs32.coeffWittDef p (x (b.value_2 l₀)))) := by
    intro l
    simp only [map_sub, mul_sub, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0,
    mul_zero, sub_zero]

theorem artin_galois_prop_lem_1416 (sc : CoreArithmeticStruct444 s.σ.g → MatrixLinearNs370.AlgClosureLoc6 p) {i j : CoreArithmeticStruct508 s.σ.g} {m : ℕ}
    (hm : i.1.1 * m + j.1.1 = p + 1) (v : CoreArithmeticStruct4 (Fin s.β.r)) {Q : (MatrixLinearNs370.AlgClosureLoc6 p)[X]}
    (hQ : Algebra.trace (MatrixLinearNs370.AlgClosureLoc6 p)⟮(b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).schemesCurvesDef_380 C.polynomial_rings_mem_of_has_deriv_deriv_lem (.inr v)⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K
        ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artin_galois_prop_lem_426 C.polynomial_rings_mem_of_has_deriv_deriv_lem sc (.inr v) (.inl i) ^ m *
          (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artin_galois_prop_lem_426 C.polynomial_rings_mem_of_has_deriv_deriv_lem sc (.inr v) (.inl j)) =
      aeval (AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).schemesCurvesDef_380 C.polynomial_rings_mem_of_has_deriv_deriv_lem (.inr v))) Q)
    {a : Fin s.β.r → MatrixLinearNs370.AlgClosureLoc6 p} (ha : a = fun l => (x (b.value_2 l)).coeff 0) {T : (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯}
    (hT : T = (AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) C.artinGaloisDef_54 - algebraMap _ _ (a v.1.2.1)) /
      algebraMap _ _ (a v.1.2.2 - a v.1.2.1)) :
    C.artinGaloisDef_1554 (sc (.inl i) ^ m * sc (.inl j)) i j m * algebraMap _ _ (a v.1.2.2 - a v.1.2.1) ^ (p + 1) *
      aeval T (coreArithmeticDef_1456 (WittSubspaceNs32.wittSubspaceDef_328 a) v) ^ (p + 1) = aeval T Q := by
  subst ha
  beta_reduce at hT ⊢
  have hb' := hb.map x.combinatoricsGraphDef_30
  have hinj := (hb'.core_arithmetic_prop_lem_1658 C.polynomial_rings_mem_of_has_deriv_deriv_lem).injective
  have hρ : (x (b.value_2 v.1.2.2)).coeff 0 - (x (b.value_2 v.1.2.1)).coeff 0 ≠ 0 :=
    sub_ne_zero.2 fun e => v.2.1 (hinj e).symm
  have h_step_hyp_22572 : algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.K
      ((x (b.value_2 v.1.2.2)).coeff 0 - (x (b.value_2 v.1.2.1)).coeff 0) ≠ 0 :=
    (_root_.map_ne_zero _).2 hρ
  have h_eq_hyp_3430 : (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).schemesCurvesDef_380 C.polynomial_rings_mem_of_has_deriv_deriv_lem (.inr v) =
      (C.artinGaloisDef_54 - algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.K ((x (b.value_2 v.1.2.1)).coeff 0)) /
        algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.K ((x (b.value_2 v.1.2.2)).coeff 0 - (x (b.value_2 v.1.2.1)).coeff 0) :=
    hb'.matrix_linear_eq_lem_1554 C.polynomial_rings_mem_of_has_deriv_deriv_lem v
  have htT : C.artinGaloisDef_54 = (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).schemesCurvesDef_380 C.polynomial_rings_mem_of_has_deriv_deriv_lem (.inr v) *
      algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.K ((x (b.value_2 v.1.2.2)).coeff 0 - (x (b.value_2 v.1.2.1)).coeff 0) +
        algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.K ((x (b.value_2 v.1.2.1)).coeff 0) := by
    rw [h_eq_hyp_3430, div_mul_cancel₀ _ h_step_hyp_22572, sub_add_cancel]
  have hadj : (MatrixLinearNs370.AlgClosureLoc6 p)⟮(b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).schemesCurvesDef_380 C.polynomial_rings_mem_of_has_deriv_deriv_lem (.inr v)⟯ =
      (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ := by
    refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
    · rw [h_eq_hyp_3430]
      exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
    · rw [htT]
      exact add_mem (mul_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
  have h_step_hyp_26376 : algebraMap (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K T =
      (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).schemesCurvesDef_380 C.polynomial_rings_mem_of_has_deriv_deriv_lem (.inr v) := by
    rw [hT, map_div₀, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, h_eq_hyp_3430]
  have h_step_hyp_57440 : matrixLinearDef_196 (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.ξ ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).schemesCurvesDef_380 C.polynomial_rings_mem_of_has_deriv_deriv_lem (.inr v)) ≠ 0 :=
    (artin_galois_iff_lem_552 ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artin_galois_eq_lem_6484 C.polynomial_rings_mem_of_has_deriv_deriv_lem)).1 (hb'.matrix_linear_eq_lem_9330 C.polynomial_rings_mem_of_has_deriv_deriv_lem _)
  have h_step_hyp_24056 : matrixLinearDef_196 (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.ξ C.artinGaloisDef_54 =
      algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.K ((x (b.value_2 v.1.2.2)).coeff 0 - (x (b.value_2 v.1.2.1)).coeff 0) *
        matrixLinearDef_196 (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.ξ ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).schemesCurvesDef_380 C.polynomial_rings_mem_of_has_deriv_deriv_lem (.inr v)) := by
    conv_lhs => rw [htT]
    rw [map_add, Derivation.leibniz, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
  have hμ : (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).IsAbsLtPred36 C.polynomial_rings_mem_of_has_deriv_deriv_lem (.inr v) = algebraMap (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K
      (aeval T (coreArithmeticDef_1456 (WittSubspaceNs32.wittSubspaceDef_328 fun l => (x (b.value_2 l)).coeff 0) v)) := by
    rw [hb'.matrix_linear_eq_lem_5846, ← aeval_algebraMap_apply, h_step_hyp_26376]
    rfl
  have tensor_liouville_eq_lem_620 := eq_div_of_mul_eq (pow_ne_zero _ h_step_hyp_57440) (hb'.matrix_linear_eq_lem_11538 C.polynomial_rings_mem_of_has_deriv_deriv_lem sc (.inr v) i)
  have complex_analytic_eq_of_nat_deg_lem := eq_div_of_mul_eq (pow_ne_zero _ h_step_hyp_57440) (hb'.matrix_linear_eq_lem_11538 C.polynomial_rings_mem_of_has_deriv_deriv_lem sc (.inr v) j)
  have hK : (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artin_galois_prop_lem_426 C.polynomial_rings_mem_of_has_deriv_deriv_lem sc (.inr v) (.inl i) ^ m *
      (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artin_galois_prop_lem_426 C.polynomial_rings_mem_of_has_deriv_deriv_lem sc (.inr v) (.inl j) =
      ((sc (.inl i) ^ m * sc (.inl j)) • (C.SchemesCurvesStruct118 i ^ m * C.SchemesCurvesStruct118 j) /
        matrixLinearDef_196 (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.ξ C.artinGaloisDef_54 ^ (p + 1)) *
      algebraMap (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K
        (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯
          ((x (b.value_2 v.1.2.2)).coeff 0 - (x (b.value_2 v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (coreArithmeticDef_1456 (WittSubspaceNs32.wittSubspaceDef_328 fun l => (x (b.value_2 l)).coeff 0) v) ^ (p + 1)) := by
    rw [map_mul, map_pow, map_pow, ← hμ, ← IsScalarTower.algebraMap_apply, h_step_hyp_24056, tensor_liouville_eq_lem_620, complex_analytic_eq_of_nat_deg_lem, Algebra.smul_def, ← hm]
    simp only [div_pow, mul_pow, ← pow_mul, pow_add, map_mul, map_pow, SchemesCurvesStruct118]
    field_simp
  have matrix_linear_mem_lem_1702 : Algebra.trace (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K
      ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artin_galois_prop_lem_426 C.polynomial_rings_mem_of_has_deriv_deriv_lem sc (.inr v) (.inl i) ^ m *
        (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artin_galois_prop_lem_426 C.polynomial_rings_mem_of_has_deriv_deriv_lem sc (.inr v) (.inl j)) =
      C.artinGaloisDef_1554 (sc (.inl i) ^ m * sc (.inl j)) i j m *
        (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯
          ((x (b.value_2 v.1.2.2)).coeff 0 - (x (b.value_2 v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (coreArithmeticDef_1456 (WittSubspaceNs32.wittSubspaceDef_328 fun l => (x (b.value_2 l)).coeff 0) v) ^ (p + 1)) := by
    rw [hK, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rfl
  apply (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p)⟮C.artinGaloisDef_54⟯ C.polynomial_rings_mem_of_has_deriv_deriv_lem.K).injective
  rw [mul_assoc, ← matrix_linear_mem_lem_1702, artin_galois_eq_lem_4764 hadj.symm, hQ, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen, ← aeval_algebraMap_apply, h_step_hyp_26376]

end ArtinGaloisNs1914

end Arithmetic2.CurveReduction
