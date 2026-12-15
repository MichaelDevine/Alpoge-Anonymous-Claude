module
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRings1114
import Proofs.MatrixLinear.PolynomialRingsNs260DerivEqMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem poly_mem_lem_32 {F : Type*} [Field F] {K L : Subfield F} (hKL : K ≤ L) (q : Polynomial K)
    {x : F} (hx : x ∈ L) : Polynomial.aeval x q ∈ L := by
  rw [Polynomial.aeval_eq_sum_range]
  refine L.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact L.mul_mem (hKL (q.coeff i).2) (L.pow_mem hx i)

private theorem linear_recurrence_mem_lem_134 {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]
    (D : Derivation ℚ F F) {K L : Subfield F} (hKL : K ≤ L) (hD : ∀ y ∈ K, D y ∈ L) {x : F} (hxL : x ∈ L)
    (hx : IsAlgebraic K x) : D x ∈ L := by
  classical
  have key : ∀ q : Polynomial K,
      D (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * D x ∈ L := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      have h : D (Polynomial.aeval x (p + q)) - Polynomial.aeval x (Polynomial.derivative (p + q)) * D x =
          (D (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * D x) +
            (D (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * D x) := by
        simp only [map_add]
        ring
      rw [h]
      exact L.add_mem hp hq
    | monomial n c =>
      have h : D (Polynomial.aeval x (Polynomial.monomial n c)) -
          Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n c)) * D x =
            x ^ n * D (algebraMap K F c) := by
        simp only [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
          Polynomial.derivative_monomial, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
        ring
      rw [h]
      exact L.mul_mem (L.pow_mem hxL n) (hD _ c.2)
  have hint : IsIntegral K x := hx.isIntegral
  have hsep : (minpoly K x).Separable := (minpoly.irreducible hint).separable
  have hp : Polynomial.aeval x (minpoly K x) = 0 := minpoly.aeval K x
  have hd := hsep.aeval_derivative_ne_zero hp
  have h1 := key (minpoly K x)
  rw [hp, map_zero, zero_sub] at h1
  have h2 := L.neg_mem h1
  rw [neg_neg] at h2
  have h3 := L.mul_mem (L.inv_mem (poly_mem_lem_32 hKL (Polynomial.derivative (minpoly K x)) hxL)) h2
  rwa [inv_mul_cancel_left₀ hd] at h3

private def linearRecurrenceDef_196 {F : Type*} [Field F] [Algebra ℚ F] (D : Derivation ℚ F F) (L : Subfield F) :
    Subfield F where
  carrier := {y | y ∈ L ∧ D y ∈ L}
  zero_mem' := ⟨L.zero_mem, by rw [map_zero]; exact L.zero_mem⟩
  one_mem' := ⟨L.one_mem, by rw [Derivation.map_one_eq_zero]; exact L.zero_mem⟩
  add_mem' ha hb := ⟨L.add_mem ha.1 hb.1, by rw [map_add]; exact L.add_mem ha.2 hb.2⟩
  mul_mem' ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact L.add_mem (L.mul_mem ha.1 hb.2) (L.mul_mem hb.1 ha.2)⟩
  neg_mem' ha := ⟨L.neg_mem ha.1, by rw [map_neg]; exact L.neg_mem ha.2⟩
  inv_mem' a ha := ⟨L.inv_mem ha.1, by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact L.mul_mem (L.neg_mem (L.pow_mem (L.inv_mem ha.1) 2)) ha.2⟩

private theorem linear_recurrence_eq_lem_450 (matrix_linear_mem_lem_1702 : IsCardLePred74 g M) {f : Frame g M}
    (hf : combinatoricsGraphDef_520 M f ≠ 0) {y : WittSubspaceStruct322 g} (hy : y ∈ matrixLinearDef_674 g M) :
    IsAlgebraic (Subfield.closure (Set.range fun i => wittSubspaceDef_198 (g := g) M (f i))) y := by
  classical
  set θ : matrixDef_596 g → WittSubspaceStruct322 g := fun i => wittSubspaceDef_198 M (f i) with hθ
  have h_step_hyp_5298 : PolynomialRingsNs260.MatrixLinearNs2920.matrixDetDerivDef (fun s => matrixSumMatrixDef_10 (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hf
    rw [combinatoricsGraphDef_520, cardDef_72, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (absDef_104 g : Set (matrixDef_596 g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convex_matrix_abs_prop_lem hx hy ha hb hab
  have hR : AlgebraicIndependent ℚ fun s => matrixSumMatrixDef_10 (g := g) M (f s) :=
    (PolynomialRingsNs260.MatrixLinearNs2920.matrix_linear_prop_lem_2394 hconv.isPreconnected h_step_hyp_5298).restrictScalars
      (K := ℂ) (algebraMap ℚ ℂ).injective
  have hF : AlgebraicIndependent ℚ θ :=
    hR.map' (f := IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))
      (IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))
  obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hy
  have h_not_hyp_46 : ¬ Transcendental (Algebra.adjoin ℚ (Set.range θ))
      (IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) r) := by
    rw [← hF.option_iff_transcendental]
    intro hind
    let w : Option (matrixDef_596 g) → IsAbsMemPred30 g M := fun o =>
      o.elim ⟨r, hr⟩ fun s => ⟨matrixSumMatrixDef_10 M (f s), matrix_linear_mem_lem_1004 M _⟩
    have hw : AlgebraicIndependent ℚ w := by
      refine AlgebraicIndependent.of_comp
        ((IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)).comp (IsAbsMemPred30 g M).val) ?_
      convert hind using 1
      funext o
      cases o <;> rfl
    have h1 := hw.cardinalMk_le_trdeg.trans matrix_linear_mem_lem_1702
    rw [Cardinal.mk_fintype, Fintype.card_option] at h1
    norm_cast at h1
    omega
  obtain ⟨p, hp0, hpx⟩ : IsAlgebraic (Algebra.adjoin ℚ (Set.range θ))
      (IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) r) := not_not.1 h_not_hyp_46
  set K0 := Subfield.closure (Set.range θ)
  have hle : ∀ z ∈ Algebra.adjoin ℚ (Set.range θ), z ∈ K0 := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact Subfield.subset_closure hz
    | algebraMap q =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem K0 q
    | add _ _ _ _ h1 h2 => exact K0.add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact K0.mul_mem h1 h2
  let i : Algebra.adjoin ℚ (Set.range θ) →+* K0 :=
    (algebraMap (Algebra.adjoin ℚ (Set.range θ)) (WittSubspaceStruct322 g)).codRestrict K0 fun s => hle _ s.2
  have hi : Function.Injective i := fun a b h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨p.map i, (Polynomial.map_ne_zero_iff hi).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap K0 (WittSubspaceStruct322 g)).comp i = algebraMap (Algebra.adjoin ℚ (Set.range θ)) (WittSubspaceStruct322 g) :=
    RingHom.ext fun _ => rfl
  rw [hcomp, ← Polynomial.aeval_def, hpx]

private theorem linear_recurrence_mem_lem_58 (o : Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕
    (Fin g → CoreArithmeticNs3768 g M))) : polynomialRingsDef_1114 g M o ∈ matrixLinearDef_674 g M := by
  refine Subalgebra.mem_map.2 ⟨_, ?_, rfl⟩
  rcases o with _ | a | f | E
  · exact matrix_linear_mem_lem_1524 M
  · exact matrix_linear_mem_lem_1004 M a
  · exact matrix_linear_mem_lem_1772 M f
  · exact matrix_linear_mem_lem_2110 M E

theorem sum_mem_lem_96 (matrix_linear_mem_lem_1702 : IsCardLePred74 g M) {f : Frame g M} (hf : combinatoricsGraphDef_520 M f ≠ 0) :
    ∃ D : matrixDef_596 g → Derivation ℚ (WittSubspaceStruct322 g) (WittSubspaceStruct322 g),
      (∀ i j, D i (wittSubspaceDef_198 M (f j)) = if i = j then 1 else 0) ∧
      (∀ i, ∀ x ∈ polynomialRingsDef_1098 g M, D i x ∈ polynomialRingsDef_1098 g M) ∧
      ∀ t, ∀ x ∈ polynomialRingsDef_1098 g M, matrixLinearDef_372 t x = ∑ i, matrixLinearDef_372 t (wittSubspaceDef_198 M (f i)) * D i x := by
  classical
  set θ : matrixDef_596 g → WittSubspaceStruct322 g := fun i => wittSubspaceDef_198 M (f i) with hθ
  have : CharZero (WittSubspaceStruct322 g) := charZero_of_injective_algebraMap (algebraMap ℚ (WittSubspaceStruct322 g)).injective
  obtain ⟨A, hA⟩ : ∃ A : Matrix (matrixDef_596 g) (matrixDef_596 g) (WittSubspaceStruct322 g),
      A = Matrix.of fun t i => matrixLinearDef_372 t (θ i) := ⟨_, rfl⟩
  have h_step_hyp_12240 : ∀ t i, A t i = matrixLinearDef_372 t (θ i) := fun t i => by rw [hA, Matrix.of_apply]
  have diff_det_eq_of_matrix_lem_6 : A.det = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M f) := by
    rw [hA]
    exact matrix_det_eq_lem_284 fun s => matrixSumMatrixDef_10 M (f s)
  have hunit : IsUnit A.det := by
    rw [diff_det_eq_of_matrix_lem_6]
    exact ((map_ne_zero_iff _ (IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))).2 hf).isUnit
  have h_step_hyp_12548 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  have h_step_hyp_62490 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  let D : matrixDef_596 g → Derivation ℚ (WittSubspaceStruct322 g) (WittSubspaceStruct322 g) := fun i =>
    ∑ t, A⁻¹ i t • matrixLinearDef_372 t
  have hD : ∀ i x, D i x = ∑ t, A⁻¹ i t * matrixLinearDef_372 t x := fun i x => by
    simp only [D, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have h_sum_hyp_218 : ∀ i j, D i (θ j) = if i = j then 1 else 0 := fun i j => by
    have h := congrFun (congrFun h_step_hyp_12548 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [hD, ← h]
    simp only [h_step_hyp_12240]
  refine ⟨D, h_sum_hyp_218, fun i => ?_, fun t x _ => ?_⟩
  · set L := polynomialRingsDef_1098 g M
    have h_mem_hyp_1158 : ∀ j, θ j ∈ L := fun j => Subfield.subset_closure ⟨some (Sum.inl (f j)), rfl⟩
    have hK0 : Subfield.closure (Set.range θ) ≤ linearRecurrenceDef_196 (D i) L := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨h_mem_hyp_1158 j, ?_⟩
      rw [h_sum_hyp_218]
      split_ifs
      exacts [L.one_mem, L.zero_mem]
    have hT : L ≤ linearRecurrenceDef_196 (D i) L := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨o, rfl⟩
      have hxL : polynomialRingsDef_1114 g M o ∈ L := Subfield.subset_closure ⟨o, rfl⟩
      exact ⟨hxL, linear_recurrence_mem_lem_134 (D i) (fun y hy => (hK0 hy).1) (fun y hy => (hK0 hy).2) hxL
        (linear_recurrence_eq_lem_450 matrix_linear_mem_lem_1702 hf (linear_recurrence_mem_lem_58 o))⟩
    exact fun x hx => (hT hx).2
  · calc matrixLinearDef_372 t x = ∑ s, (A * A⁻¹) t s * matrixLinearDef_372 s x := by
          rw [h_step_hyp_62490]
          simp [Matrix.one_apply]
      _ = ∑ i, matrixLinearDef_372 t (θ i) * D i x := by
          simp only [Matrix.mul_apply, hD, Finset.mul_sum, Finset.sum_mul, mul_assoc, h_step_hyp_12240]
          exact Finset.sum_comm

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
