module
public import Proofs.ArtinGalois.CurvesDefsMvpolyPoly18

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Finset

namespace PolynomialRingsStepNs

def polynomialRingsDef_438 {A : Type} [CommRing A] [Algebra ℚ A] (f : A → A) (matrix_linear_le_lem_250 : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = a * f b + b * f a) : Derivation ℚ A A where
  toFun := f
  map_add' := matrix_linear_le_lem_250
  map_smul' q a := by simpa using map_rat_smul (AddMonoidHom.mk' f matrix_linear_le_lem_250) q a
  map_one_eq_zero' := by
    have h := hmul 1 1
    simp only [mul_one] at h
    linear_combination -h
  leibniz' a b := by simp [hmul, smul_eq_mul]

def wittSubspaceDef_846 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (q : MvPolynomial M E) : MvPolynomial M E' :=
  ∑ β ∈ q.support, MvPolynomial.monomial β (f (q.coeff β))

lemma coeff_eq_of_mvpoly_poly_lem_334 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (q : MvPolynomial M E)
    (β : M →₀ ℕ) : (wittSubspaceDef_846 f q).coeff β = f (q.coeff β) := by
  classical
  rw [wittSubspaceDef_846, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with hβ
  · rfl
  · rw [not_not.mp hβ, h]

lemma mvpoly_poly_eq_lem_2086 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (β : M →₀ ℕ) (c : E) :
    wittSubspaceDef_846 f (MvPolynomial.monomial β c) = MvPolynomial.monomial β (f c) := by
  classical
  ext β'
  rw [coeff_eq_of_mvpoly_poly_lem_334 f h, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · exact h

lemma polynomial_rings_eq_of_mvpoly_poly_lem_550 {M E E' E'' : Type} [CommRing E] [CommRing E'] [CommRing E''] (f : E → E') (h : f 0 = 0)
    (g : E' → E'') (h' : g 0 = 0) (q : MvPolynomial M E) : wittSubspaceDef_846 g (wittSubspaceDef_846 f q) = wittSubspaceDef_846 (g ∘ f) q := by
  ext β
  rw [coeff_eq_of_mvpoly_poly_lem_334 g h', coeff_eq_of_mvpoly_poly_lem_334 f h, coeff_eq_of_mvpoly_poly_lem_334 (g ∘ f) (by simp [h, h'])]
  rfl

lemma mvpoly_poly_sum_eq_lem_62 {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (q : MvPolynomial M E) :
    mvpolyPolySuppDef_60 D q = ∑ i, MvPolynomial.X i * wittSubspaceDef_846 (D i) q :=
  rfl

section Step
variable {E M : Type} [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E)
  (δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E)) (hδ : ∀ q, δ q = mvpolyPolySuppDef_60 (fun i => D i) q)
include hδ

lemma mvpoly_poly_sum_eq_zero_lem_8 (c : E) : δ (MvPolynomial.C c) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i c) := by
  rw [hδ, mvpoly_poly_sum_eq_lem_62]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MvPolynomial.monomial_zero', mvpoly_poly_eq_lem_2086 _ (map_zero (D i)), MvPolynomial.monomial_zero']

lemma mvpoly_poly_eq_zero_lem_30 (j : M) : δ (MvPolynomial.X j) = 0 := by
  rw [hδ, mvpoly_poly_sum_eq_lem_62]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : wittSubspaceDef_846 (D i) (MvPolynomial.X j : MvPolynomial M E) = 0 := by
    rw [show (MvPolynomial.X j : MvPolynomial M E) = MvPolynomial.monomial (Finsupp.single j 1) 1 from rfl,
      mvpoly_poly_eq_lem_2086 _ (map_zero (D i)), Derivation.map_one_eq_zero, MvPolynomial.monomial_zero]
  rw [h0, mul_zero]

end Step

section Mat
variable {O R₀ ι M : Type} [CommRing O] [CommRing R₀] [Fintype ι] [DecidableEq ι]

def mvpolyPolyMatrixDef_116 (φ : O →+* Matrix ι ι R₀) : MvPolynomial M O →+* Matrix ι ι (MvPolynomial M R₀) :=
  AddMonoidAlgebra.liftNCRingHom ((MvPolynomial.C : R₀ →+* MvPolynomial M R₀).mapMatrix.comp φ)
    ((Matrix.scalar ι : MvPolynomial M R₀ →+* _).toMonoidHom.comp (MvPolynomial.monomialOneHom R₀ M))
    (fun _ _ => (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).symm)

lemma polynomial_rings_eq_of_mvpoly_poly_lem_976 (φ : O →+* Matrix ι ι R₀) (q : MvPolynomial M O) (a b : ι) :
    mvpolyPolyMatrixDef_116 φ q a b = wittSubspaceDef_846 (fun o => φ o a b) q := by
  induction q using MvPolynomial.induction_on' with
  | monomial u o =>
    rw [mvpoly_poly_eq_lem_2086 _ (by simp), ← MvPolynomial.single_eq_monomial]
    simp [mvpolyPolyMatrixDef_116, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [show MvPolynomial.monomialOneHom R₀ M (Multiplicative.ofAdd u) = MvPolynomial.monomial u 1 from rfl,
      MvPolynomial.C_mul_monomial, mul_one]
  | add p q hp hq =>
    rw [map_add, Matrix.add_apply, hp, hq]
    have hz : (fun o : O => φ o a b) 0 = 0 := by simp
    ext β
    simp [coeff_eq_of_mvpoly_poly_lem_334 (fun o : O => φ o a b) hz]

lemma mvpoly_poly_eq_lem_2006 (φ : O →+* Matrix ι ι R₀) (i : M) (q : MvPolynomial M O) (a b : ι) :
    mvpolyPolyMatrixDef_116 φ (MvPolynomial.X i * q) a b = MvPolynomial.X i * mvpolyPolyMatrixDef_116 φ q a b := by
  have hX : mvpolyPolyMatrixDef_116 φ (MvPolynomial.X i) = Matrix.scalar ι (MvPolynomial.X i) := by
    rw [show (MvPolynomial.X i : MvPolynomial M O) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
      ← MvPolynomial.single_eq_monomial]
    simp only [mvpolyPolyMatrixDef_116, AddMonoidAlgebra.liftNCRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    simp
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    rfl
  rw [map_mul, hX, Matrix.scalar_apply, Matrix.diagonal_mul]

lemma polynomial_rings_prop_of_matrix_lem_14 (φ : O →+* Matrix ι ι R₀) (o : O) (a b : ι) :
    mvpolyPolyMatrixDef_116 (M := M) φ (MvPolynomial.C o) a b = MvPolynomial.C (φ o a b) := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_976, ← MvPolynomial.monomial_zero', mvpoly_poly_eq_lem_2086 _ (by simp), MvPolynomial.monomial_zero']

lemma det_mem_of_ideal_matrix_lem {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (I : Ideal R) (A B : Matrix n n R)
    (h : ∀ a b, A a b - B a b ∈ I) : A.det - B.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact Ideal.Quotient.eq.mpr (h a b)

end Mat

section MatrixLinearNs708
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι M : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P) {e : ℕ} (Φ : CoreArithmeticNs1128 Y e) (p : M → ι)

def IsSumLtPred12 (i : M) : Derivation ℚ P.L P.L :=
  polynomialRingsDef_438 (fun c => ∑ j, sumDef_20 P (p i) j • P.pd (.inl j) c)
    (fun a b => by simp [Finset.sum_add_distrib, mul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring)

lemma sum_eq_lem_1738 (i : M) (c : P.L) : IsSumLtPred12 p i c = ∑ j, sumDef_20 P (p i) j • P.pd (.inl j) c := rfl

def sumDef_44 (i : M) : Derivation ℚ Y.E Y.E :=
  polynomialRingsDef_438 (fun g => ∑ j, sumDef_20 P (p i) j • Y.pd (.inl j) g)
    (fun a b => by simp [Finset.sum_add_distrib, smul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, smul_add, mul_smul_comm, Finset.sum_add_distrib,
        Finset.mul_sum])

lemma sum_mem_lem_734 (i : M) (g : Y.E) : sumDef_44 Y p i g = ∑ j, sumDef_20 P (p i) j • Y.pd (.inl j) g := rfl

lemma polynomial_rings_mem_lem_186 (i : M) (g : Y.E) (hg : g ∈ Φ.O) : sumDef_44 Y p i g ∈ Φ.O :=
  Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.schemes_curves_eq_lem_248 _ g hg) _

def polynomialRingsDef_980 (i : M) : Derivation ℚ Φ.O Φ.O :=
  polynomialRingsDef_438 (fun g => ⟨sumDef_44 Y p i g, polynomial_rings_mem_lem_186 Y Φ p i g g.2⟩)
    (fun a b => Subtype.ext (map_add (sumDef_44 Y p i) (a : Y.E) b))
    (fun a b => Subtype.ext (by simp))

lemma polynomial_rings_eq_lem_6532 (i : M) (g : Φ.O) : (polynomialRingsDef_980 Y Φ p i g : Y.E) = sumDef_44 Y p i g := rfl

def polynomialRingsDef_946 (a : 𝓑.WittSubspaceNs16) : Derivation ℚ P.L P.L :=
  polynomialRingsDef_438 (cont_has_deriv_mem_of_compact_lem P a) (map_add _) (fun a b => by simp [Derivation.leibniz, smul_eq_mul])

lemma sum_eq_lem_2532 (i : M) (g : Φ.O) (a b : Fin (𝓑.m + 1)) : Φ.mat (polynomialRingsDef_980 Y Φ p i g) a b = IsSumLtPred12 p i (Φ.mat g a b) := by
  have h : polynomialRingsDef_980 Y Φ p i g = ∑ j, sumDef_20 P (p i) j • (⟨_, Φ.schemes_curves_eq_lem_248 (.inl j) g g.2⟩ : Φ.O) := by
    apply Subtype.ext
    simp [polynomial_rings_eq_lem_6532, sum_mem_lem_734]
  rw [h, map_sum, sum_eq_lem_1738, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.smul_apply, Φ.prop_fld_1608, Matrix.map_apply, smul_eq_mul]

end MatrixLinearNs708

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P) {e : ℕ} (Φ : CoreArithmeticNs1128 Y e)

lemma card_le_lem_538 (q : 𝓑.WittSubspaceNs16 ⊕ ι) : ((e : P.L) - P.x q 𝓑.t) ≠ 0 := by
  intro h
  have h1 : P.x q 𝓑.t = P.x q (e : K) := by
    rw [map_natCast]
    linear_combination -h
  have h2 : 𝓑.t = (e : K) := (P.x q).toRingHom.injective h1
  apply 𝓑.transcendental
  rw [h2, ← map_natCast (algebraMap k K) e]
  exact isAlgebraic_algebraMap _

lemma polynomial_rings_eq_zero_lem_382 (j : 𝓑.WittSubspaceNs16) (q : ι) (f : K) : P.pd (.inl j) (P.x (.inr q) f) = 0 := by
  rw [P.prop_fld_2364]
  simp

lemma polynomial_rings_eq_lem_1276 (j : 𝓑.WittSubspaceNs16) :
    P.pd (.inl j) (deriv_eq_lem_12 P e) = -(((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ * deriv_eq_lem_12 P e) := by
  have hN : deriv_eq_lem_12 P e = ((e : P.L) - P.x (.inl j) 𝓑.t) * ∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t) :=
    (Finset.mul_prod_erase _ _ (mem_univ j)).symm
  have h_prod_mem_hyp_4 : P.pd (.inl j) (∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t)) = 0 := by
    apply Finset.prod_induction _ (fun x => P.pd (.inl j) x = 0)
    · intro a b ha hb
      rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro l hl
      rw [map_sub, Derivation.map_natCast, P.prop_fld_2364]
      simp [Ne.symm (Finset.ne_of_mem_erase hl)]
  have hj : P.pd (.inl j) ((e : P.L) - P.x (.inl j) 𝓑.t) = -1 := by
    rw [map_sub, Derivation.map_natCast, P.prop_fld_2364]
    simp [𝓑.prop_fld_716]
  rw [hN, Derivation.leibniz, h_prod_mem_hyp_4, hj, smul_zero, zero_add, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (card_le_lem_538 (e := e) (.inl j)), one_mul, mul_neg_one]

lemma matrix_sum_eq_lem_146 (a : 𝓑.WittSubspaceNs16) (c : P.L) :
    cont_has_deriv_mem_of_compact_lem P a c = ∑ j, (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ a j * P.pd (.inl j) c := by
  simp [cont_has_deriv_mem_of_compact_lem]

lemma matrix_eq_lem_842 (a : 𝓑.WittSubspaceNs16) (j : 𝓑.WittSubspaceNs16) :
    cont_has_deriv_mem_of_compact_lem P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ a j := by
  rw [matrix_sum_eq_lem_146]
  simp [P.prop_fld_2364, 𝓑.prop_fld_716]

lemma polynomial_rings_mem_lem_22 (q : ι) (n : ℕ) : Y.artin_galois_exists_lem_16 q n ∈ Φ.O := by
  have h0 : Y.kernel (.inr q) - ∑ j, sumDef_20 P q j • Y.kernel (.inl j) ∈ Φ.O :=
    Φ.O.sub_mem (Φ.prop_fld_1478 _) (Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.prop_fld_1478 _) _)
  have core_arithmetic_le_of_exp_norm_lem : ∀ m, (Y.pd (.inr q))^[m] (Y.kernel (.inr q) - ∑ j, sumDef_20 P q j • Y.kernel (.inl j)) ∈ Φ.O := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Φ.schemes_curves_eq_lem_248 _ _ ih
  rw [ArtinGaloisDefsNs.artin_galois_exists_lem_16, Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact Φ.O.mul_mem (Φ.O.algebraMap_mem _) (core_arithmetic_le_of_exp_norm_lem n)

lemma sum_eq_lem_2330 (q : ι) : (Φ.mat ⟨Y.artin_galois_exists_lem_16 q 0, polynomial_rings_mem_lem_22 Y Φ q 0⟩).trace =
    ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ - ∑ j, sumDef_20 P q j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ := by
  have h : (⟨Y.artin_galois_exists_lem_16 q 0, polynomial_rings_mem_lem_22 Y Φ q 0⟩ : Φ.O) =
      ⟨_, Φ.prop_fld_1478 (.inr q)⟩ - ∑ j, sumDef_20 P q j • (⟨_, Φ.prop_fld_1478 (.inl j)⟩ : Φ.O) := by
    apply Subtype.ext
    simp [ArtinGaloisDefsNs.artin_galois_exists_lem_16]
  rw [h, map_sub, map_sum, Matrix.trace_sub, Matrix.trace_sum, Φ.prop_fld_1542]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.trace_smul, Φ.prop_fld_1542, smul_eq_mul]

end Points

section ArtinGaloisNs2148
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι M : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (p : M → ι)

lemma polynomial_rings_eq_zero_lem_40 (i : M) (q : ι) (f : K) : IsSumLtPred12 p i (P.x (.inr q) f) = 0 := by
  simp [sum_eq_lem_1738, polynomial_rings_eq_zero_lem_382]

lemma sum_eq_zero_lem_218 (i : M) (e : ℕ) (q : ι) : IsSumLtPred12 p i ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ = 0 := by
  rw [sum_eq_lem_1738]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Derivation.leibniz_inv, map_sub, Derivation.map_natCast, polynomial_rings_eq_zero_lem_382]
  simp

lemma sum_eq_lem_1248 (i : M) (c : P.L) : IsSumLtPred12 p i c = ∑ a, suppCoeffDef P (.inr (p i)) a * cont_has_deriv_mem_of_compact_lem P a c := by
  simp only [sum_eq_lem_1738, sumDef_20, matrix_eq_lem_842]
  simp only [matrix_sum_eq_lem_146, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end ArtinGaloisNs2148

section Main
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P) {e : ℕ} (Φ : CoreArithmeticNs1128 Y e) (p : M → ι)

lemma polynomial_rings_prop_of_mvpoly_poly_lem_682 (h_step_hyp_51638 : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (h_step_hyp_12180 : ∀ q, h_step_hyp_51638 q = mvpolyPolySuppDef_60 (fun i => ⇑(IsSumLtPred12 p i)) q)
    (h_matrix_hyp_14 : Derivation ℚ (MvPolynomial 𝓑.WittSubspaceNs16 P.L) (MvPolynomial 𝓑.WittSubspaceNs16 P.L))
    (h_deriv_hyp_24 : ∀ q, h_matrix_hyp_14 q = mvpolyPolySuppDef_60 (fun a => ⇑(polynomialRingsDef_946 (P := P) a)) q) (q : MvPolynomial 𝓑.WittSubspaceNs16 P.L) :
    mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P (.inr (p i))) (mvpolyPolySuppDef_22 P q) = h_step_hyp_51638 (mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P (.inr (p i))) q) := by
  have hF : ∀ q, mvpolyPolySuppDef_22 P q = h_matrix_hyp_14 q := fun q => (h_deriv_hyp_24 q).symm
  have h_le_hyp_13642 : ∀ a, h_step_hyp_51638 (mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P (.inr (p i))) (MvPolynomial.X a)) = 0 := by
    intro a
    rw [mvpolyPolyDerivDef_50, MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, mvpoly_poly_eq_zero_lem_30 _ h_step_hyp_51638 h_step_hyp_12180, mvpoly_poly_sum_eq_zero_lem_8 _ h_step_hyp_51638 h_step_hyp_12180]
    simp [suppCoeffDef, polynomial_rings_eq_zero_lem_40]
  induction q using MvPolynomial.induction_on
  next c =>
    rw [hF, mvpoly_poly_sum_eq_zero_lem_8 _ h_matrix_hyp_14 h_deriv_hyp_24, mvpolyPolyDerivDef_50, mvpolyPolyDerivDef_50, map_sum, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      mvpoly_poly_sum_eq_zero_lem_8 _ h_step_hyp_51638 h_step_hyp_12180]
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, sum_eq_lem_1248,
      Finset.sum_mul, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [show ∀ b c, polynomialRingsDef_946 (P := P) b c = cont_has_deriv_mem_of_compact_lem P b c from fun _ _ => rfl]
      ring
  next f g hf hg =>
    rw [hF, map_add, ← hF, ← hF]
    simp only [mvpolyPolyDerivDef_50, map_add] at hf hg ⊢
    rw [hf, hg]
  next f a hf =>
    rw [hF, Derivation.leibniz, mvpoly_poly_eq_zero_lem_30 _ h_matrix_hyp_14 h_deriv_hyp_24, smul_zero, zero_add, smul_eq_mul, ← hF]
    have h := h_le_hyp_13642 a
    simp only [mvpolyPolyDerivDef_50, map_mul] at hf h ⊢
    rw [hf, Derivation.leibniz, h, smul_zero, zero_add, smul_eq_mul]

lemma polynomial_rings_eq_of_mvpoly_poly_lem_46 (h_step_hyp_26482 : Derivation ℚ (MvPolynomial M Φ.O) (MvPolynomial M Φ.O))
    (h_mem_hyp_2402 : ∀ q, h_step_hyp_26482 q = mvpolyPolySuppDef_60 (fun i => ⇑(polynomialRingsDef_980 Y Φ p i)) q)
    (h_step_hyp_51638 : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (h_step_hyp_12180 : ∀ q, h_step_hyp_51638 q = mvpolyPolySuppDef_60 (fun i => ⇑(IsSumLtPred12 p i)) q) (g : MvPolynomial M Φ.O) :
    mvpolyPolyMatrixDef_116 Φ.mat.toRingHom (h_step_hyp_26482 g) = (mvpolyPolyMatrixDef_116 Φ.mat.toRingHom g).map h_step_hyp_51638 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.map_apply, h_mem_hyp_2402, h_step_hyp_12180, mvpoly_poly_sum_eq_lem_62, mvpoly_poly_sum_eq_lem_62, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mvpoly_poly_eq_lem_2006, polynomial_rings_eq_of_mvpoly_poly_lem_976, polynomial_rings_eq_of_mvpoly_poly_lem_976, polynomial_rings_eq_of_mvpoly_poly_lem_550 (⇑(polynomialRingsDef_980 Y Φ p i)) (map_zero _) _ (by simp),
    polynomial_rings_eq_of_mvpoly_poly_lem_550 _ (by simp) (⇑(IsSumLtPred12 p i)) (map_zero _)]
  congr 2
  funext o
  exact sum_eq_lem_2532 Y Φ p i o a b

lemma mvpoly_poly_sum_eq_lem_56 :
    (mvpolyPolyMatrixDef_116 Φ.mat.toRingHom (∑ i, MvPolynomial.X i * MvPolynomial.C
      (⟨Y.artin_galois_exists_lem_16 (p i) 0, polynomial_rings_mem_lem_22 Y Φ (p i) 0⟩ : Φ.O))).trace =
    (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) +
      ∑ i, MvPolynomial.X i * MvPolynomial.C (-∑ j, sumDef_20 P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹) := by
  rw [map_sum, Matrix.trace_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (mvpolyPolyMatrixDef_116 Φ.mat.toRingHom (MvPolynomial.X i * MvPolynomial.C
      (⟨Y.artin_galois_exists_lem_16 (p i) 0, polynomial_rings_mem_lem_22 Y Φ (p i) 0⟩ : Φ.O))).trace =
      MvPolynomial.X i * MvPolynomial.C (Φ.mat ⟨Y.artin_galois_exists_lem_16 (p i) 0, polynomial_rings_mem_lem_22 Y Φ (p i) 0⟩).trace := by
    simp only [Matrix.trace, Matrix.diag, mvpoly_poly_eq_lem_2006, polynomial_rings_prop_of_matrix_lem_14, ← Finset.mul_sum, map_sum]
    rfl
  rw [h, sum_eq_lem_2330, sub_eq_add_neg, map_add]
  ring

end Main

section Trunc
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P) {e : ℕ} (Φ : CoreArithmeticNs1128 Y e) (p : M → ι)

lemma mvpoly_poly_matrix_mem_lem_6 (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L))
    (matrix_linear_eq_lem_5150 : Y.ArtinGaloisNs134 p κ γ) (T : PowerSeries (MvPolynomial M Φ.O))
    (hB : ∀ m β, ((PowerSeries.coeff m T).coeff β : Y.E) = (PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β)
    (n : ℕ) (a b : Fin (𝓑.m + 1)) :
    PowerSeries.X ^ n ∣ (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n, γ l j •
      (Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.artin_galois_exists_lem_16 (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a) :
        Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) (PowerSeries (MvPolynomial M P.L))) a b -
      PowerSeries.mk (fun m => mvpolyPolyMatrixDef_116 Φ.mat.toRingHom (PowerSeries.coeff m T) a b) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
  ext β
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_976, coeff_eq_of_mvpoly_poly_lem_334 _ (by simp)]
  have hu : (PowerSeries.coeff m T).coeff β = algebraMap P.L Φ.O ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β •
        (⟨Y.artin_galois_exists_lem_16 (p l) j, polynomial_rings_mem_lem_22 Y Φ (p l) j⟩ : Φ.O) := by
    apply Subtype.ext
    rw [hB, matrix_linear_eq_lem_5150.2]
    simp
  have h_eq_hyp_8270 : ∀ l j, Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.artin_galois_exists_lem_16 (p l) j) = Φ.mat ⟨_, polynomial_rings_mem_lem_22 Y Φ (p l) j⟩ := fun l j => by
    unfold CoreArithmeticNs1128.combinatorics_graph_ne_zero_of_fin_place_lem
    simp [polynomial_rings_mem_lem_22 Y Φ (p l) j]
  have h_eq_zero_hyp_128 : ∀ (q : MvPolynomial M P.L) (x : P.L) β, (q * MvPolynomial.C x).coeff β = q.coeff β * x :=
    fun q x β => by rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
  have hsum : ∀ F : M → ℕ → P.L, ∑ l, ∑ j ∈ range n, (PowerSeries.coeff m (γ l j)).coeff β * F l j =
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β * F l j := by
    intro F
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_subset (Finset.range_mono hm.le) fun j _ hj => ?_).symm
    have hz := PowerSeries.X_pow_dvd_iff.mp (matrix_linear_eq_lem_5150.1 l j) m (by simp at hj; omega)
    simp [hz]
  rw [hu]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, h_eq_hyp_8270, smul_eq_mul,
    map_add, map_sum, PowerSeries.coeff_mul_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, Matrix.algebraMap_matrix_apply, map_smul]
  by_cases hab : a = b
  · subst hab
    simp [hsum, h_eq_zero_hyp_128]
  · simp [hab, hsum, h_eq_zero_hyp_128]

end Trunc

end PolynomialRingsStepNs

open PolynomialRingsStepNs in
theorem polynomial_rings_eq_lem_5440 : PolynomialRingsStepNs := by
  intro h_step_hyp_57022 hps k K _ _ _ _ 𝓑 ι M _ _ P Y e Φ p κ γ matrix_linear_eq_lem_5150 n
  obtain ⟨h_step_hyp_26482, h_mem_hyp_2402⟩ := (hps Φ.O M (polynomialRingsDef_980 Y Φ p)).1
  obtain ⟨h_step_hyp_51638, h_step_hyp_12180⟩ := (hps P.L M (IsSumLtPred12 p)).1
  obtain ⟨h_matrix_hyp_14, h_deriv_hyp_24⟩ := (hps P.L 𝓑.WittSubspaceNs16 (polynomialRingsDef_946 (P := P))).1
  set mvpolyPolyInjDef_2 : MvPolynomial M Φ.O :=
    ∑ i, MvPolynomial.X i * MvPolynomial.C (⟨Y.artin_galois_exists_lem_16 (p i) 0, polynomial_rings_mem_lem_22 Y Φ (p i) 0⟩ : Φ.O) with h_mem_hyp_1946
  have hB : ∀ m β, ((PowerSeries.coeff m (mvpolyPolyDef_18 h_step_hyp_26482 mvpolyPolyInjDef_2)).coeff β : Y.E) =
      (PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β := by
    intro m β
    have h1 : mvpolyPolyDef_18 (⇑h_step_hyp_26482) mvpolyPolyInjDef_2 = mvpolyPolyDef_18 (mvpolyPolySuppDef_60 fun i => ⇑(polynomialRingsDef_980 Y Φ p i)) mvpolyPolyInjDef_2 := by
      congr 1
      funext q
      exact h_mem_hyp_2402 q
    have h2 : MvPolynomial.map Φ.O.val.toRingHom mvpolyPolyInjDef_2 =
        ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.artin_galois_exists_lem_16 (p i) 0) := by
      simp [h_mem_hyp_1946]
    have h3 := (hps Φ.O M (polynomialRingsDef_980 Y Φ p)).2 Y.E (sumDef_44 Y p) Φ.O.val.toRingHom (fun _ _ => rfl) mvpolyPolyInjDef_2 m
    rw [h2] at h3
    have h4 := congrArg (fun q => q.coeff β) h3
    rw [MvPolynomial.coeff_map] at h4
    rw [h1]
    exact h4.symm
  obtain ⟨-, -, -, diff_det_eq_of_matrix_lem_6⟩ := h_step_hyp_57022 (MvPolynomial M Φ.O) h_step_hyp_26482
  have hA := diff_det_eq_of_matrix_lem_6 (MvPolynomial M P.L) (Fin (𝓑.m + 1)) h_step_hyp_51638 (mvpolyPolyMatrixDef_116 Φ.mat.toRingHom)
    (polynomial_rings_eq_of_mvpoly_poly_lem_46 Y Φ p h_step_hyp_26482 h_mem_hyp_2402 h_step_hyp_51638 h_step_hyp_12180) mvpolyPolyInjDef_2
  obtain ⟨h_eq_hyp_1612, h_exp_hyp_44, h_step_hyp_25686, -⟩ := h_step_hyp_57022 (MvPolynomial M P.L) h_step_hyp_51638
  rw [mvpoly_poly_sum_eq_lem_56, h_eq_hyp_1612, h_exp_hyp_44] at hA
  · have core_arithmetic_eq_lem_15176 : h_step_hyp_51638 (MvPolynomial.C (deriv_eq_lem_12 P e)) = (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, sumDef_20 P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) * MvPolynomial.C (deriv_eq_lem_12 P e) := by
      rw [mvpoly_poly_sum_eq_zero_lem_8 _ h_step_hyp_51638 h_step_hyp_12180, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_eq_lem_1738, mul_assoc, ← map_mul]
      congr 2
      simp only [polynomial_rings_eq_lem_1276, smul_eq_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (c : P.L) (q : MvPolynomial 𝓑.WittSubspaceNs16 P.L),
        mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P (.inr (p i))) (c • q) = c • mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P (.inr (p i))) q :=
      fun c q => map_smul (MvPolynomial.aeval _) c q
    have hC : mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P (.inr (p i))) (MvPolynomial.C (deriv_eq_lem_12 P e)) = MvPolynomial.C (deriv_eq_lem_12 P e) :=
      MvPolynomial.aeval_C _ _
    have core_arithmetic_le_of_exp_norm_lem : ∀ r q, mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P (.inr (p i))) ((mvpolyPolySuppDef_22 P)^[r] q) =
        (⇑h_step_hyp_51638)^[r] (mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P (.inr (p i))) q) := by
      intro r
      induction r with
      | zero => exact fun q => rfl
      | succ r ih =>
        intro q
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', polynomial_rings_prop_of_mvpoly_poly_lem_682 p h_step_hyp_51638 h_step_hyp_12180 h_matrix_hyp_14 h_deriv_hyp_24, ih]
    have hT : PowerSeries.C (MvPolynomial.C (deriv_eq_lem_12 P e)) * mvpolyPolyDef_18 h_step_hyp_51638 (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, sumDef_20 P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) =
        mvpolyPolyDef_1348 P p (deriv_eq_lem_12 P e) := by
      ext m
      rw [PowerSeries.coeff_C_mul, h_step_hyp_25686 _ _ m core_arithmetic_eq_lem_15176, mvpolyPolyDef_1348, PowerSeries.coeff_mk, absDef_358, polynomial_rings_eq_of_mvpoly_poly_lem_560, core_arithmetic_le_of_exp_norm_lem, hC,
        ← algebraMap_smul P.L ((m.factorial : ℚ)⁻¹)]
      congr 1
      simp
    have key : ∀ c D₁ D₂ E t : PowerSeries (MvPolynomial M P.L), PowerSeries.X ^ n ∣ D₁ - D₂ → D₂ = E * t →
        PowerSeries.X ^ n ∣ c * D₁ - E * (c * t) := by
      intro c D₁ D₂ E t h h2
      rw [show c * D₁ - E * (c * t) = c * (D₁ - D₂) by rw [h2]; ring]
      exact dvd_mul_of_dvd_right h _
    rw [← hT]
    refine key _ _ _ _ _ ?_ hA
    rw [← Ideal.mem_span_singleton]
    refine det_mem_of_ideal_matrix_lem _ _ _ fun a b => Ideal.mem_span_singleton.mpr ?_
    rw [Matrix.of_apply]
    exact mvpoly_poly_matrix_mem_lem_6 Y Φ p κ γ matrix_linear_eq_lem_5150 _ hB n a b
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, mvpoly_poly_eq_zero_lem_30 _ h_step_hyp_51638 h_step_hyp_12180, mvpoly_poly_sum_eq_zero_lem_8 _ h_step_hyp_51638 h_step_hyp_12180]
    simp [sum_eq_zero_lem_218]

end Corollaries.Curves
