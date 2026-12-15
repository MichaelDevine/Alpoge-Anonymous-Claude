module
public import Proofs.PolynomialRings.AbelianHeightsIdealLtPred4
public import Proofs.CoreArithmetic.PolynomialRingsNs28CoreArithmeticStruct70
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceStruct322
public import Proofs.PolynomialRings.CoreArithmeticNs3048PolynomialRings352
public import Proofs.MatrixLinear.CoreArithmeticNs3048MatrixLinearStruct198
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial
open scoped TensorProduct Pointwise

variable {g M : ℕ}

namespace PolynomialRingsNs1208

variable (P : PolynomialRingsNs1208 g M)

private theorem prime_eq_lem_210 : P.mvpolyPolyIdealDef_2.IsPrime := RingHom.ker_isPrime _

attribute [local instance] prime_eq_lem_210

private def matrixLinearDef_18 : P.coreArithmeticDef_68 →ₐ[ℤ] WittSubspaceStruct322 g :=
  Ideal.Quotient.liftₐ P.mvpolyPolyIdealDef_2 (aeval P.wittSubspaceDef_824) fun G hG => (P.polynomial_rings_iff_of_mvpoly_poly_lem_6 G).1 hG

private theorem matrix_linear_eq_lem_2408 (G : MvPolynomial P.WittSubspaceNs16 ℤ) :
    P.matrixLinearDef_18 (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G) = aeval P.wittSubspaceDef_824 G := rfl

private theorem inj_prop_lem_54 : Function.Injective P.matrixLinearDef_18 :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((P.polynomial_rings_iff_of_mvpoly_poly_lem_6 G).2 hx)

private instance h_step_hyp_11888 : CharZero (WittSubspaceStruct322 g) := algebraRat.charZero _

private instance h_step_hyp_61010 : CharZero P.coreArithmeticDef_68 :=
  charZero_of_injective_algebraMap (R := ℤ) fun a b h => by
    have := congrArg P.matrixLinearDef_18 h
    rwa [AlgHom.commutes, AlgHom.commutes, algebraMap_int_eq, eq_intCast, eq_intCast, Int.cast_inj] at this

private abbrev zeta : P.coreArithmeticDef_68 := Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inr P.root))

private theorem witt_subspace_ne_zero_lem_274 : P.matrixLinearDef_18 P.zeta = algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M) := by
  rw [matrix_linear_eq_lem_2408, aeval_X, wittSubspaceDef_824, Sum.elim_inr, P.polynomial_rings_eq_lem_1064]

private theorem witt_subspace_prop_lem_158 (hM : M ≠ 0) :
    IsPrimitiveRoot (P.matrixLinearDef_18 P.zeta) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  rw [witt_subspace_ne_zero_lem_274, matrixLinearDef_1310]
  exact h.map_of_injective (algebraMap ℂ (WittSubspaceStruct322 g)).injective

private theorem poly_ne_zero_lem_58 (hM : M ≠ 0) : IsIntegral ℤ P.zeta :=
  (isIntegral_algHom_iff P.matrixLinearDef_18 P.inj_prop_lem_54).1
    ((P.witt_subspace_prop_lem_158 hM).isIntegral (by positivity))

private theorem poly_eq_lem_342 (hM : M ≠ 0) : minpoly ℤ P.zeta = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [← minpoly.algHom_eq P.matrixLinearDef_18 P.inj_prop_lem_54]
  exact (Polynomial.cyclotomic_eq_minpoly (P.witt_subspace_prop_lem_158 hM) (by positivity)).symm

private abbrev wittSubspaceDef_528 : P.IsIdealLtPred4 := ⟨P.zeta, Algebra.self_mem_adjoin_singleton ℤ _⟩

private def polynomialRingsDef_2 (hM : M ≠ 0) : PowerBasis ℤ P.IsIdealLtPred4 := Algebra.adjoin.powerBasis' (P.poly_ne_zero_lem_58 hM)

private theorem poly_ne_zero_lem_12 (hM : M ≠ 0) : (P.polynomialRingsDef_2 hM).gen = P.wittSubspaceDef_528 := by
  rw [polynomialRingsDef_2, Algebra.adjoin.powerBasis'_gen]

private theorem poly_eq_lem_70 (hM : M ≠ 0) :
    minpoly ℤ (P.polynomialRingsDef_2 hM).gen = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [polynomialRingsDef_2, ← Algebra.adjoin.powerBasis'_minpoly_gen, P.poly_eq_lem_342 hM]

private def polyDef_68 (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.IsIdealLtPred4 →ₐ[ℤ] k :=
  (P.polynomialRingsDef_2 hM).lift ω (by rw [P.poly_eq_lem_70 hM]; exact hω)

private theorem witt_subspace_eq_of_poly_lem_4 (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.polyDef_68 hM ω hω P.wittSubspaceDef_528 = ω := by
  rw [← P.poly_ne_zero_lem_12 hM, polyDef_68, PowerBasis.lift_gen]

private theorem witt_subspace_ne_zero_lem_86 (hM : M ≠ 0) {f : P.IsIdealLtPred4} (hf : f ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ f ∣ (n : P.IsIdealLtPred4) := by
  have := (P.polynomialRingsDef_2 hM).finite
  have hI : IsIntegral ℤ f := Algebra.IsIntegral.isIntegral f
  obtain ⟨n, hn, core_arithmetic_le_lem_1142⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem hf (Ideal.mem_span_singleton_self f) hI)
  exact ⟨n, core_arithmetic_le_lem_1142, by simpa using Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hn)⟩

private theorem polynomial_rings_ne_zero_lem_408 {k : Type} [Field k] {p : ℕ} [CharP k p] {n : ℤ} (h : ¬p ∣ n.natAbs) :
    (n : k) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff k p, Int.natCast_dvd]
  exact h

private theorem witt_subspace_prop_lem_442 {k : Type} [Field k] [Algebra P.IsIdealLtPred4 k] {f : P.IsIdealLtPred4} {n : ℤ}
    (matrix_eq_lem_224 : f ∣ (n : P.IsIdealLtPred4)) (hn : (n : k) ≠ 0) : IsUnit (algebraMap P.IsIdealLtPred4 k f) := by
  have h := map_dvd (algebraMap P.IsIdealLtPred4 k) matrix_eq_lem_224
  rw [map_intCast] at h
  exact isUnit_of_dvd_unit h (Ne.isUnit hn)

private theorem witt_subspace_eq_lem_1440 {S : Type*} [Ring S] {f₁ f₂ : P.IsIdealLtPred4 →+* S}
    (h : f₁ P.wittSubspaceDef_528 = f₂ P.wittSubspaceDef_528) : f₁ = f₂ := by
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  | algebraMap r =>
    change f₁ (algebraMap ℤ P.IsIdealLtPred4 r) = f₂ (algebraMap ℤ P.IsIdealLtPred4 r)
    rw [eq_intCast, map_intCast, map_intCast]
  | add x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ + ⟨y, hy⟩) = f₂ (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ * ⟨y, hy⟩) = f₂ (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]

private def mvpolyPolyIdealDef_128 (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.WittSubspaceNs16 k) :=
  P.mvpolyPolyIdealDef_2.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

section CoreArithmeticNs1128

variable {k : Type} [Field k] [Algebra P.IsIdealLtPred4 k]

private def mvpolyPolyIdealDef_98 (ω : k) : P.coreArithmeticDef_68 →+* MvPolynomial P.WittSubspaceNs16 k ⧸ P.mvpolyPolyIdealDef_128 k ω :=
  Ideal.Quotient.lift P.mvpolyPolyIdealDef_2 ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem witt_subspace_eq_lem_598 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω) (d : P.IsIdealLtPred4) :
    P.mvpolyPolyIdealDef_98 ω (algebraMap P.IsIdealLtPred4 P.coreArithmeticDef_68 d) = algebraMap P.IsIdealLtPred4 _ d := by
  have h := P.witt_subspace_eq_lem_1440 (f₁ := (P.mvpolyPolyIdealDef_98 ω).comp (algebraMap P.IsIdealLtPred4 P.coreArithmeticDef_68))
    (f₂ := algebraMap P.IsIdealLtPred4 (MvPolynomial P.WittSubspaceNs16 k ⧸ P.mvpolyPolyIdealDef_128 k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.IsIdealLtPred4 k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def mvpolyPolyDef_120 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω) :
    k ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68 →ₐ[k] MvPolynomial P.WittSubspaceNs16 k ⧸ P.mvpolyPolyIdealDef_128 k ω :=
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    { P.mvpolyPolyIdealDef_98 ω with commutes' := P.witt_subspace_eq_lem_598 ω hω } fun _ _ => Commute.all _ _

private abbrev mvpolyPolyIdealDef_136 (i : P.WittSubspaceNs16) : k ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68 := (1 : k) ⊗ₜ Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X i)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_328 (G : MvPolynomial P.WittSubspaceNs16 ℤ) :
    aeval (P.mvpolyPolyIdealDef_136 (k := k)) (MvPolynomial.map (Int.castRingHom k) G) =
      (1 : k) ⊗ₜ Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G := by
  set f := (aeval (P.mvpolyPolyIdealDef_136 (k := k))).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (Algebra.TensorProduct.includeRight (R := P.IsIdealLtPred4) (A := k)).toRingHom.comp
    (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2)
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by simp [f, f']
  exact RingHom.congr_fun h G

private theorem witt_subspace_le_lem_822 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω) :
    P.mvpolyPolyIdealDef_128 k ω ≤ RingHom.ker (aeval (P.mvpolyPolyIdealDef_136 (k := k))) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, P.witt_subspace_prop_of_mvpoly_poly_lem_328,
      Ideal.Quotient.eq_zero_iff_mem.2 hG, TensorProduct.tmul_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub,
      P.witt_subspace_prop_of_mvpoly_poly_lem_328, aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero]
    have h1 : Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inr P.root)) = algebraMap P.IsIdealLtPred4 P.coreArithmeticDef_68 P.wittSubspaceDef_528 := rfl
    refine (congrArg (fun x => (1 : k) ⊗ₜ[P.IsIdealLtPred4] x) h1).trans ?_
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, hω]

private def mvpolyPolyDef_788 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω) :
    MvPolynomial P.WittSubspaceNs16 k ⧸ P.mvpolyPolyIdealDef_128 k ω →ₐ[k] k ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68 :=
  Ideal.Quotient.liftₐ _ (aeval (P.mvpolyPolyIdealDef_136 (k := k))) fun _ hG => P.witt_subspace_le_lem_822 ω hω hG

private theorem ideal_eq_of_mvpoly_poly_lem_24 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω) (F : MvPolynomial P.WittSubspaceNs16 k) :
    P.mvpolyPolyDef_788 ω hω (Ideal.Quotient.mk _ F) = aeval (P.mvpolyPolyIdealDef_136 (k := k)) F := rfl

private theorem mvpoly_poly_ideal_eq_lem_40 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω) (a : k)
    (G : MvPolynomial P.WittSubspaceNs16 ℤ) : P.mvpolyPolyDef_120 ω hω (a ⊗ₜ Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def mvpolyPolyDef_860 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω) :
    k ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68 ≃ₐ[k] MvPolynomial P.WittSubspaceNs16 k ⧸ P.mvpolyPolyIdealDef_128 k ω :=
  AlgEquiv.ofAlgHom (P.mvpolyPolyDef_120 ω hω) (P.mvpolyPolyDef_788 ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.mvpoly_poly_ideal_eq_lem_40 ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [ideal_eq_of_mvpoly_poly_lem_24, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [mvpoly_poly_ideal_eq_lem_40, ideal_eq_of_mvpoly_poly_lem_24, P.witt_subspace_prop_of_mvpoly_poly_lem_328, Algebra.TensorProduct.tmul_mul_tmul])

private theorem mvpoly_poly_ideal_eq_lem_50 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω) (G : MvPolynomial P.WittSubspaceNs16 ℤ) :
    P.mvpolyPolyDef_860 ω hω ((1 : k) ⊗ₜ Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G) =
      Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := by
  simp [mvpolyPolyDef_860, mvpoly_poly_ideal_eq_lem_40]

end CoreArithmeticNs1128

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_52 {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun i => if w i = 0 then X i else 0) F = weightedHomogeneousComponent w 0 F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w u c rfl)]
    have hsum : Finsupp.weight w u = ∑ i ∈ u.support, u i * w i := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      rfl
    split_ifs with h
    · rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have matrix_linear_eq_zero_lem_1390 : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 matrix_linear_eq_zero_lem_1390).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem mvpoly_poly_abs_eq_lem_48 (s : P.WittSubspaceNs16) : WittSubspaceNs854 (P.mvpolyPolyIdealDef s) (P.wittSubspaceDef_824 s) := by
  cases s with
  | inl a => exact witt_subspace_prop_lem_36 (matrix_linear_eq_lem_3666 M a)
  | inr y => exact P.prop_fld_2058 y

private def mvpolyPolyDef_608 (R : Type) [CommRing R] : MvPolynomial P.WittSubspaceNs16 R →ₐ[R] MvPolynomial P.WittSubspaceNs16 R :=
  aeval fun i => if P.mvpolyPolyIdealDef i = 0 then X i else 0

private theorem mvpoly_poly_weighted_homog_eq_zero_lem_8 {G : MvPolynomial P.WittSubspaceNs16 ℤ} (hG : G ∈ P.mvpolyPolyIdealDef_2) : P.mvpolyPolyDef_608 ℤ G ∈ P.mvpolyPolyIdealDef_2 := by
  rw [mvpolyPolyDef_608, witt_subspace_eq_zero_of_mvpoly_poly_lem_52, P.polynomial_rings_iff_of_mvpoly_poly_lem_6]
  exact witt_subspace_eq_zero_of_mvpoly_poly_lem_34 P.mvpoly_poly_abs_eq_lem_48 ((P.polynomial_rings_iff_of_mvpoly_poly_lem_6 G).1 hG) 0

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_58 {G : MvPolynomial P.WittSubspaceNs16 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.mvpolyPolyIdealDef d) : P.mvpolyPolyDef_608 ℤ G = 0 := by
  classical
  rw [mvpolyPolyDef_608, witt_subspace_eq_zero_of_mvpoly_poly_lem_52, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem mvpoly_poly_eq_lem_1482 (k : Type) [CommRing k] (G : MvPolynomial P.WittSubspaceNs16 ℤ) :
    P.mvpolyPolyDef_608 k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (P.mvpolyPolyDef_608 ℤ G) := by
  set f := (P.mvpolyPolyDef_608 k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (P.mvpolyPolyDef_608 ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', mvpolyPolyDef_608, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem ideal_dvd_of_mvpoly_poly_lem {G : MvPolynomial P.WittSubspaceNs16 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.mvpolyPolyIdealDef d) {n : ℤ} (hn : n ≠ 0) :
    ¬Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G ∣ (n : P.coreArithmeticDef_68) := by
  rintro ⟨c, hc⟩
  let π := Ideal.quotientMap P.mvpolyPolyIdealDef_2 (P.mvpolyPolyDef_608 ℤ).toRingHom fun _ h => P.mvpoly_poly_weighted_homog_eq_zero_lem_8 h
  have h := congrArg π hc
  simp only [π, map_intCast, map_mul, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    P.witt_subspace_eq_zero_of_mvpoly_poly_lem_58 hd hG, map_zero, zero_mul] at h
  exact hn (Int.cast_eq_zero.1 h)

private theorem witt_subspace_le_lem_690 {k : Type} [Field k] (ω : k) :
    P.mvpolyPolyIdealDef_128 k ω ≤ (P.mvpolyPolyIdealDef_128 k ω).comap (P.mvpolyPolyDef_608 k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, P.mvpoly_poly_eq_lem_1482]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (P.mvpoly_poly_weighted_homog_eq_zero_lem_8 hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : P.mvpolyPolyDef_608 k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [mvpolyPolyDef_608, mvpolyPolyIdealDef, P.prop_fld_2038]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem mvpoly_poly_ideal_ne_lem {k : Type} [Field k] (ω : k) [Nontrivial (MvPolynomial P.WittSubspaceNs16 k ⧸ P.mvpolyPolyIdealDef_128 k ω)]
    {G₁ G₂ : MvPolynomial P.WittSubspaceNs16 ℤ} (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.mvpolyPolyIdealDef d₁ ∧
      G₂.IsWeightedHomogeneous P.mvpolyPolyIdealDef d₂) :
    Ideal.span {Ideal.Quotient.mk (P.mvpolyPolyIdealDef_128 k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.mvpolyPolyIdealDef_128 k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  obtain ⟨d₁, d₂, h₁, h₂, hG₁, hG₂⟩ := hpos
  let π := Ideal.quotientMap (P.mvpolyPolyIdealDef_128 k ω) (P.mvpolyPolyDef_608 k).toRingHom (P.witt_subspace_le_lem_690 ω)
  have det_exists_lem_30 : ∀ (G : MvPolynomial P.WittSubspaceNs16 ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.mvpolyPolyIdealDef d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, P.mvpoly_poly_eq_lem_1482,
      P.witt_subspace_eq_zero_of_mvpoly_poly_lem_58 hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (P.mvpolyPolyIdealDef_128 k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.mvpolyPolyIdealDef_128 k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact det_exists_lem_30 G₁ d₁ h₁ hG₁; exact det_exists_lem_30 G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.WittSubspaceNs16 k ⧸ P.mvpolyPolyIdealDef_128 k ω) ∈ RingHom.ker π := hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private def wittSubspaceDef_8 : P.coreArithmeticDef_68 →+* P.ring :=
  (P.matrixLinearDef_18 : P.coreArithmeticDef_68 →+* WittSubspaceStruct322 g).codRestrict P.ring fun x => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact P.mvpoly_poly_abs_mem_lem G

private theorem mvpoly_poly_inj_exists_lem : Function.Injective P.wittSubspaceDef_8 := fun _ _ h =>
  P.inj_prop_lem_54 (congrArg Subtype.val h)

theorem mvpoly_poly_eq_lem_70 {z : WittSubspaceStruct322 g} (hz : z ∈ P.ring) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ G : MvPolynomial P.WittSubspaceNs16 ℤ, (n : WittSubspaceStruct322 g) * z = aeval P.wittSubspaceDef_824 G := by
  rw [ring] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_ne_zero, X i, by simp⟩
  | algebraMap q =>
    refine ⟨q.den, by exact_mod_cast q.den_nz, C q.num, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast, Rat.cast_def]
    push_cast
    field_simp
  | add x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, C n₂ * G₁ + C n₁ * G₂, ?_⟩
    simp only [map_add, map_mul, map_intCast, eq_intCast]
    rw [← h₁, ← h₂]
    push_cast
    ring
  | mul x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, G₁ * G₂, ?_⟩
    rw [map_mul, ← h₁, ← h₂]
    push_cast
    ring

private theorem witt_subspace_eq_lem_1414 (hM : M ≠ 0) (K : Type) [Field K] [Algebra P.IsIdealLtPred4 K]
    [IsFractionRing P.IsIdealLtPred4 K] :
    ∃ e : K ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68 ≃+* P.ring, ∀ a : P.coreArithmeticDef_68, e ((1 : K) ⊗ₜ a) = P.wittSubspaceDef_8 a := by
  let : Algebra P.coreArithmeticDef_68 P.ring := P.wittSubspaceDef_8.toAlgebra
  let S := Algebra.algebraMapSubmonoid P.coreArithmeticDef_68 (nonZeroDivisors P.IsIdealLtPred4)
  have hloc : IsLocalization S P.ring := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, d, hd, rfl⟩
      obtain ⟨n, hn, c, hc⟩ := P.witt_subspace_ne_zero_lem_86 hM (nonZeroDivisors.ne_zero hd)
      have hmul : algebraMap P.coreArithmeticDef_68 P.ring (algebraMap P.IsIdealLtPred4 P.coreArithmeticDef_68 d) *
          algebraMap P.coreArithmeticDef_68 P.ring (algebraMap P.IsIdealLtPred4 P.coreArithmeticDef_68 c) = (n : P.ring) := by
        rw [← map_mul, ← map_mul, ← hc, map_intCast, map_intCast]
      have hu : IsUnit (n : P.ring) := by
        rw [← map_intCast (algebraMap ℚ P.ring)]
        exact (Ne.isUnit (Int.cast_ne_zero.2 hn)).map _
      exact isUnit_of_mul_isUnit_left (hmul ▸ hu)
    · intro z
      obtain ⟨n, hn, G, hG⟩ := P.mvpoly_poly_eq_lem_70 z.2
      have h_le_hyp_7018 : (n : P.IsIdealLtPred4) ≠ 0 := fun h => hn (by
        have h' := congrArg (algebraMap P.IsIdealLtPred4 P.coreArithmeticDef_68) h
        rw [map_intCast, map_zero] at h'
        exact_mod_cast h')
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, (n : P.IsIdealLtPred4), mem_nonZeroDivisors_of_ne_zero h_le_hyp_7018, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change (z : WittSubspaceStruct322 g) * P.matrixLinearDef_18 (algebraMap P.IsIdealLtPred4 P.coreArithmeticDef_68 (n : P.IsIdealLtPred4)) =
        P.matrixLinearDef_18 (Ideal.Quotient.mk _ G)
      rw [map_intCast, map_intCast, mul_comm, hG]
      rfl
    · intro x y h
      exact ⟨1, by rw [P.mvpoly_poly_inj_exists_lem h]⟩
  let : Algebra P.coreArithmeticDef_68 (K ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization S (K ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68) := IsLocalization.tensorRight K (nonZeroDivisors P.IsIdealLtPred4)
  let e := IsLocalization.algEquiv S (K ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68) P.ring
  refine ⟨e.toRingEquiv, fun a => ?_⟩
  have h := e.commutes a
  rw [Algebra.TensorProduct.right_algebraMap_apply] at h
  exact h

private theorem witt_subspace_prop_of_ideal_lem {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have h_mem_hyp_2074 : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ h_mem_hyp_2074).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem witt_subspace_prop_lem_8 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {r : R}
    (h : IsSMulRegular R r) : IsSMulRegular S (e r) := fun x y hxy => by
  have h' : r • e.symm x = r • e.symm y := by
    simp only [smul_eq_mul] at hxy ⊢
    rw [← e.symm_apply_apply r, ← map_mul, ← map_mul, hxy]
  exact e.symm.injective (h h')

private theorem witt_subspace_prop_of_ideal_lem_2 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R)
    {r : R} (h : IsSMulRegular (R ⧸ I) r) : IsSMulRegular (S ⧸ I.map e) (e r) := by
  let q := Ideal.quotientEquiv I (I.map e) e rfl
  have key : ∀ z, e r • q z = q (r • z) := fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [q, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
    rfl
  intro x y hxy
  obtain ⟨x, rfl⟩ := q.surjective x
  obtain ⟨y, rfl⟩ := q.surjective y
  change e r • q x = e r • q y at hxy
  rw [key, key] at hxy
  rw [h (q.injective hxy)]

private theorem ideal_eq_lem_398 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (r : R) :
    (Ideal.span {r}).map e = Ideal.span {e r} := by
  rw [Ideal.map_span, Set.image_singleton]

private theorem witt_subspace_prop_lem_408 {R : Type*} [CommRing R] [IsDomain R] {x : R} (hx : x ≠ 0) :
    IsSMulRegular R x := fun _ _ h => mul_left_cancel₀ hx h

private theorem witt_subspace_prop_lem_684 (log_height_finrank_le_lem_62 : LinIndepStruct8 g M) [inst : Algebra P.IsIdealLtPred4 ℂ] :
    IsDomain (ℂ ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68) := by
  have h := P.polynomial_rings_prop_lem_1686 log_height_finrank_le_lem_62 (algebraMap P.IsIdealLtPred4 ℂ)
  rwa [show (algebraMap P.IsIdealLtPred4 ℂ).toAlgebra = inst from Algebra.algebra_ext _ _ fun _ => rfl] at h

private theorem witt_subspace_prop_of_mvpoly_poly_lem_60 (hM : M ≠ 0) (h_step_hyp_37434 : PolynomialRingsNs28.IsIdealExistsPred46) (K : Type) [Field K]
    [Algebra P.IsIdealLtPred4 K] [IsFractionRing P.IsIdealLtPred4 K] {G₁ G₂ : MvPolynomial P.WittSubspaceNs16 ℤ}
    (hG₁ : G₁ ∉ P.mvpolyPolyIdealDef_2)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : WittSubspaceStruct322 g) = aeval P.wittSubspaceDef_824 G₁ → (x₂ : WittSubspaceStruct322 g) = aeval P.wittSubspaceDef_824 G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    {d₁ : ℕ} (hd₁ : 0 < d₁) (h_weighted_homog_hyp_14 : G₁.IsWeightedHomogeneous P.mvpolyPolyIdealDef d₁) :
    ∃ f : P.IsIdealLtPred4, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra P.IsIdealLtPred4 F],
      IsUnit (algebraMap P.IsIdealLtPred4 F f) →
        IsSMulRegular (F ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68) ((1 : F) ⊗ₜ[P.IsIdealLtPred4] Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G₁) ∧
        IsSMulRegular (F ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68) ((1 : F) ⊗ₜ[P.IsIdealLtPred4] Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G₂) ∧
        IsSMulRegular ((F ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68) ⧸
            Ideal.span {(1 : F) ⊗ₜ[P.IsIdealLtPred4] Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G₁})
          ((1 : F) ⊗ₜ[P.IsIdealLtPred4] Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G₂) := by
  have := (P.polynomialRingsDef_2 hM).finite
  have : Algebra.FiniteType P.IsIdealLtPred4 P.coreArithmeticDef_68 := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : IsNoetherianRing P.IsIdealLtPred4 := Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨E, hE⟩ := P.witt_subspace_eq_lem_1414 hM K
  have h_exp_le_hyp_114 : ∀ a, E.symm (P.wittSubspaceDef_8 a) = (1 : K) ⊗ₜ a := fun a =>
    E.symm_apply_eq.2 (hE a).symm
  have h_step_hyp_34394 := hreg (P.wittSubspaceDef_8 (Ideal.Quotient.mk _ G₁)) (P.wittSubspaceDef_8 (Ideal.Quotient.mk _ G₂)) rfl rfl
  have hx₁ : P.wittSubspaceDef_8 (Ideal.Quotient.mk _ G₁) ≠ 0 := fun h =>
    hG₁ (Ideal.Quotient.eq_zero_iff_mem.1 (P.mvpoly_poly_inj_exists_lem (h.trans (map_zero _).symm)))
  have hx₂ : P.wittSubspaceDef_8 (Ideal.Quotient.mk _ G₂) ≠ 0 := by
    intro h
    rw [h] at h_step_hyp_34394
    have h_step_hyp_48100 : (1 : P.ring ⧸ Ideal.span {P.wittSubspaceDef_8 (Ideal.Quotient.mk _ G₁)}) = 0 :=
      h_step_hyp_34394 (a₁ := 1) (a₂ := 0) (by simp)
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h_step_hyp_48100
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_48100
    obtain ⟨n, hn, H, hH⟩ := P.mvpoly_poly_eq_lem_70 v.2
    refine P.ideal_dvd_of_mvpoly_poly_lem hd₁ h_weighted_homog_hyp_14 hn ⟨Ideal.Quotient.mk _ H, P.inj_prop_lem_54 ?_⟩
    have hv' := congrArg (fun w : P.ring => (n : WittSubspaceStruct322 g) * (w : WittSubspaceStruct322 g)) core_arithmetic_eq_lem_15176
    simp only [Subalgebra.coe_one, mul_one, Subalgebra.coe_mul] at hv'
    rw [map_intCast, map_mul, hv', P.matrix_linear_eq_lem_2408 H, ← hH]
    change (n : WittSubspaceStruct322 g) * (P.matrixLinearDef_18 (Ideal.Quotient.mk _ G₁) * v) =
      P.matrixLinearDef_18 (Ideal.Quotient.mk _ G₁) * ((n : WittSubspaceStruct322 g) * v)
    ring
  have r₁ := witt_subspace_prop_lem_8 E.symm (witt_subspace_prop_lem_408 hx₁)
  have r₂ := witt_subspace_prop_lem_8 E.symm (witt_subspace_prop_lem_408 hx₂)
  have r₃ := witt_subspace_prop_of_ideal_lem_2 E.symm _ h_step_hyp_34394
  rw [ideal_eq_lem_398, h_exp_le_hyp_114] at r₃
  rw [h_exp_le_hyp_114] at r₁ r₂ r₃
  exact h_step_hyp_37434 P.IsIdealLtPred4 K P.coreArithmeticDef_68 _ _ r₁ r₂ r₃

end PolynomialRingsNs1208

theorem PolynomialRingsNs1208.log_eventually_lem_32 (h_step_hyp_37434 : PolynomialRingsNs28.IsIdealExistsPred46) (log_height_finrank_le_lem_62 : LinIndepStruct8 g M)
    (P : PolynomialRingsNs1208 g M) (s : Finset (MvPolynomial P.WittSubspaceNs16 ℤ)) (hs : ∀ G ∈ s, G ∉ P.mvpolyPolyIdealDef_2)
    (G₁ G₂ : MvPolynomial P.WittSubspaceNs16 ℤ) (hG₁ : G₁ ∉ P.mvpolyPolyIdealDef_2)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : WittSubspaceStruct322 g) = aeval P.wittSubspaceDef_824 G₁ → (x₂ : WittSubspaceStruct322 g) = aeval P.wittSubspaceDef_824 G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.mvpolyPolyIdealDef d₁ ∧
      G₂.IsWeightedHomogeneous P.mvpolyPolyIdealDef d₂) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        let J : Ideal (MvPolynomial P.WittSubspaceNs16 k) := P.mvpolyPolyIdealDef_2.map (MvPolynomial.map (Int.castRingHom k)) ⊔
          Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}
        J.IsPrime ∧ (∀ G ∈ s, MvPolynomial.map (Int.castRingHom k) G ∉ J) ∧
          RingTheory.Sequence.IsRegular (MvPolynomial P.WittSubspaceNs16 k ⧸ J)
            [Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₁),
              Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₂)] := by
  classical
  rcases eq_or_ne M 0 with rfl | hM
  · refine ⟨1, one_pos, fun p _ _ => ⟨?_, fun k _ _ ω hω => ?_⟩⟩
    · simp
    · simp at hω
  have := P.prime_eq_lem_210
  have := (P.polynomialRingsDef_2 hM).finite
  have : Algebra.FiniteType P.IsIdealLtPred4 P.coreArithmeticDef_68 := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨a₀, ha₀, hdom⟩ := CoreArithmeticNs3048.PolynomialRingsStruct438.{0, 0, 0, 0, 0} ℤ P.IsIdealLtPred4 P.coreArithmeticDef_68 ℂ
    fun {_} _ => P.witt_subspace_prop_lem_684 log_height_finrank_le_lem_62
  have hs' : ∀ G ∈ s, ∃ n : ℤ, n ≠ 0 ∧ ∀ (k : Type) [Field k] [Algebra P.IsIdealLtPred4 k], (n : k) ≠ 0 →
      (1 : k) ⊗ₜ[P.IsIdealLtPred4] Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G ∈ nonZeroDivisors (k ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68) := by
    intro G hG
    have hnz : Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G ∈ nonZeroDivisors P.coreArithmeticDef_68 :=
      mem_nonZeroDivisors_of_ne_zero fun h => hs G hG (Ideal.Quotient.eq_zero_iff_mem.1 h)
    obtain ⟨f, hf, H⟩ := CoreArithmeticNs3048.MatrixLinearStruct198 (A := P.IsIdealLtPred4) hnz
    obtain ⟨n, hn, matrix_eq_lem_224⟩ := P.witt_subspace_ne_zero_lem_86 hM hf
    exact ⟨n, hn, fun k _ _ hk => H k (P.witt_subspace_prop_lem_442 matrix_eq_lem_224 hk)⟩
  choose! h_le_hyp_672 h_ne_zero_hyp_784 MatrixLinearNs1216 using hs'
  obtain ⟨d₁, d₂, hd₁, hd₂, h_weighted_homog_hyp_14, h_step_hyp_28650⟩ := hpos
  obtain ⟨f, hf, IsCombinatoricsGraphPropPred20⟩ := P.witt_subspace_prop_of_mvpoly_poly_lem_60 hM h_step_hyp_37434 (FractionRing P.IsIdealLtPred4) hG₁ hreg hd₁ h_weighted_homog_hyp_14
  obtain ⟨sum_exists_of_lin_indep_lem, submodule_le_lem_172, h_step_hyp_14036⟩ := P.witt_subspace_ne_zero_lem_86 hM hf
  refine ⟨8 * M ^ 2 * a₀.natAbs * (∏ G ∈ s, (h_le_hyp_672 G).natAbs) * sum_exists_of_lin_indep_lem.natAbs, ?_, fun p hp h_dvd_hyp_62 => ?_⟩
  · refine Nat.pos_of_ne_zero ?_
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, pow_eq_zero_iff', hM, false_and, Int.natAbs_eq_zero,
      ha₀, submodule_le_lem_172, Finset.prod_eq_zero_iff, false_or, or_false, not_exists, not_and]
    exact fun G hG => h_ne_zero_hyp_784 G hG
  have hp0 : ¬p ∣ 8 * M ^ 2 := fun h => h_dvd_hyp_62 (((h.mul_right _).mul_right _).mul_right _)
  have hpa : ¬p ∣ a₀.natAbs := fun h => h_dvd_hyp_62 (((h.mul_left _).mul_right _).mul_right _)
  have h_dvd_hyp_36 : ∀ G ∈ s, ¬p ∣ (h_le_hyp_672 G).natAbs := fun G hG h =>
    h_dvd_hyp_62 (((h.trans (Finset.dvd_prod_of_mem (fun G => (h_le_hyp_672 G).natAbs) hG)).mul_left _).mul_right _)
  have hpf : ¬p ∣ sum_exists_of_lin_indep_lem.natAbs := fun h => h_dvd_hyp_62 (h.mul_left _)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  intro J
  let : Algebra P.IsIdealLtPred4 k := (P.polyDef_68 hM ω hω).toRingHom.toAlgebra
  have h_step_hyp_15872 : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω := P.witt_subspace_eq_of_poly_lem_4 hM ω hω
  let e := (P.mvpolyPolyDef_860 ω h_step_hyp_15872).toRingEquiv
  have he : ∀ G, e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G) =
      Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G) := P.mvpoly_poly_ideal_eq_lem_50 ω h_step_hyp_15872
  have hT : IsDomain (k ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68) := hdom k (by
    rw [eq_intCast, map_intCast]
    exact PolynomialRingsNs1208.polynomial_rings_ne_zero_lem_408 hpa)
  have : Nontrivial (k ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68) := hT.toNontrivial
  have : IsDomain (MvPolynomial P.WittSubspaceNs16 k ⧸ P.mvpolyPolyIdealDef_128 k ω) := MulEquiv.isDomain _ e.symm.toMulEquiv
  refine ⟨(Ideal.Quotient.isDomain_iff_prime (P.mvpolyPolyIdealDef_128 k ω)).1 this, fun G hG hmem => ?_, ?_⟩
  · have h0 : e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G) = 0 := by
      rw [he]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
    exact nonZeroDivisors.ne_zero (MatrixLinearNs1216 G hG k (PolynomialRingsNs1208.polynomial_rings_ne_zero_lem_408 (h_dvd_hyp_36 G hG)))
      (e.injective (h0.trans (map_zero e).symm))
  · obtain ⟨s₁, -, s₃⟩ := IsCombinatoricsGraphPropPred20 k (P.witt_subspace_prop_lem_442 h_step_hyp_14036 (PolynomialRingsNs1208.polynomial_rings_ne_zero_lem_408 hpf))
    refine witt_subspace_prop_of_ideal_lem ?_ ?_ (P.mvpoly_poly_ideal_ne_lem ω ⟨d₁, d₂, hd₁, hd₂, h_weighted_homog_hyp_14, h_step_hyp_28650⟩)
    · rw [← he]
      exact witt_subspace_prop_lem_8 e s₁
    · have h := witt_subspace_prop_of_ideal_lem_2 e _ s₃
      rwa [ideal_eq_lem_398, he, he] at h

end Arithmetic2.AbelianHeights
