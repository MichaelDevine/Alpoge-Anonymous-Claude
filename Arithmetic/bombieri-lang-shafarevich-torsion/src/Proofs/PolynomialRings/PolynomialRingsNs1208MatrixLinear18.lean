module
public import Proofs.SchemesCurves.PolynomialRingsNs1904MvpolyPolyIdeal
public import Proofs.PolynomialRings.AbelianHeightsIdealLtPred4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1208

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ} (P : PolynomialRingsNs1208 g M)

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

section CoreArithmeticNs1128

variable {k : Type} [Field k] [Algebra P.IsIdealLtPred4 k]

private def mvpolyPolyIdealDef_98 (ω : k) : P.coreArithmeticDef_68 →+* MvPolynomial P.WittSubspaceNs16 k ⧸ PolynomialRingsNs1904.mvpolyPolyIdealDef_202 P k ω :=
  Ideal.Quotient.lift P.mvpolyPolyIdealDef_2 ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem witt_subspace_eq_lem_598 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω) (d : P.IsIdealLtPred4) :
    P.mvpolyPolyIdealDef_98 ω (algebraMap P.IsIdealLtPred4 P.coreArithmeticDef_68 d) = algebraMap P.IsIdealLtPred4 _ d := by
  have h := P.witt_subspace_eq_lem_1440 (f₁ := (P.mvpolyPolyIdealDef_98 ω).comp (algebraMap P.IsIdealLtPred4 P.coreArithmeticDef_68))
    (f₂ := algebraMap P.IsIdealLtPred4 (MvPolynomial P.WittSubspaceNs16 k ⧸ PolynomialRingsNs1904.mvpolyPolyIdealDef_202 P k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.IsIdealLtPred4 k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def mvpolyPolyDef_120 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω) :
    k ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68 →ₐ[k] MvPolynomial P.WittSubspaceNs16 k ⧸ PolynomialRingsNs1904.mvpolyPolyIdealDef_202 P k ω :=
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

private theorem polynomial_rings_le_lem_812 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω) :
    PolynomialRingsNs1904.mvpolyPolyIdealDef_202 P k ω ≤ RingHom.ker (aeval (P.mvpolyPolyIdealDef_136 (k := k))) := by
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
    MvPolynomial P.WittSubspaceNs16 k ⧸ PolynomialRingsNs1904.mvpolyPolyIdealDef_202 P k ω →ₐ[k] k ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68 :=
  Ideal.Quotient.liftₐ _ (aeval (P.mvpolyPolyIdealDef_136 (k := k))) fun _ hG => P.polynomial_rings_le_lem_812 ω hω hG

private theorem ideal_eq_of_mvpoly_poly_lem_24 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω)
    (F : MvPolynomial P.WittSubspaceNs16 k) :
    P.mvpolyPolyDef_788 ω hω (Ideal.Quotient.mk _ F) = aeval (P.mvpolyPolyIdealDef_136 (k := k)) F := rfl

private theorem mvpoly_poly_ideal_eq_lem_40 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω) (a : k)
    (G : MvPolynomial P.WittSubspaceNs16 ℤ) : P.mvpolyPolyDef_120 ω hω (a ⊗ₜ Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def mvpolyPolyDef_860 (ω : k) (hω : algebraMap P.IsIdealLtPred4 k P.wittSubspaceDef_528 = ω) :
    k ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68 ≃ₐ[k] MvPolynomial P.WittSubspaceNs16 k ⧸ PolynomialRingsNs1904.mvpolyPolyIdealDef_202 P k ω :=
  AlgEquiv.ofAlgHom (P.mvpolyPolyDef_120 ω hω) (P.mvpolyPolyDef_788 ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.mvpoly_poly_ideal_eq_lem_40 ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [ideal_eq_of_mvpoly_poly_lem_24, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [mvpoly_poly_ideal_eq_lem_40, ideal_eq_of_mvpoly_poly_lem_24, P.witt_subspace_prop_of_mvpoly_poly_lem_328, Algebra.TensorProduct.tmul_mul_tmul])

end CoreArithmeticNs1128

end Arithmetic2.AbelianHeights.PolynomialRingsNs1208

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped TensorProduct

variable {g M : ℕ}

theorem prime_prop_of_poly_lem (h_step_hyp_58940 : IsWittSubspaceExistsPred62 g M) (P : PolynomialRingsNs1208 g M) (ω : ℂ)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : (mvpolyPolyIdealDef_202 P ℂ ω).IsPrime := by
  have hM : M ≠ 0 := h_step_hyp_58940.2.1.ne'
  have log_height_finrank_le_lem_62 : LinIndepStruct8 g M := h_step_hyp_58940.2.2.2.2.2.2.1
  let : Algebra P.IsIdealLtPred4 ℂ := (P.polyDef_68 hM ω hω).toRingHom.toAlgebra
  have h_step_hyp_15872 : algebraMap P.IsIdealLtPred4 ℂ P.wittSubspaceDef_528 = ω := P.witt_subspace_eq_of_poly_lem_4 hM ω hω
  have hT : IsDomain (ℂ ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68) := P.polynomial_rings_prop_lem_1686 log_height_finrank_le_lem_62 (algebraMap P.IsIdealLtPred4 ℂ)
  have : IsDomain (MvPolynomial P.WittSubspaceNs16 ℂ ⧸ mvpolyPolyIdealDef_202 P ℂ ω) :=
    MulEquiv.isDomain _ (P.mvpolyPolyDef_860 ω h_step_hyp_15872).toRingEquiv.symm.toMulEquiv
  exact (Ideal.Quotient.isDomain_iff_prime _).1 this

theorem polynomial_rings_mem_of_mvpoly_poly_lem_130 {P : PolynomialRingsNs1208 g M} {σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M}
    {n₂ : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ} (h_step_hyp_18170 : IsWittSubspacePropPred28 P σ₀ n₂) (G₁ G₂ : MvPolynomial P.WittSubspaceNs16 ℤ)
    (h₁ : aeval P.wittSubspaceDef_824 G₁ = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ₀).1)
    (h₂ : aeval P.wittSubspaceDef_824 G₂ = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n₂)) :
    ∀ x ∈ matrixLinearDef_1596 fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l),
      aeval (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) G₂ * x / aeval (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) G₁ ∈
        matrixLinearDef_1596 (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) →
      x / aeval (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) G₁ ∈ matrixLinearDef_1596 fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l) := by
  let φ : WittSubspaceStruct322 g →+* CoreArithmeticStruct348 g := coreArithmeticDef_1292 g
  let f : WittSubspaceStruct322 g →ₐ[ℚ] CoreArithmeticStruct348 g := { toRingHom := φ, commutes' := φ.map_rat_algebraMap }
  have hfi : Function.Injective f := φ.injective
  have zmodDef_48 : ∀ G : MvPolynomial P.WittSubspaceNs16 ℤ,
      aeval (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) G = f (aeval P.wittSubspaceDef_824 G) := fun G => by
    change _ = (f.restrictScalars ℤ) _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have h_eq_hyp_6194 : matrixLinearDef_1596 (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) = P.ring.map f := by
    rw [PolynomialRingsNs1208.ring, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  obtain ⟨-, -, -, -, hreg⟩ := h_step_hyp_18170
  intro x hx log_height_le_lem_26
  rw [zmodDef_48, zmodDef_48] at log_height_le_lem_26
  rw [zmodDef_48]
  rw [h_eq_hyp_6194] at hx log_height_le_lem_26 ⊢
  by_cases h0 : f (aeval P.wittSubspaceDef_824 G₁) = 0
  · rw [h0, div_zero]
    exact zero_mem _
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
  obtain ⟨b, hb, hbx⟩ := Subalgebra.mem_map.1 log_height_le_lem_26
  have hab : aeval P.wittSubspaceDef_824 G₂ * a = aeval P.wittSubspaceDef_824 G₁ * b := by
    apply hfi
    rw [map_mul, map_mul, hbx, mul_div_cancel₀ _ h0]
  let x₁ : P.ring := ⟨_, P.mvpoly_poly_abs_mem_lem G₁⟩
  let x₂ : P.ring := ⟨_, P.mvpoly_poly_abs_mem_lem G₂⟩
  have hq : Ideal.Quotient.mk (Ideal.span {x₁}) ⟨a, ha⟩ = 0 := by
    refine hreg x₁ x₂ h₁ h₂ ?_
    beta_reduce
    rw [smul_zero, smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨⟨b, hb⟩, Subtype.ext hab⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hq)
  have ha' : a = aeval P.wittSubspaceDef_824 G₁ * z := congrArg Subtype.val hz
  rw [ha', map_mul, mul_div_cancel_left₀ _ h0]
  exact Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
