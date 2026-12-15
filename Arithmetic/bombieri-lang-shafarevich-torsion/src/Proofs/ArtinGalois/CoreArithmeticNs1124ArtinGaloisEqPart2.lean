import Proofs.MatrixLinear.UniformBoundsDerivDvd

set_option autoImplicit false
noncomputable section
namespace UniformBounds.CoreArithmeticNs1124
open IntermediateField Set GT
variable {k Ω R : Type} [Field k] [Field Ω] [Field R]

theorem artin_galois_eq_lem_1104 [Algebra k Ω] [Algebra k R] (h : PolynomialRingsNs1702 k Ω) {S : Finset R} (ψ : Algebra.adjoin k (S : Set R) →ₐ[k] Ω) : Nonempty (Algebra.adjoin k (S : Set R) →ₐ[k] k) := by
  obtain ⟨T, e⟩ := ((Subalgebra.fg_top _).2 (Subalgebra.fg_adjoin_finset (R := k) S)).map ψ
  exact (h T).map fun χ => χ.comp (ψ.codRestrict _ fun x => e.ge ⟨x, trivial, rfl⟩)
theorem artin_galois_eq_lem_6186 [Algebra k Ω] [Algebra k R] (j : R →ₐ[k] Ω) (h : PolynomialRingsNs1702 k Ω) : PolynomialRingsNs1702 k R := fun _ => artin_galois_eq_lem_1104 h (j.comp (Subalgebra.val _))
theorem artin_galois_eq_lem_7362 [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] (a : PolynomialRingsNs1702 k Ω) (b : PolynomialRingsNs1702 Ω R) : PolynomialRingsNs1702 k R := fun S => by
  obtain ⟨φ⟩ := b S
  have m : ∀ x : Algebra.adjoin k (S : Set R), algebraMap _ R x ∈ Algebra.adjoin Ω (S : Set R) := fun x =>
    (Algebra.adjoin_le Algebra.subset_adjoin : Algebra.adjoin k (S : Set R) ≤ (Algebra.adjoin Ω (S : Set R)).restrictScalars k) x.2
  obtain ⟨f, e⟩ : ∃ f : Algebra.adjoin k (S : Set R) →+* Algebra.adjoin Ω (S : Set R), ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) :=
    ⟨(algebraMap _ R).codRestrict _ m, fun c => Subtype.ext (IsScalarTower.algebraMap_apply k Ω R c)⟩
  exact artin_galois_eq_lem_1104 a ⟨φ.toRingHom.comp f, fun c => (congrArg φ (e c)).trans (φ.commutes _)⟩
theorem artin_galois_eq_lem_1750 [Algebra Ω R] (h : PolynomialRingsNs1702 Ω R) : CoreArithmeticNs184 Ω R := fun a al => by
  obtain ⟨φ⟩ := h {a}
  obtain ⟨b, e⟩ : ∃ b : Algebra.adjoin Ω (({a} : Finset R) : Set R), (Subalgebra.val _) b = a := ⟨⟨a, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_singleton_self a))⟩, rfl⟩
  have z : Polynomial.aeval b (minpoly Ω a) = 0 := Subtype.ext ((Polynomial.aeval_algHom_apply (Subalgebra.val _) b _).symm.trans ((congrArg (Polynomial.aeval · (minpoly Ω a)) e).trans (minpoly.aeval Ω a)))
  have r : (minpoly Ω a).IsRoot (φ b) := by
    rw [Polynomial.IsRoot, ← Polynomial.coe_aeval_eq_eval, Polynomial.aeval_algHom_apply, z, map_zero]
  exact mem_bot.2 (minpoly.mem_range_of_degree_eq_one Ω a (Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible al.isIntegral) r))

theorem mvpoly_poly_exists_of_ideal_prime_lem (pow : ArtinGaloisStruct596) (sum_le_lem_864 : IsArtinGaloisExistsPred374) [CharZero k] [CharZero Ω] [Algebra k Ω] [Algebra Ω R]
    (matrixLinearDef_486 : ∀ (W : Type) [Field W] [Algebra k W], GeneralType k W → PolynomialRingsNs1702 k W → Algebra.IsAlgebraic k W) (a : PolynomialRingsNs1702 k Ω) (b : PolynomialRingsNs1702 Ω R) (g : GeneralType Ω R) : Algebra.IsAlgebraic Ω R := by
  let _ : Algebra k R := ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω R := .of_algebraMap_eq' rfl
  obtain ⟨n, h⟩ := sum_le_lem_864 k Ω R (artin_galois_eq_lem_1750 b) g
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R g.1 (Fin (n + 1))
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨W, IsConvexMeasureExistsPred54, al⟩ := h (n + 1) n.le_succ L ι p
  have w := matrixLinearDef_486 W IsConvexMeasureExistsPred54 (artin_galois_eq_lem_6186 W.val (artin_galois_eq_lem_7362 a ((pow.2 Ω R g.1 (artin_galois_eq_lem_1750 b) L _ ι p).2.2.1 b)))
  have := isAlgebraic_adjoin (K := Ω) (S := (W : Set L)) fun x m => (((w.1 ⟨x, m⟩).algHom W.val).tower_top Ω).isIntegral
  have := Algebra.IsAlgebraic.trans Ω (adjoin Ω (W : Set L)) L
  exact .of_injective (ι 0) (ι 0).injective

theorem artin_galois_eq_lem_374 (pow : UniformBounds.ArtinGaloisStruct596) (sum_le_lem_864 : UniformBounds.IsArtinGaloisExistsPred374) (matrixLinearDef_486 : UniformBounds.MatrixLinearStruct158) : UniformBounds.IsMatrixLinearEqPred790 := by
  intro Ω R _ _ _ _ _ a b
  refine ⟨artin_galois_eq_lem_1750 b, fun C g => eq_bot_iff.2 fun x m => artin_galois_eq_lem_1750 b x (((mvpoly_poly_exists_of_ideal_prime_lem pow sum_le_lem_864 (fun W _ i => ?_) a (artin_galois_eq_lem_6186 C.val b) g).1 ⟨x, m⟩).algHom C.val)⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ W).injective
  obtain rfl := Subsingleton.elim i DivisionRing.toRatAlgebra
  exact matrixLinearDef_486 W
end UniformBounds.CoreArithmeticNs1124
