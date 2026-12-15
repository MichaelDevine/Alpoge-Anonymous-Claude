import Proofs.PolynomialRings.FHom
import Proofs.MatrixLinear.MatrixLinearNs2652MatrixLinearMem
set_option autoImplicit false

namespace ProjectiveVarieties.F
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.SmoothCase

theorem polynomial_rings_exists_lem_246 : PolynomialRingsStruct168 → IsMvpolyPolyAbsNeZeroPred → HeightTransfer → IsArtinGaloisLePred → PolynomialRingsNs1922 := by
  intro o cn tr IsMatrixLinearLePred76 N n d K _ _ S I matrix_linear_le_lem_2338 cut go v core_arithmetic_eq_lem_15176
  suffices h : ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∃ g, FieldCase.Smooth2 n ((move g I).comap (map O.subtype))) → IsMvpolyPolyExistsPred292 n O I from
    h _ inferInstance (go v core_arithmetic_eq_lem_15176)
  rintro O val_iff_lem_160 ⟨g₀, s₀⟩
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  have e : I = IsAbsExistsPred10 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext cut
  have a : ∀ g, IsSmooth n (move g I) ∧ IsAbsExistsPred10 (move g I) = move g I ∧ Hom (move g I) := fun g => ⟨((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K I).2 matrix_linear_le_lem_2338).1 g,
    (o.move N K I g).2.2.2.1.trans (congrArg _ ((congrArg IsAbsExistsPred10 e).trans ((o.sat N K _).2.1.trans e.symm))), MatrixLinearNs2652.matrix_linear_mem_of_ideal_lem_42 o.subst o.move (W.CoreArithmeticNs2152.hom cut) g⟩
  obtain ⟨a1, a2, a3⟩ := a g₀
  have p₀ := cn N n K O π _ val_iff_lem_160 ir a1 a2 a3 s₀ _ (IsLocalRing.residue O)
  obtain ⟨g, artin_galois_mem_lem_526, sp⟩ := IsMatrixLinearLePred76 N n K O π _ val_iff_lem_160 ir a1 a2 a3 s₀ (by rw [← MatrixLinearNs2652.zmodZmodDef ir.maximalIdeal_eq]; exact Ideal.comap_isPrime _ _)
  have s₁ := tr N n K O π _ val_iff_lem_160 ir a1 a2 a3 s₀ g artin_galois_mem_lem_526
  rw [(o.move N K I g₀).2.2.1] at sp s₁
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := a (g₀ * g)
  refine ⟨g₀ * g, fun k _ φ => ⟨_, cn N n K O π _ val_iff_lem_160 ir mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 s₁ k φ, fun _ => Iff.rfl, fun f hf h1 => ?_⟩, s₁⟩
  by_cases z : φ π = 0
  · exact MatrixLinearNs2652.matrix_linear_prop_of_mvpoly_poly_lem_16 ir.maximalIdeal_eq _ o.field sp φ z f hf h1
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x h => by_contra fun x0 => by
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible x0 ir
    rw [map_mul, map_pow] at h
    exact mul_ne_zero (u.isUnit.map φ).ne_zero (pow_ne_zero m z) h
  have q : φ = (IsFractionRing.lift inj : K →+* k).comp O.subtype := RingHom.ext fun x => (IsFractionRing.lift_algebraMap inj x).symm
  generalize (IsFractionRing.lift inj : K →+* k) = ψ at q
  rw [q, ← W.CoreArithmeticNs2152.complexAnalyticDef_6, (o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1] at hf
  obtain ⟨P, -, h2, h3⟩ := mvpoly_poly_eq_lem_1986.integral k ψ
  exact h3 f ((h2 f).2 hf) h1

end ProjectiveVarieties.F
