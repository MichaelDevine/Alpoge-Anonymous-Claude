module
public import Proofs.Scheme.SchemeSheafNumberField10
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs416.AuxNs5790

variable {X : Scheme.{0}} [IsIntegral X]

private theorem aux_lem_25572 {U : X.Opens} [Nonempty U] (b : Γ(X, U))
    {x : X} (hx : x ∈ U) : AuxNs1037 x (X.germToFunctionField U b) :=
  ⟨X.presheaf.germ U x hx b, Scheme.algebraMap_germ_eq_germToFunctionField X hx b⟩

private def idealComapDef_2 {U : X.Opens} [Nonempty U] (O : ValuationSubring X.functionField)
    (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O) : PrimeSpectrum Γ(X, U) :=
  ⟨(maximalIdeal O).comap ((X.germToFunctionField U).hom.codRestrict O.toSubring hO),
    Ideal.comap_isPrime _ _⟩

private theorem aux_iff_lem_1562 {U : X.Opens} [Nonempty U]
    (O : ValuationSubring X.functionField) (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O)
    (b : Γ(X, U)) :
    b ∈ (idealComapDef_2 O hO).asIdeal ↔ O.valuation (X.germToFunctionField U b) < 1 :=
  O.valuation_lt_one_iff ⟨_, hO b⟩

private theorem alg_hom_lem_72 {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (O : ValuationSubring X.functionField) (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O)
    (hy : hU.fromSpec (idealComapDef_2 O hO) ∈ U) :
    AuxNs4911 O
      (algebraMap (X.presheaf.stalk (hU.fromSpec (idealComapDef_2 O hO))) X.functionField) := by
  set p := idealComapDef_2 O hO
  set x : U := ⟨hU.fromSpec p, hy⟩
  change AuxNs4911 O (algebraMap (X.presheaf.stalk (x : X)) X.functionField)
  let : Algebra Γ(X, U) (X.presheaf.stalk (x : X)) := (X.presheaf.germ U x x.2).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk (x : X)) p.asIdeal :=
    hU.isLocalization_stalk' p hy
  have aux_sym_5060 : ∀ b : Γ(X, U), algebraMap (X.presheaf.stalk (x : X)) X.functionField
      (algebraMap Γ(X, U) _ b) = X.germToFunctionField U b :=
    fun b => Scheme.algebraMap_germ_eq_germToFunctionField X hy b
  have aux_sym_1515 : ∀ (r : Γ(X, U)) (s : p.asIdeal.primeCompl),
      O.valuation (algebraMap (X.presheaf.stalk (x : X)) X.functionField
        (IsLocalization.mk' _ r s)) = O.valuation (X.germToFunctionField U r) := by
    intro r s
    have hs : O.valuation (X.germToFunctionField U s) = 1 := by
      rcases O.valuation_lt_one_or_eq_one ⟨_, hO s⟩ with h | h
      · exact absurd ((aux_iff_lem_1562 O hO s).mpr h) s.2
      · exact h
    have hspec := congrArg (fun a => O.valuation
      (algebraMap (X.presheaf.stalk (x : X)) X.functionField a))
      (IsLocalization.mk'_spec (X.presheaf.stalk (x : X)) r s)
    simp only [map_mul, aux_sym_5060] at hspec
    rw [hs, mul_one] at hspec
    exact hspec
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl a
    rw [← O.valuation_le_one_iff, aux_sym_1515]
    exact O.valuation_le_one ⟨_, hO r⟩
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl a
    rw [aux_sym_1515]
    rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (S := X.presheaf.stalk (x : X))
      (I := p.asIdeal)] at ha
    exact (aux_iff_lem_1562 O hO r).mp ha

end aux_sym_5167.AuxNs416.AuxNs5790

namespace aux_sym_5167.AuxNs416

theorem aux_lem_19335 : AuxNs5790 := by
  intro k _ V U O ⟨x₀, hx₀⟩ hO
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have h_step_27837 : ∀ b : Γ(V.X, U.1), V.X.germToFunctionField U.1 b ∈ O := fun b =>
    hO _ fun x hx => AuxNs5790.aux_lem_25572 b hx
  have hU : IsAffineOpen U.1 := U.2
  have hy : hU.fromSpec (AuxNs5790.idealComapDef_2 O h_step_27837) ∈ U.1 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  exact ⟨_, hy, AuxNs5790.alg_hom_lem_72 hU O h_step_27837 hy⟩

end aux_sym_5167.AuxNs416
