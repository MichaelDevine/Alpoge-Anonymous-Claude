module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart11
public import Proofs.MatrixLinear.CurveReductionArtinGaloisEq
public import Proofs.AbelianHeights.CurveReductionMvpolyPolySupp
public import Proofs.PolynomialRings.CurveReductionPolynomialRingsDvd
public import Proofs.ArtinGalois.CurveReductionMvpolyPolyNonempty

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField IsDedekindDomain IntermediateField Module

def MvpolyPolyPrimeSpectrumStruct12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ g →
    ∃ T : Finset (MvPolynomial (Fin 2) F),
      ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
        [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
        Algebra.IsPushout F K (AlgebraicClosure F) L → ArtinGaloisNs1868.V.CoreArithmeticNs2252 (AlgebraicClosure F) L →
        ArtinGaloisNs1868.V.genus (AlgebraicClosure F) L = g → (∀ l ∉ S, IsMvpolyPolyPropPred52 K (AlgebraicClosure F) L l) →
          ∃ G ∈ T, Irreducible G ∧ Nonempty (K ≃ₐ[F] FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G}))

theorem polynomial_rings_exists_lem_136 {F K k L σ : Type} [Field F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L]
    [IsScalarTower F k L] [Algebra.IsPushout F K k L] [ArtinGaloisNs1868.V.CoreArithmeticNs2252 k L] {z : σ → K}
    (hz : adjoin F (Set.range z) = ⊤) : ∃ i, Transcendental F (z i) := by
  by_contra! h
  have htop := matrix_linear_eq_lem_8826 k L hz
  have hle : adjoin k (algebraMap K L '' Set.range z) ≤ algebraicClosure k L := by
    rw [adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (((not_not.mp (h i)).algebraMap (A := L)).tower_top k)
  obtain ⟨t, ht, -⟩ := ArtinGaloisNs1868.V.CoreArithmeticNs2252.ex (k := k) (F := L)
  have hmem : t ∈ algebraicClosure k L := hle (htop ▸ mem_top)
  exact ht (mem_algebraicClosure_iff.mp hmem)

theorem polynomial_rings_eq_lem_4186 (h : IsPolynomialRingsExistsPred362) : MvpolyPolyPrimeSpectrumStruct12 := by
  intro F _ _ g S hg
  obtain ⟨A, hA⟩ := h g (finrank ℚ F) hg
  refine ⟨(mvpoly_poly_supp_le_lem_120 F (8 * g - 8) (A * conductorSize F S)).toFinset, ?_⟩
  intro K L _ _ _ _ _ _ _ _ hp hf hgen hS
  obtain ⟨z, G, hz, hG, h0, hd, hh⟩ := hA F rfl K L hp hf hgen S hS
  refine ⟨G, (Set.Finite.mem_toFinset _).2 ⟨hd, hh⟩, hG, mvpoly_poly_nonempty_lem hz ?_⟩
  exact mvpoly_poly_ideal_eq_lem_88
    (polynomial_rings_exists_lem_136 (k := AlgebraicClosure F) (L := L) hz) hG h0

theorem polynomial_rings_eq_lem_2506 (h : IsMvpolyPolyInfPlaceExistsPred2) : MvpolyPolyPrimeSpectrumStruct12 :=
  polynomial_rings_eq_lem_4186 (core_arithmetic_eq_lem_20370 h)

end Arithmetic2.CurveReduction
