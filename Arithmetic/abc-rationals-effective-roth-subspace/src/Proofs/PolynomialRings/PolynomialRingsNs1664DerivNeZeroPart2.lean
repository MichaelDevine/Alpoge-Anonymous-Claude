import Proofs.PolynomialRings.PolynomialRingsNs1664ArtinGaloisEqPart2

noncomputable section
namespace ExplicitBounds.CurveHeights.PolynomialRingsNs1664
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

theorem deriv_ne_zero_lem_10 [CharZero F] {G : (ArtinGaloisNs1316 F)[X]} (hG : G.Monic)
    (hi : Irreducible (lift (AlgebraicClosure F) G)) : tensor_liouville_le_lem_2 G (derivative G) ≠ 0 := by
  set L := AlgebraicClosure F
  set K := FractionRing (ArtinGaloisNs1316 L)
  set φ : ArtinGaloisNs1316 F →+* ArtinGaloisNs1316 L := MvPolynomial.map (algebraMap F L)
  have h_eq_hyp_890 : Function.Injective φ := MvPolynomial.map_injective _ (algebraMap F L).injective
  set ψ : ArtinGaloisNs1316 F →+* K := (algebraMap (ArtinGaloisNs1316 L) K).comp φ
  have h_inj_hyp_124 : Function.Injective ψ := (IsFractionRing.injective (ArtinGaloisNs1316 L) K).comp h_eq_hyp_890
  have : CharZero K := charZero_of_injective_ringHom (f := ψ.comp MvPolynomial.C)
    (h_inj_hyp_124.comp (MvPolynomial.C_injective _ _))
  have mvpoly_poly_coeff_eq_lem_106 : G.map ψ = (lift L G).map (algebraMap (ArtinGaloisNs1316 L) K) := by
    rw [lift, Polynomial.map_map]
  have h_irred_hyp_78 : Irreducible (G.map ψ) := by
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact ((hG.map _).irreducible_iff_irreducible_map_fraction_map).1 hi
  have hsep : (G.map ψ).Separable := PerfectField.separable_of_irreducible h_irred_hyp_78
  have hcop : IsCoprime (G.map ψ) ((derivative G).map ψ) := by
    rw [← Polynomial.derivative_map]; exact hsep
  have hr : Polynomial.resultant G (derivative G) ≠ 0 := by
    intro h0
    have h1 := Polynomial.resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree ψ
    rw [h0, map_zero, ← Polynomial.natDegree_map_eq_of_injective h_inj_hyp_124 G,
      ← Polynomial.natDegree_map_eq_of_injective h_inj_hyp_124 (derivative G)] at h1
    have h2 := (Polynomial.resultant_eq_zero_iff.1 h1).2
    exact h2 hcop
  have IsPolyCoeffNatDegLePred6 : G.natDegree ≠ 0 := by
    intro h
    apply hi.not_isUnit
    rw [Polynomial.eq_one_of_monic_natDegree_zero hG h, lift, Polynomial.map_one]
    exact isUnit_one
  obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
      (derivative G) le_rfl le_rfl
    (Or.inl IsPolyCoeffNatDegLePred6)
  have artin_galois_eq_lem_782 : AdjoinRoot.mk G (derivative G) * AdjoinRoot.mk G q =
      algebraMap (ArtinGaloisNs1316 F) (AdjoinRoot G) (Polynomial.resultant G (derivative G)) := by
    rw [← map_mul, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← e, map_add, map_mul,
      map_mul (AdjoinRoot.mk G) G p, AdjoinRoot.mk_self, zero_mul, zero_add]
  have : Module.Free (ArtinGaloisNs1316 F) (AdjoinRoot G) := .of_basis (AdjoinRoot.powerBasis' hG).basis
  intro h
  have h3 := congrArg (Algebra.norm (ArtinGaloisNs1316 F)) artin_galois_eq_lem_782
  rw [map_mul, Algebra.norm_algebraMap] at h3
  have h4 : Algebra.norm (ArtinGaloisNs1316 F) (AdjoinRoot.mk G (derivative G)) = 0 := h
  rw [h4, zero_mul] at h3
  exact pow_ne_zero _ hr h3.symm

end ExplicitBounds.CurveHeights.PolynomialRingsNs1664
