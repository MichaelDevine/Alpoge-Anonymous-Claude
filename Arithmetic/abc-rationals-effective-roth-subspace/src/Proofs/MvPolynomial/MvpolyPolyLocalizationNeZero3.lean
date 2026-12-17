import Proofs.MvPolynomial.MvpolyPolyAlgHom53

noncomputable section
namespace aux_sym_4781.AuxNs1710.aux_sym_7744
open aux_sym_5167
open D Polynomial

variable {F : Type} [Field F]

theorem aux_ne_zero_lem_304 [CharZero F] {G : (AuxStruct153 F)[X]} (hG : G.Monic)
    (hi : Irreducible (lift (AlgebraicClosure F) G)) : aux_sym_81 G (derivative G) ≠ 0 := by
  set L := AlgebraicClosure F
  set K := FractionRing (AuxStruct153 L)
  set φ : AuxStruct153 F →+* AuxStruct153 L := MvPolynomial.map (algebraMap F L)
  have h_step_5317 : Function.Injective φ := MvPolynomial.map_injective _ (algebraMap F L).injective
  set ψ : AuxStruct153 F →+* K := (algebraMap (AuxStruct153 L) K).comp φ
  have h_step_20690 : Function.Injective ψ := (IsFractionRing.injective (AuxStruct153 L) K).comp h_step_5317
  have : CharZero K := charZero_of_injective_ringHom (f := ψ.comp MvPolynomial.C)
    (h_step_20690.comp (MvPolynomial.C_injective _ _))
  have aux_sym_5060 : G.map ψ = (lift L G).map (algebraMap (AuxStruct153 L) K) := by
    rw [lift, Polynomial.map_map]
  have h_step_43365 : Irreducible (G.map ψ) := by
    rw [aux_sym_5060]
    exact ((hG.map _).irreducible_iff_irreducible_map_fraction_map).1 hi
  have hsep : (G.map ψ).Separable := PerfectField.separable_of_irreducible h_step_43365
  have hcop : IsCoprime (G.map ψ) ((derivative G).map ψ) := by
    rw [← Polynomial.derivative_map]; exact hsep
  have hr : Polynomial.resultant G (derivative G) ≠ 0 := by
    intro h0
    have h1 := Polynomial.resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree ψ
    rw [h0, map_zero, ← Polynomial.natDegree_map_eq_of_injective h_step_20690 G,
      ← Polynomial.natDegree_map_eq_of_injective h_step_20690 (derivative G)] at h1
    have h2 := (Polynomial.resultant_eq_zero_iff.1 h1).2
    exact h2 hcop
  have aux_sym_8921 : G.natDegree ≠ 0 := by
    intro h
    apply hi.not_isUnit
    rw [Polynomial.eq_one_of_monic_natDegree_zero hG h, lift, Polynomial.map_one]
    exact isUnit_one
  obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
      (derivative G) le_rfl le_rfl
    (Or.inl aux_sym_8921)
  have aux_sym_1068 : AdjoinRoot.mk G (derivative G) * AdjoinRoot.mk G q =
      algebraMap (AuxStruct153 F) (AdjoinRoot G) (Polynomial.resultant G (derivative G)) := by
    rw [← map_mul, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← e, map_add, map_mul,
      map_mul (AdjoinRoot.mk G) G p, AdjoinRoot.mk_self, zero_mul, zero_add]
  have : Module.Free (AuxStruct153 F) (AdjoinRoot G) := .of_basis (AdjoinRoot.powerBasis' hG).basis
  intro h
  have h3 := congrArg (Algebra.norm (AuxStruct153 F)) aux_sym_1068
  rw [map_mul, Algebra.norm_algebraMap] at h3
  have h4 : Algebra.norm (AuxStruct153 F) (AdjoinRoot.mk G (derivative G)) = 0 := h
  rw [h4, zero_mul] at h3
  exact pow_ne_zero _ hr h3.symm

end aux_sym_4781.AuxNs1710.aux_sym_7744
