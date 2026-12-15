import Proofs.MatrixLinear.AllDegreesFormMatrixLinearEqPart3

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

variable {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed2}
  (h : WittSubspaceNs156 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def WittSubspaceNs622.coreArithmeticDef_1062 (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.IsPolynomialRingsExistsPred102 ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.IsPolynomialRingsExistsPred102 ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace WittSubspaceNs622

@[simp] theorem core_arithmetic_eq_lem_11672 (S : E.B.M.Sub ι) : h.e ι (E.coreArithmeticDef_1062 ℓ h ι S) = A.IsPolynomialRingsExistsPred102 ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem core_arithmetic_eq_lem_17298 (S : E.B.M.Sub ι) : T'.ConvexMeasureNs26 (E.coreArithmeticDef_1062 ℓ h ι S) ∧ T'.artinGaloisDef_56 (E.coreArithmeticDef_1062 ℓ h ι S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  refine ⟨(h.card_iff_lem_50 _).2 (by rw [core_arithmetic_eq_lem_11672]; exact (A.prop_fld_224 ℓ _).1), ?_⟩
  have key := h.card_eq_lem_384 (E.coreArithmeticDef_1062 ℓ h ι S)
  rw [core_arithmetic_eq_lem_11672, (A.prop_fld_224 ℓ _).2, E.st.matrixLinearDef_900] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem core_arithmetic_eq_lem_17134 (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.coreArithmeticDef_1062 ℓ h (ι ⊕ κ) (S.convex_measure_eq_lem_4092 S') = (E.coreArithmeticDef_1062 ℓ h ι S).convex_measure_eq_lem_4092 (E.coreArithmeticDef_1062 ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.matrix_linear_eq_lem_3066, core_arithmetic_eq_lem_11672, core_arithmetic_eq_lem_11672, core_arithmetic_eq_lem_11672, E.st.matrix_linear_eq_lem_3066, ← top_inf_eq ((E.st.e ι S).tensorLiouvilleDef_10 _),
    ← CoreArithmeticNs3282.matrix_linear_eq_lem_5248 (R := ℚ), ← CoreArithmeticNs3282.matrix_linear_eq_lem_5248 (R := ℚ), A.core_arithmetic_eq_of_matrix_prime_lem_12, A.core_arithmetic_eq_of_matrix_prime_lem_12,
    show A.IsPolynomialRingsExistsPred102 ℓ ⊤ = _ from (A.primePrimeDef_18 ℓ).core_arithmetic_eq_lem_14748 A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  have h1 := (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450.1 hx.1)
  have h2 := (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450.1 hx.2)
  rw [CoreArithmeticNs170.Sub.submodule_iff_lem_6]
  rintro ⟨j | j, m⟩
  · exact CoreArithmeticNs170.Sub.submodule_iff_lem_6.1 ((A.prop_fld_224 ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact CoreArithmeticNs170.Sub.submodule_iff_lem_6.1 ((A.prop_fld_224 ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem core_arithmetic_eq_of_matrix_lem_296 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.coreArithmeticDef_1062 ℓ h ι (S ⊓ S'.tensorLiouvilleDef_10 (matrixMatrixDef_262 𝔽 t)) = E.coreArithmeticDef_1062 ℓ h ι S ⊓ (E.coreArithmeticDef_1062 ℓ h κ S').tensorLiouvilleDef_10 t := by
  apply (h.e ι).injective
  rw [core_arithmetic_eq_lem_11672, map_inf, E.st.matrix_linear_eq_of_matrix_lem_1408, A.core_arithmetic_eq_of_matrix_prime_lem_12, map_inf, h.comap, core_arithmetic_eq_lem_11672, core_arithmetic_eq_lem_11672]

theorem core_arithmetic_eq_lem_23800 (a : T'.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).app g (h.e ι S)) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.coreArithmeticDef_1062 ℓ h ι S) = E.coreArithmeticDef_1062 ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, core_arithmetic_eq_lem_11672, core_arithmetic_eq_lem_11672, A.prop_fld_916, E.act]

theorem finrank_eq_of_matrix_lem_12 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.coreArithmeticDef_1062 ℓ h κ (S.map (matrixMatrixDef_262 𝔽 t))) ((E.coreArithmeticDef_1062 ℓ h ι S).map t) =
      A.matrixMatrixPrimeDef ℓ (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.coreArithmeticDef_1062 ℓ h κ (S.map (matrixMatrixDef_262 𝔽 t))) ((E.coreArithmeticDef_1062 ℓ h ι S).map t)
  rw [Fintype.card_fin, core_arithmetic_eq_lem_11672, h.map, core_arithmetic_eq_lem_11672, E.st.matrix_linear_eq_of_matrix_lem_1086] at key
  exact key

end WittSubspaceNs622
end Arithmetic2.AllDegreesForm
