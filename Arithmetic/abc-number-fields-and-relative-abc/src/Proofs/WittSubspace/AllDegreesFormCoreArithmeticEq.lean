import Proofs.WittSubspace.AllDegreesFormLinIndepEqPart2

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem core_arithmetic_eq_of_matrix_lem_664 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t : Matrix κ ι ℤ) :
    lin_indep_eq_lem b (matrixMatrixDef_262 S t) = matrixMatrixDef_262 R (matrixMatrixDef_176 n t) := by
  ext k i
  simp only [lin_indep_eq_lem, matrixMatrixDef_176, matrixMatrixDef_262, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem core_arithmetic_eq_of_matrix_lem_768 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ]
    (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : lin_indep_eq_lem b (t * s) = lin_indep_eq_lem b t * lin_indep_eq_lem b s := by
  ext k i
  simp only [lin_indep_eq_lem, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem core_arithmetic_eq_of_matrix_lem_192 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t t' : Matrix κ ι S) :
    lin_indep_eq_lem b (t + t') = lin_indep_eq_lem b t + lin_indep_eq_lem b t' := by
  ext k i
  simp [lin_indep_eq_lem]

omit [Fintype n] in
theorem matrix_lt_lem_130 (f : κ → ι) : matrixMatrixDef_176 n (IsCoreArithmeticExistsPred526 ℤ f) = IsCoreArithmeticExistsPred526 ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixMatrixDef_176, IsCoreArithmeticExistsPred526, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem finrank_matrix_lt_lem_4 [DecidableEq ι] (q : ℤ) : matrixMatrixDef_176 n (q • (1 : Matrix ι ι ℤ)) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixMatrixDef_176, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem core_arithmetic_eq_of_finrank_lem_4 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem core_arithmetic_eq_of_finrank_matrix_lem {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    lin_indep_eq_lem b (matrixLinearDef_18 t) = matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω t) := by
  ext k i
  simp only [lin_indep_eq_lem, matrixLinearDef_18, matrixMatrixDef_262, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← core_arithmetic_eq_of_finrank_lem_4 b_eq]
  rfl

end Arithmetic2.AllDegreesForm

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

section h_step_hyp_40734
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem matrix_linear_eq_lem_10456 {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    lin_indep_eq_lem b (IsCoreArithmeticExistsPred526 𝔽 f) = IsCoreArithmeticExistsPred526 ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [lin_indep_eq_lem, IsCoreArithmeticExistsPred526, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end h_step_hyp_40734

namespace WittSubspaceNs156
variable {T T' : Closed2} {n : Type} [Fintype n] [DecidableEq n] (h : WittSubspaceNs156 T T' n) {ι κ : Type}
  [Fintype ι] [Fintype κ]

theorem card_iff_lem_50 (S : T'.Sub ι) : T'.ConvexMeasureNs26 S ↔ T.ConvexMeasureNs26 (h.e ι S) := by
  unfold Closed2.ConvexMeasureNs26
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.tensorPower, ← h.tensorPower, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem card_eq_lem_384 (S : T'.Sub ι) : T.artinGaloisDef_56 (h.e ι S) = Fintype.card n * T'.artinGaloisDef_56 S := by
  unfold Closed2.artinGaloisDef_56
  rw [← h.o ι, ← h.tensorPower, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem witt_subspace_eq_zero_of_prime_lem_2 {ℓ : ℕ} (hT : T.MatrixLinearNs ℓ) : T'.MatrixLinearNs ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, finrank_matrix_lt_lem_4, h.tensorPower]
  exact hT _ ((h.mem S).1 hS) q hq

theorem matrix_linear_eq_lem_3066 (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.convex_measure_eq_lem_4092 S') = (h.e ι S).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, (h.e _).map_inf, h.comap, h.comap, matrix_lt_lem_130, matrix_lt_lem_130]

theorem matrix_linear_eq_lem_10182 : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [CoreArithmeticNs170.Sub.matrix_mem_lem_262] using h.o Unit

end WittSubspaceNs156

namespace MatrixLinearStableNs
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : ConvexMeasureNs826.{0} ℚ}
  {N : ConvexMeasureNs826.{0} 𝔽} (st : MatrixLinearStableNs b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_eq_lem_3066 (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.convex_measure_eq_lem_4092 S') = (st.e ι S).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, map_inf, st.comap, st.comap, matrix_linear_eq_lem_10456, matrix_linear_eq_lem_10456]

theorem matrix_linear_eq_of_matrix_lem_1086 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (matrixMatrixDef_262 𝔽 t)) = (st.e ι S).map (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 n t)) := by
  rw [st.map, core_arithmetic_eq_of_matrix_lem_664]

theorem matrix_linear_eq_of_matrix_lem_1408 (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.tensorLiouvilleDef_10 (matrixMatrixDef_262 𝔽 t)) = (st.e κ S).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 n t)) := by
  rw [st.comap, core_arithmetic_eq_of_matrix_lem_664]

end MatrixLinearStableNs

theorem matrix_eq_lem_1802 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι : Type} [Fintype ι]
    [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_12, matrix_eq_zero_lem_30, polynomial_rings_mem_lem_82, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end Arithmetic2.AllDegreesForm

end

end

section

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

theorem core_arithmetic_eq_lem_17298 (S : E.B.M.Sub ι) : T'.ConvexMeasureNs26 (E.coreArithmeticDef_1062 ℓ h ι S) ∧ T'.artinGaloisDef_56 (E.coreArithmeticDef_1062 ℓ h ι S) =
    ConvexMeasureNs826.matrixLinearDef_900 S := by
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
    E.coreArithmeticDef_1062 ℓ h ι (S ⊓ S'.tensorLiouvilleDef_10 (matrixMatrixDef_262 𝔽 t)) =
        E.coreArithmeticDef_1062 ℓ h ι S ⊓ (E.coreArithmeticDef_1062 ℓ h κ S').tensorLiouvilleDef_10 t := by
  apply (h.e ι).injective
  rw [core_arithmetic_eq_lem_11672, map_inf, E.st.matrix_linear_eq_of_matrix_lem_1408, A.core_arithmetic_eq_of_matrix_prime_lem_12, map_inf, h.comap, core_arithmetic_eq_lem_11672, core_arithmetic_eq_lem_11672]

theorem core_arithmetic_eq_lem_23800 (a : T'.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).app g (h.e ι S))
    (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.coreArithmeticDef_1062 ℓ h ι S) =
        E.coreArithmeticDef_1062 ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, core_arithmetic_eq_lem_11672, core_arithmetic_eq_lem_11672, A.prop_fld_916, E.act]

theorem finrank_eq_of_matrix_lem_12 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.coreArithmeticDef_1062 ℓ h κ (S.map (matrixMatrixDef_262 𝔽 t)))
        ((E.coreArithmeticDef_1062 ℓ h ι S).map t) =
      A.matrixMatrixPrimeDef ℓ (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.coreArithmeticDef_1062 ℓ h κ (S.map (matrixMatrixDef_262 𝔽 t))) ((E.coreArithmeticDef_1062 ℓ h ι S).map t)
  rw [Fintype.card_fin, core_arithmetic_eq_lem_11672, h.map, core_arithmetic_eq_lem_11672, E.st.matrix_linear_eq_of_matrix_lem_1086] at key
  exact key

end WittSubspaceNs622
end Arithmetic2.AllDegreesForm

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

namespace WittSubspaceNs156
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : Closed2} (h : WittSubspaceNs156 T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def matrixMatrixDef_52 (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ :=
  (h.e κ).symm ((h.e ι X).map (lin_indep_eq_lem ω t))

theorem finrank_eq_of_matrix_lem (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.matrixMatrixDef_52 ω (matrixMatrixDef_262 (𝓞 𝔽) t) X =
    X.map t := by
  have hc : matrixMatrixDef_262 ℤ (matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t) = matrixMatrixDef_176 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [matrixMatrixDef_52, core_arithmetic_eq_of_matrix_lem_664, hc, ← h.map, OrderIso.symm_apply_apply]

theorem core_arithmetic_eq_of_matrix_lem_738 (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrixMatrixDef_52 ω (t * s) X = h.matrixMatrixDef_52 ω t (h.matrixMatrixDef_52 ω s X) := by
  rw [matrixMatrixDef_52, matrixMatrixDef_52, matrixMatrixDef_52, OrderIso.apply_symm_apply, CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_of_matrix_lem_768]

theorem core_arithmetic_eq_of_matrix_lem_820 (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.matrixMatrixDef_52 ω t (X ⊔ X') = h.matrixMatrixDef_52 ω t X ⊔ h.matrixMatrixDef_52 ω t X' := by
  rw [matrixMatrixDef_52, matrixMatrixDef_52, matrixMatrixDef_52, (h.e ι).map_sup, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, (h.e κ).symm.map_sup]

theorem core_arithmetic_le_of_matrix_lem_6 (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrixMatrixDef_52 ω (t + t') X ≤ h.matrixMatrixDef_52 ω t X ⊔ h.matrixMatrixDef_52 ω t' X := by
  rw [matrixMatrixDef_52, matrixMatrixDef_52, matrixMatrixDef_52, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, core_arithmetic_eq_of_matrix_lem_192]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [matrix_eq_zero_lem_80]
  exact add_mem (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 le_sup_left (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩))
    (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 le_sup_right (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩))

end WittSubspaceNs156

namespace WittSubspaceNs622
variable {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed2}
  (h : WittSubspaceNs156 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_le_of_matrix_lem_10 (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.matrixMatrixDef_52 ω t (E.coreArithmeticDef_1062 ℓ h ι S) ≤ E.coreArithmeticDef_1062 ℓ h κ (S.map (matrixLinearDef_18 t)) := by
  change (h.e κ).symm ((h.e ι (E.coreArithmeticDef_1062 ℓ h ι S)).map (lin_indep_eq_lem ω t)) ≤
    (h.e κ).symm (A.IsPolynomialRingsExistsPred102 ℓ (E.st.e κ (S.map (matrixLinearDef_18 t))))
  rw [core_arithmetic_eq_lem_11672, (h.e κ).symm.le_iff_le, E.st.map, core_arithmetic_eq_of_finrank_matrix_lem E.b_eq]
  exact A.convex_measure_eq_of_matrix_lem_88 ℓ _ _

end WittSubspaceNs622
end Arithmetic2.AllDegreesForm

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

namespace WittSubspaceNs622
variable {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed2}
  (h : WittSubspaceNs156 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem matrix_eq_lem_94 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : matrixLinearDef_18 (Matrix.of fun _ _ : Unit => c) =
      (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [matrixLinearDef_18]
  rw [← core_arithmetic_eq_of_finrank_matrix_lem E.b_eq, ← E.st.map, ht, matrix_eq_lem_1802 hc']

private theorem matrix_le_lem_172 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.IsPolynomialRingsExistsPred102 ℓ (E.st.e Unit S)).map (lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => c)) ≤
        A.IsPolynomialRingsExistsPred102 ℓ (E.st.e Unit S) := by
  have key := A.convex_measure_eq_of_matrix_lem_88 ℓ (lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [matrix_eq_lem_94 E c hc S] at key

private theorem finrank_matrix_eq_lem_2 (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.IsPolynomialRingsExistsPred102 ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
        (lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => a)) =
      (A.IsPolynomialRingsExistsPred102 ℓ (E.st.e Unit S)).map (lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set MatrixLinearNs1520 := A.IsPolynomialRingsExistsPred102 ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.prop_fld_224 ℓ (E.st.e Unit S)).1
  have hC : MatrixLinearNs1520 ∈ T.C _ := hpure.1
  have h_mem_hyp_3060 : O ∈ T.C _ := Closed2.convex_measure_le_lem_3976
  refine le_antisymm ?_ (le_inf (matrix_le_lem_172 E ℓ a ha S) (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hpure.2.1))
  set Y := MatrixLinearNs1520 ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.matrix_mem_fld_2 R O h_mem_hyp_3060)
  set Z := O ⊓ Y.tensorLiouvilleDef_10 R
  have IsConvexMeasureExistsPred82 : Z ∈ T.C _ := T.convex_measure_prop_of_matrix_lem_4 R O h_mem_hyp_3060 Y hY
  have h_step_hyp_5020 : Z.map R = Y := by
    rw [CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have h_lt_hyp_2124 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => a')
  have h_eq_hyp_1778 : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        matrixMatrixDef_262 (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, matrixMatrixDef_262,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq,
            smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show lin_indep_eq_lem ω _ * lin_indep_eq_lem ω _ = _
    rw [← core_arithmetic_eq_of_matrix_lem_768, e1, core_arithmetic_eq_of_matrix_lem_664, finrank_matrix_lt_lem_4]
    exact Matrix.ext fun i j => by simp only [matrixMatrixDef_262, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.tensorPower (padicValInt ℓ q) Z := A.witt_subspace_eq_zero_of_prime_lem_2 ℓ Z IsConvexMeasureExistsPred82 q hq
  have h2 : MatrixLinearNs1520 ⊓ O.map (q • 1) = T.tensorPower (padicValInt ℓ q) MatrixLinearNs1520 := by
    rw [A.witt_subspace_eq_zero_of_prime_lem_2 ℓ O h_mem_hyp_3060 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ MatrixLinearNs1520 ⊓ O.map (q • 1) := by
    rw [← h_eq_hyp_1778, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, h_step_hyp_5020]
    exact le_inf ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_left).trans (matrix_le_lem_172 E ℓ a' h_lt_hyp_2124 S))
      (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right)
  rw [h1, h2] at h3
  rw [← h_step_hyp_5020]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ((Closed2.submodule_abs_le_lem_32 _ IsConvexMeasureExistsPred82 hC).1 h3)

theorem padic_val_finrank_matrix_eq_lem (hs : E.IsPadicValFinrankMatrixNeZeroPred fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit)
    (ha : a ≠ 0) :
    T'.rel (E.coreArithmeticDef_1062 ℓ h Unit S) (h.matrixMatrixDef_52 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * ConvexMeasureNs826.matrixLinearDef_900 S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [MatrixLinearNs110.matrixMatrixPrimeDef] at hidx
  rw [matrix_eq_lem_94 E a ha S] at hidx
  have hrel := h.rel (E.coreArithmeticDef_1062 ℓ h Unit S) (h.matrixMatrixDef_52 ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have complex_analytic_eq_lem_858 : h.e Unit (h.matrixMatrixDef_52 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
          (lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [WittSubspaceNs156.matrixMatrixDef_52, OrderIso.apply_symm_apply, h.matrix_linear_eq_lem_10182]
  rw [E.core_arithmetic_eq_lem_11672, complex_analytic_eq_lem_858, ← (A.pl ℓ).T.prop_fld_2318,
    finrank_matrix_eq_lem_2 E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * ConvexMeasureNs826.matrixLinearDef_900 S =
      padicValInt ℓ (Algebra.norm ℤ a) * ConvexMeasureNs826.matrixLinearDef_900 S / finrank ℚ 𝔽 by
        ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne')
        (ENNReal.natCast_ne_top _)]
  exact hrel

end WittSubspaceNs622
end Arithmetic2.AllDegreesForm

end

end
