module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceNs622
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace MatrixLinearNs2086

theorem matrix_eq_lem_2776 {R : Type} [CommRing R] {M : CoreArithmeticNs170 R} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] (t : Matrix κ ι R) (u : Matrix κ' ι' R) (A : M.Sub ι) (B : M.Sub ι') :
    (A.convex_measure_eq_lem_4092 B).map (Matrix.fromBlocks t 0 0 u) = (A.map t).convex_measure_eq_lem_4092 (B.map u) := by
  ext y
  simp only [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨⟨_, hx1, ?_⟩, ⟨_, hx2, ?_⟩⟩
    · funext k
      rw [matrix_eq_lem_1444]
      simp only [Sum.elim_inl, matrix_eq_zero_lem_84, Pi.add_apply, Pi.zero_apply, add_zero]
    · funext k
      rw [matrix_eq_lem_1444]
      simp only [Sum.elim_inr, matrix_eq_zero_lem_84, Pi.add_apply, Pi.zero_apply, zero_add]
  · rintro ⟨⟨a, ha, hay⟩, ⟨c, hc, h_mem_hyp_4048⟩⟩
    refine ⟨Sum.elim a c, ⟨ha, hc⟩, ?_⟩
    funext k
    cases k with
    | inl k =>
      rw [matrix_eq_lem_1444]
      simp only [Sum.elim_inl, matrix_eq_zero_lem_84, Pi.add_apply, Pi.zero_apply, add_zero]
      exact congrFun hay k
    | inr k =>
      rw [matrix_eq_lem_1444]
      simp only [Sum.elim_inr, matrix_eq_zero_lem_84, Pi.add_apply, Pi.zero_apply, zero_add]
      exact congrFun h_mem_hyp_4048 k

theorem matrix_linear_eq_lem_5248 (K : Type) [CommRing K] {κ ι : Type} (f : κ → ι) : matrixMatrixDef_262 K (IsCoreArithmeticExistsPred526 ℤ f) = IsCoreArithmeticExistsPred526 K f := by
  ext k i
  simp only [matrixMatrixDef_262, IsCoreArithmeticExistsPred526, Matrix.map_apply]
  split_ifs <;> simp

theorem artin_galois_lt_lem_282 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) {κ ι : Type} (f : κ → ι) : matrixDef_8 b (IsCoreArithmeticExistsPred526 L f) = IsCoreArithmeticExistsPred526 ℚ (Prod.map f id) := by
  ext p q
  simp only [matrixDef_8, IsCoreArithmeticExistsPred526]
  by_cases h1 : q.1 = f p.1 <;> by_cases h2 : q.2 = p.2 <;>
    simp [h1, h2, Prod.ext_iff, Finsupp.single_apply]

theorem matrix_linear_eq_of_prime_lem_74 (A : MatrixLinearNs110) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : κ ≃ ι) (Z : A.M.Sub ι) :
    A.red P (Z.map (IsCoreArithmeticExistsPred526 ℚ f)) = (A.red P Z).map (IsCoreArithmeticExistsPred526 _ f) := by
  have h1 := (A.convex_measure_le_of_matrix_lem_34 P (IsCoreArithmeticExistsPred526 ℤ f) Z).1
  have h2 := (A.convex_measure_le_of_matrix_lem_34 P (IsCoreArithmeticExistsPred526 ℤ f.symm) (Z.map (IsCoreArithmeticExistsPred526 ℚ f))).1
  simp only [matrix_linear_eq_lem_5248] at h1 h2
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_eq_lem_2946, Equiv.self_comp_symm, matrix_eq_lem_1206, CoreArithmeticNs170.Sub.matrix_eq_lem] at h2
  refine le_antisymm ?_ h1
  have h3 := CoreArithmeticNs170.Sub.matrix_le_lem_6 (IsCoreArithmeticExistsPred526 _ f) h2
  rwa [CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_eq_lem_2946, Equiv.symm_comp_self, matrix_eq_lem_1206, CoreArithmeticNs170.Sub.matrix_eq_lem] at h3

end MatrixLinearNs2086

namespace WittSubspaceNs622
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : MatrixLinearNs110} (core_arithmetic_eq_lem_16174 : WittSubspaceNs622 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* PrimeZmodPrimeStruct P)

theorem matrix_linear_eq_lem_6076 {κ' : Type} [Fintype κ'] [DecidableEq κ'] (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) (S' : core_arithmetic_eq_lem_16174.W.M.Sub κ') :
    core_arithmetic_eq_lem_16174.e (κ ⊕ κ') (S.convex_measure_eq_lem_4092 S') =
      ((core_arithmetic_eq_lem_16174.e κ S).convex_measure_eq_lem_4092 (core_arithmetic_eq_lem_16174.e κ' S')).map (IsCoreArithmeticExistsPred526 ℚ (Equiv.sumProdDistrib κ κ' D)) := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (s := IsCoreArithmeticExistsPred526 ℚ (Equiv.sumProdDistrib κ κ' D).symm)
    (by rw [matrix_eq_lem_2946, Equiv.symm_comp_self, matrix_eq_lem_1206])
    (by rw [matrix_eq_lem_2946, Equiv.self_comp_symm, matrix_eq_lem_1206])]
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, map_inf, core_arithmetic_eq_lem_16174.matrix_fld_14, core_arithmetic_eq_lem_16174.matrix_fld_14, MatrixLinearNs2086.artin_galois_lt_lem_282, MatrixLinearNs2086.artin_galois_lt_lem_282]
  ext x
  simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678]
  exact Iff.rfl

theorem matrix_eq_lem_2792 {κ' : Type} [Fintype κ'] [DecidableEq κ'] :
    matrixDef_320 ω ι (κ ⊕ κ') * IsCoreArithmeticExistsPred526 (PrimeZmodPrimeStruct P) (Equiv.sumProdDistrib κ κ' D) =
      Matrix.fromBlocks (matrixDef_320 ω ι κ) 0 0 (matrixDef_320 ω ι κ') := by
  ext i q
  rw [Matrix.mul_apply, Finset.sum_eq_single ((Equiv.sumProdDistrib κ κ' D).symm q)]
  · simp only [IsCoreArithmeticExistsPred526, Equiv.apply_symm_apply, if_true, mul_one]
    rcases i with k | k <;> rcases q with ⟨k', d⟩ | ⟨k', d⟩ <;>
      simp [matrixDef_320, Matrix.fromBlocks]
  · intro p _ hp
    simp only [IsCoreArithmeticExistsPred526]
    rw [if_neg, mul_zero]
    intro h
    exact hp (by rw [h, Equiv.symm_apply_apply])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem matrix_linear_eq_lem_14108 (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) (S' : core_arithmetic_eq_lem_16174.W.M.Sub κ') :
    core_arithmetic_eq_lem_16174.primeDef_242 ω ι (S.convex_measure_eq_lem_4092 S') = (core_arithmetic_eq_lem_16174.primeDef_242 ω ι S).convex_measure_eq_lem_4092 (core_arithmetic_eq_lem_16174.primeDef_242 ω ι S') := by
  simp only [WittSubspaceNs622.primeDef_242]
  rw [core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_6076 S S', MatrixLinearNs2086.matrix_linear_eq_of_prime_lem_74, A.matrix_linear_eq_of_finrank_lem_2, CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_eq_lem_2792 ω ι,
    MatrixLinearNs2086.matrix_eq_lem_2776]

end WittSubspaceNs622

end AnalyticZeroFree.Field
