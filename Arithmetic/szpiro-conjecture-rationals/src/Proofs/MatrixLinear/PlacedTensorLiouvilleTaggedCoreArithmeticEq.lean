module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs576

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R]

theorem Sub.core_arithmetic_eq_of_matrix_lem_222 {M : CoreArithmeticNs170.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (p : Matrix ι μ R)
    (k : Matrix κ μ R) : Sub.tensorLiouvilleDef_10 (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.tensorLiouvilleDef_10 k ⊥ ⊓ Sub.tensorLiouvilleDef_10 p ⊥ :=
  Sub.ext fun x => by
    simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, Sub.matrix_linear_iff_of_matrix_lem, Sub.matrix_eq_lem_10, Submodule.mem_bot, matrix_eq_lem_2080,
      funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, and_comm]

theorem core_arithmetic_le_lem_1182 (M N : CoreArithmeticNs170.{u} R) : ∃ (P : CoreArithmeticNs170.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  obtain ⟨φ, hφ⟩ := matrix_linear_eq_lem_1164 (N := fun b => cond b M N) true
  obtain ⟨ψ, hψ⟩ := matrix_linear_eq_lem_1164 (N := fun b => cond b M N) false
  exact ⟨_, φ, ψ, fun A B => ⟨IsSubmoduleIffPred52 (M := fun b => cond b M N) (Bool.rec B A), hφ _ _, hψ _ _⟩⟩
end CoreArithmeticNs170

namespace ConvexMeasureNs826
open CoreArithmeticNs170
variable {R : Type} [CommRing R] {M N : ConvexMeasureNs826.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem core_arithmetic_eq_of_matrix_lem_396 (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    matrixLinearDef_900 ((S ⊓ Sub.tensorLiouvilleDef_10 k ⊥).map p : M.Sub ι) =
      matrixLinearDef_900 (S.map (Matrix.fromRows p k) : M.Sub _) - matrixLinearDef_900 (S.map k : M.Sub κ) := by
  have h₁ := convex_measure_eq_of_matrix_lem_64 k S
  have h₂ := convex_measure_eq_of_matrix_lem_64 (Matrix.fromRows p k) S
  have h₃ := convex_measure_eq_of_matrix_lem_64 p (S ⊓ Sub.tensorLiouvilleDef_10 k ⊥)
  rw [Sub.core_arithmetic_eq_of_matrix_lem_222, ← inf_assoc] at h₂
  linarith

theorem matrix_linear_eq_of_matrix_lem_594 (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.coreArithmeticDef_34 U).map t = (⨆ i, Sub.suppSumDef (fun k => t k ((), i)) (U i) : M.Sub κ) :=
  (matrix_eq_lem_654 (Matrix.of fun k i => t k ((), i)) U).symm

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤) (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    matrixLinearDef_900 (M := M) (⨆ i, Sub.suppSumDef (fun k => t k i) (U (a i))) = matrixLinearDef_900 (M := N) (⨆ i, Sub.suppSumDef (fun k => t k i) (V (a i))))
include hU hV h

theorem matrix_linear_prop_lem_2398 {P : CoreArithmeticNs170.{u} R} (φ : P.Hom M.toCoreArithmeticNs170) (ψ : P.Hom N.toCoreArithmeticNs170) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : ConvexMeasureNs104 (Set.range W) ι A) : matrixLinearDef_900 (M := N) (ψ.app ι A) = matrixLinearDef_900 (M := M) (φ.app ι A) := by
  obtain ⟨n, m, S, k, p, hS, rfl⟩ := hA.mvpoly_poly_abs_eq_lem
  have tag : ∀ i, ∃ j, φ.app Unit (S i) = U j ∧ ψ.app Unit (S i) = V j := fun i => by
    rcases hS i with ⟨j, e⟩ | e
    · exact ⟨j, e ▸ hφ j, e ▸ hψ j⟩
    · exact ⟨none, by rw [e, φ.matrix_linear_eq_lem_13016, hU], by rw [e, ψ.matrix_linear_eq_lem_13016, hV]⟩
  choose a ha ha' using tag
  simp only [Hom.core_arithmetic_eq_lem_4674, Hom.matrix_linear_eq_lem_1646, Hom.matrix_fld_26, Hom.matrix_linear_eq_lem_9968, Hom.matrix_linear_eq_lem_9818, ha, ha', core_arithmetic_eq_of_matrix_lem_396,
    matrix_linear_eq_of_matrix_lem_594]
  exact congrArg₂ (· - ·) (h a (Matrix.of fun r i => Matrix.fromRows p k r ((), i))).symm
    (h a (Matrix.of fun r i => k r ((), i))).symm

theorem matrix_linear_prop_lem_2252 (hgen : ∀ (ι : Type) [Fintype ι],
      ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (L := M.Sub ι) {A | ConvexMeasureNs104 (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170, (∀ j, χ.app Unit (U j) = V j) ∧ ConvexMeasureNs748 χ := by
  obtain ⟨P, φ, ψ, pair⟩ := core_arithmetic_le_lem_1182 M.toCoreArithmeticNs170 N.toCoreArithmeticNs170
  choose W hφ hψ using fun j => pair (U j) (V j)
  have IsCombinatoricsGraphIffPred16 := abs_iff_lem_208 (Set.range W)
  have word : ∀ ι [Fintype ι] A, ConvexMeasureNs104 (Set.range W) ι (IsCombinatoricsGraphIffPred16.IsTensorLiouvilleEqPred10.app ι A) := fun ι _ A =>
    IsCombinatoricsGraphIffPred16.core_arithmetic_mem_lem_28.le ⟨A, rfl⟩
  have dense : Hom.ConvexMeasureNs58 (N := M.toCoreArithmeticNs3730) (φ.comp IsCombinatoricsGraphIffPred16.IsTensorLiouvilleEqPred10) := fun ι _ B ε hε => by
    obtain ⟨δ, hδ, h_le_hyp_7184⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
      obtain ⟨δ, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨δ, ENNReal.ofReal_pos.1 h₁, h₂⟩
    obtain ⟨A, hA, d⟩ := (hgen ι).ge (Set.mem_univ B) δ hδ
    obtain ⟨A', hA', rfl⟩ := φ.core_arithmetic_le_of_prime_lem_10 (𝒱 := Set.range W) (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, hφ j⟩) hA
    obtain ⟨A'', rfl⟩ := IsCombinatoricsGraphIffPred16.core_arithmetic_mem_lem_28.ge hA'
    refine ⟨A'', lt_trans ?_ h_le_hyp_7184⟩
    rw [convex_measure_eq_lem_6992, convex_measure_eq_lem_6992, ← ENNReal.ofReal_add (ConvexMeasureNs2062.convex_measure_le_lem_3808 ..) (ConvexMeasureNs2062.convex_measure_le_lem_3808 ..),
      ENNReal.ofReal_lt_ofReal_iff hδ, ← ConvexMeasureNs2062.convex_measure_le_lem_906, ConvexMeasureNs2062.convex_measure_le_lem_2826]
    exact d
  have statement_type_bridge : ∀ ι [Fintype ι] A B, N.rel ((ψ.comp IsCombinatoricsGraphIffPred16.IsTensorLiouvilleEqPred10).app ι A) ((ψ.comp IsCombinatoricsGraphIffPred16.IsTensorLiouvilleEqPred10).app ι B) =
      (1 : NNReal) * M.rel ((φ.comp IsCombinatoricsGraphIffPred16.IsTensorLiouvilleEqPred10).app ι A) ((φ.comp IsCombinatoricsGraphIffPred16.IsTensorLiouvilleEqPred10).app ι B) := fun ι _ A B => by
    rw [ENNReal.coe_one, one_mul, convex_measure_eq_lem_6992, convex_measure_eq_lem_6992, ConvexMeasureNs2062.rel, ConvexMeasureNs2062.rel, ← Hom.matrix_linear_eq_lem_1646,
      ← Hom.matrix_linear_eq_lem_1646]
    simp only [convex_measure_eq_lem_1920, Hom.matrix_linear_eq_lem_36, matrix_linear_prop_lem_2398 hU hV h φ ψ hφ hψ (word ι _)]
  obtain ⟨χ, ⟨ext, rel⟩, -⟩ := Hom.ConvexMeasureNs58.extend_2 (N := M.toCoreArithmeticNs3872) (P := N.toCoreArithmeticNs3872) dense (ψ.comp IsCombinatoricsGraphIffPred16.IsTensorLiouvilleEqPred10) 1 statement_type_bridge
  refine ⟨χ, fun j => ?_, convex_measure_prop_lem_404 fun ι _ A B => by rw [rel, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ := IsCombinatoricsGraphIffPred16.core_arithmetic_mem_lem_28.ge (ConvexMeasureNs104.gen ⟨j, rfl⟩)
  have := ext Unit A
  rwa [Hom.matrix_linear_eq_lem_36, Hom.matrix_linear_eq_lem_36, hA, hφ, hψ] at this
end Tagged
end ConvexMeasureNs826

end PlacedTensorLiouville
