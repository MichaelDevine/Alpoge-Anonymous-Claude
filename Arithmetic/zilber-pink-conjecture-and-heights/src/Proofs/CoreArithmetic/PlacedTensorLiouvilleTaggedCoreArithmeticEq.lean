module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs576Part2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R]

theorem Sub.core_arithmetic_eq_of_matrix_lem_222 {M : CoreArithmeticNs170.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (p : Matrix ι μ R) (k : Matrix κ μ R) :
    Sub.tensorLiouvilleDef_10 (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.tensorLiouvilleDef_10 k ⊥ ⊓ Sub.tensorLiouvilleDef_10 p ⊥ :=
  Sub.ext fun x => by
    simp [matrix_eq_lem_2080, funext_iff, Sum.forall, and_comm]

theorem core_arithmetic_le_lem_1182 (M N : CoreArithmeticNs170.{u} R) : ∃ (P : CoreArithmeticNs170.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  let F : Bool → CoreArithmeticNs170.{u} R := fun b => cond b M N
  obtain ⟨φ, hφ⟩ := matrix_linear_eq_lem_1164 (N := F) true
  obtain ⟨ψ, hψ⟩ := matrix_linear_eq_lem_1164 (N := F) false
  exact ⟨CoreArithmeticNs170.coreArithmeticDef_34 F, φ, ψ, fun A B =>
    ⟨IsSubmoduleIffPred52 fun b => Bool.rec (motive := fun b => (F b).Sub Unit) B A b, hφ Unit _, hψ Unit _⟩⟩
end CoreArithmeticNs170

namespace ConvexMeasureNs826
open CoreArithmeticNs170
variable {R : Type} [CommRing R] {M N : ConvexMeasureNs826.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem core_arithmetic_eq_of_matrix_lem_396 (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    matrixLinearDef_900 ((S ⊓ Sub.tensorLiouvilleDef_10 k ⊥).map p : M.Sub ι) =
      matrixLinearDef_900 (S.map (Matrix.fromRows p k) : M.Sub _) - matrixLinearDef_900 (S.map k : M.Sub κ) := by
  have h1 := convex_measure_eq_of_matrix_lem_64 (Matrix.fromRows p k) S
  rw [Sub.core_arithmetic_eq_of_matrix_lem_222, ← inf_assoc] at h1
  linarith [convex_measure_eq_of_matrix_lem_64 k S, convex_measure_eq_of_matrix_lem_64 p (S ⊓ Sub.tensorLiouvilleDef_10 k ⊥)]

theorem matrix_linear_eq_of_matrix_lem_594 (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.coreArithmeticDef_34 U).map t = (⨆ i, Sub.suppSumDef (fun k => t k ((), i)) (U i) : M.Sub κ) := by
  rw [matrix_eq_lem_654 (fun k i => t k ((), i)) U]
  congr 1

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤)
  (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    matrixLinearDef_900 (M := M) (⨆ i, Sub.suppSumDef (fun k => t k i) (U (a i))) =
      matrixLinearDef_900 (M := N) (⨆ i, Sub.suppSumDef (fun k => t k i) (V (a i))))
include hU hV h

theorem matrix_linear_prop_lem_2398 {P : CoreArithmeticNs170.{u} R} (φ : P.Hom M.toCoreArithmeticNs170) (ψ : P.Hom N.toCoreArithmeticNs170) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : ConvexMeasureNs104 (Set.range W) ι A) : matrixLinearDef_900 (M := N) (ψ.app ι A) = matrixLinearDef_900 (M := M) (φ.app ι A) := by
  obtain ⟨n, m, W', k, p, hW', rfl⟩ := hA.mvpoly_poly_abs_eq_lem
  have ex : ∀ j, ∃ o, φ.app Unit (W' j) = U o ∧ ψ.app Unit (W' j) = V o := fun j => by
    rcases hW' j with ⟨o, ho⟩ | ho
    · exact ⟨o, ho ▸ hφ o, ho ▸ hψ o⟩
    · exact ⟨none, by rw [ho, Hom.matrix_linear_eq_lem_13016, hU], by rw [ho, Hom.matrix_linear_eq_lem_13016, hV]⟩
  choose a ha using ex
  have key : ∀ {κ' : Type} [Fintype κ'] (t : Matrix κ' (Unit × Fin n) R),
      matrixLinearDef_900 (M := N) ((Sub.coreArithmeticDef_34 fun j => V (a j)).map t) =
        matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun j => U (a j)).map t) := fun t => by
    rw [matrix_linear_eq_of_matrix_lem_594, matrix_linear_eq_of_matrix_lem_594, h a fun k i => t k ((), i)]
  simp only [Hom.core_arithmetic_eq_lem_4674, Hom.matrix_linear_eq_lem_1646, Hom.matrix_fld_26, Hom.matrix_linear_eq_lem_9968, Hom.matrix_linear_eq_lem_9818, ha]
  rw [core_arithmetic_eq_of_matrix_lem_396, core_arithmetic_eq_of_matrix_lem_396, key, key]

theorem matrix_linear_prop_lem_2252 (hgen : ∀ (ι : Type) [Fintype ι],
      ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (L := M.Sub ι) {A | ConvexMeasureNs104 (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170, (∀ j, χ.app Unit (U j) = V j) ∧ ConvexMeasureNs748 χ := by
  obtain ⟨P, φ, ψ, hP⟩ := CoreArithmeticNs170.core_arithmetic_le_lem_1182 M.toCoreArithmeticNs170 N.toCoreArithmeticNs170
  choose W hW using fun j => hP (U j) (V j)
  have hC := abs_iff_lem_208 (M := P) (Set.range W)
  have hlg := fun (ι : Type) [Fintype ι] (A : hC.matrix_linear_ne_zero_lem_22.Sub ι) => matrix_linear_prop_lem_2398 hU hV h φ ψ
    (fun j => (hW j).1) (fun j => (hW j).2) (hC.core_arithmetic_mem_lem_28.subset ⟨A, rfl⟩)
  have hd : CoreArithmeticNs170.Hom.ConvexMeasureNs58 (N := M.toCoreArithmeticNs3872.toCoreArithmeticNs3730) (φ.comp hC.IsTensorLiouvilleEqPred10) := by
    intro ι _ B ε hε
    obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    rw [ENNReal.ofReal_pos] at hr
    obtain ⟨b, hb, hdb⟩ := (hgen ι).symm.subset (Set.mem_univ B) r hr
    obtain ⟨A₀, hA₀, rfl⟩ :=
      Hom.core_arithmetic_le_of_prime_lem_10 φ (𝒱 := Set.range W) (𝒰 := Set.range U)
        (fun _ ⟨j, hj⟩ => ⟨W j, ⟨j, rfl⟩, (hW j).1.trans hj⟩) hb
    obtain ⟨A, hA⟩ : A₀ ∈ Set.range (hC.IsTensorLiouvilleEqPred10.app ι) := hC.core_arithmetic_mem_lem_28.symm.subset hA₀
    refine ⟨A, ?_⟩
    rw [Hom.matrix_linear_eq_lem_36, hA, convex_measure_eq_lem_6992, convex_measure_eq_lem_6992,
      ← ENNReal.ofReal_add (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _) (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _), ← ConvexMeasureNs2062.convex_measure_le_lem_906,
      ConvexMeasureNs2062.convex_measure_le_lem_2826]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).2 hdb).trans hrε
  obtain ⟨χ, ⟨h_step_hyp_23344, h_step_hyp_52644⟩, -⟩ := hd.extend_2 (P := N.toCoreArithmeticNs3872) (ψ.comp hC.IsTensorLiouvilleEqPred10) 1
    fun ι _ A B => by
      simp only [ENNReal.coe_one, one_mul, convex_measure_eq_lem_6992, ConvexMeasureNs2062.rel, Hom.matrix_linear_eq_lem_36, ← Hom.matrix_linear_eq_lem_1646,
        convex_measure_eq_lem_1920, hlg]
  refine ⟨χ, fun j => ?_, convex_measure_prop_lem_404 fun ι _ A B => by rw [h_step_hyp_52644, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ : W j ∈ Set.range (hC.IsTensorLiouvilleEqPred10.app Unit) :=
    hC.core_arithmetic_mem_lem_28.symm.subset (ConvexMeasureNs104.gen ⟨j, rfl⟩)
  simpa only [Hom.matrix_linear_eq_lem_36, hA, hW] using h_step_hyp_23344 Unit A
end Tagged
end ConvexMeasureNs826

end PlacedTensorLiouville
