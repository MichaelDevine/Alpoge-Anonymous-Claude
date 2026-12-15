module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.ArtinGalois.LogCotangentLinearArtinGalois1012

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs1502
open MvPolynomial

namespace CoreArithmeticProdNs
variable (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

def combinatorics_graph_eq_of_finrank_lem (ξ : Fin (S.r + 1) → Ω) : Fin (S.r + 1) → IntermediateField.adjoin S.E (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem matrix_linear_eq_lem_1924 (ξ : Fin (S.r + 1) → Ω) :
    IntermediateField.adjoin S.E (Set.range (combinatorics_graph_eq_of_finrank_lem S ξ)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem artin_galois_eq_of_mvpoly_poly_lem_158 (ξ : Fin (S.r + 1) → Ω) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (combinatorics_graph_eq_of_finrank_lem S ξ) p : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem artin_galois_prop_lem_1188 {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (ho : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) :
    S.ω.IsAbelianHeightsEqZeroPred8 o (combinatorics_graph_eq_of_finrank_lem S ξ) :=
  ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.ext ((artin_galois_eq_of_mvpoly_poly_lem_158 S ξ (S.ρ i)).trans (ho.2.2 i))⟩

def core_arithmetic_prop_of_inj_lem {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) :
    Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)) where
  toFun x := ⟨D x, hD x x.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [Derivation.leibniz])

theorem artin_galois_eq_lem_6048 {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ))
    (x : IntermediateField.adjoin S.E (Set.range ξ)) : (core_arithmetic_prop_of_inj_lem S D hD x : Ω) = D x := rfl

theorem artin_galois_eq_lem_8130 {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (D' : Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)))
    (hD : ∀ x, (D' x : Ω) = D x) (a : Fin S.ω.g) (o : Fin (S.r + 1)) :
    ((S.ω.value_2 a o (combinatorics_graph_eq_of_finrank_lem S ξ) D' : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = S.ω.value_2 a o ξ D := by
  simp only [PolynomialRingsNs1216.value_2, IntermediateField.coe_sum, IntermediateField.coe_mul, artin_galois_eq_of_mvpoly_poly_lem_158, hD]
  rfl

theorem artin_galois_eq_lem_7614 {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (hP : P.ConvexMeasureNs74 ξ)
    (ho : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) (D : Derivation S.E Ω Ω) (a : Fin S.ω.g) : S.artinGaloisDef_1510 D P a = S.ω.value_2 a o ξ D := by
  rw [MatrixLinearNs708.artinGaloisDef_1510, PolynomialRingsNs1216.PolynomialRingsNs1508.zmod_eq_lem_400 S.G S.homogeneous a _ hP ho]
  rfl

end CoreArithmeticProdNs

open CoreArithmeticProdNs in
theorem artin_galois_prop_lem_812 (hCK : MvpolyPolyStruct258) (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) (hP : P.ConvexMeasureNs74 ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω) (σ : Fin q → Fin S.ω.g)
    (he : ∀ s, ∃ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
      D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) ∧ S.artinGaloisDef_1510 D P = e s)
    (h_mem_hyp_2074 : ∀ D : Derivation S.E Ω Ω, S.artinGaloisDef_1510 D P = ∑ s, S.artinGaloisDef_1510 D P (σ s) • e s) :
    ∃ (m : ℕ) (f : Fin m → Fin S.ω.g → S.E),
      (∀ j, ∃ D : Derivation S.E Ω Ω, S.artinGaloisDef_1510 D P = fun a => algebraMap S.E Ω (f j a)) ∧
      ∀ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
        D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) → (∀ s a, D (e s a) = 0) →
        S.artinGaloisDef_1510 D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  set K := IntermediateField.adjoin S.E (Set.range ξ) with h_step_hyp_26958
  have h_eq_hyp_3172 := (hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o (combinatorics_graph_eq_of_finrank_lem S ξ)
    (artin_galois_prop_lem_1188 S ho) (matrix_linear_eq_lem_1924 S ξ)).1
  obtain ⟨m, f, hf⟩ := h_eq_hyp_3172
  refine ⟨m, f, fun j => ?_, fun D hD h_step_hyp_14332 => ?_⟩
  · obtain ⟨D', -, hD'⟩ := (hf fun a => algebraMap S.E K (f j a)).2
      (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨D, hD⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (K := Ω) D'
    refine ⟨D, funext fun a => ?_⟩
    rw [artin_galois_eq_lem_7614 S hP ho, ← artin_galois_eq_lem_8130 S D D' (fun x => (hD x).symm) a o]
    exact congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hD'
  · set D' := core_arithmetic_prop_of_inj_lem S D hD
    choose CoreArithmeticNs3580 hDs using he
    have hwe : ∀ s a, ((S.ω.value_2 a o (combinatorics_graph_eq_of_finrank_lem S ξ) (core_arithmetic_prop_of_inj_lem S (CoreArithmeticNs3580 s) (hDs s).1) : K) : Ω) = e s a :=
      fun s a => (artin_galois_eq_lem_8130 S (CoreArithmeticNs3580 s) _ (fun _ => rfl) a o).trans
        ((artin_galois_eq_lem_7614 S hP ho (CoreArithmeticNs3580 s) a).symm.trans (congrFun (hDs s).2 a))
    have h_scheme_eq_hyp_10 : MatrixLinearNs836 (fun (D : Derivation S.E K K) a => S.ω.value_2 a o (combinatorics_graph_eq_of_finrank_lem S ξ) D) D' := by
      intro U
      obtain ⟨U', hU'⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (K := Ω) U
      have h_step_hyp_40914 : ∀ b, ((D' (S.ω.value_2 b o (combinatorics_graph_eq_of_finrank_lem S ξ) U) : K) : Ω) = D (S.artinGaloisDef_1510 U' P b) := by
        intro b
        rw [artin_galois_eq_lem_6048, artin_galois_eq_lem_8130 S U' U (fun x => (hU' x).symm) b o, artin_galois_eq_lem_7614 S hP ho]
      refine ⟨∑ s, D' (S.ω.value_2 (σ s) o (combinatorics_graph_eq_of_finrank_lem S ξ) U) • core_arithmetic_prop_of_inj_lem S (CoreArithmeticNs3580 s) (hDs s).1, funext fun a => ?_⟩
      have matrixLinearDef_1242 := congrFun (map_sum (ArtinGaloisLinearNs.artinGaloisDef_1012 (E := S.E) S.ω o (combinatorics_graph_eq_of_finrank_lem S ξ))
        (fun s => D' (S.ω.value_2 (σ s) o (combinatorics_graph_eq_of_finrank_lem S ξ) U) • core_arithmetic_prop_of_inj_lem S (CoreArithmeticNs3580 s) (hDs s).1) Finset.univ) a
      simp only [map_smul, ArtinGaloisLinearNs.artin_galois_eq_lem_5058, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at matrixLinearDef_1242
      have mvpoly_poly_submodule_exists_lem_6 := congrFun (h_mem_hyp_2074 U') a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at mvpoly_poly_submodule_exists_lem_6
      apply Subtype.ext
      calc ((D' (S.ω.value_2 a o (combinatorics_graph_eq_of_finrank_lem S ξ) U) : K) : Ω) = D (S.artinGaloisDef_1510 U' P a) := h_step_hyp_40914 a
        _ = D (∑ s, S.artinGaloisDef_1510 U' P (σ s) * e s a) := by rw [mvpoly_poly_submodule_exists_lem_6]
        _ = ∑ s, D (S.artinGaloisDef_1510 U' P (σ s)) * e s a := by
          simp [map_sum, Derivation.leibniz, h_step_hyp_14332, mul_comm]
        _ = _ := by
          beta_reduce
          rw [matrixLinearDef_1242, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [IntermediateField.coe_mul, h_step_hyp_40914, hwe]
    have hmem := (hf fun a => S.ω.value_2 a o (combinatorics_graph_eq_of_finrank_lem S ξ) D').1 ⟨D', h_scheme_eq_hyp_10, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
    refine (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨fun j => (c j : Ω), funext fun a => ?_⟩
    have hca := congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_sum,
      IntermediateField.coe_mul] at hca ⊢
    rw [artin_galois_eq_lem_7614 S hP ho, ← artin_galois_eq_lem_8130 S D D' (fun _ => rfl) a o, ← hca]
    rfl

end Corollaries.LogCotangent.ArtinGaloisNs1502
