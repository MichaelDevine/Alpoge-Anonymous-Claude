import Proofs.MatrixLinear.BaseChangeMatrixLinear54
import Proofs.MatrixLinear.MatrixLinearNs46SuppCoeffAbs

noncomputable section

open scoped LaurentSeries TensorProduct

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs132.MatrixLinearNs226

open Arithmetic2.MilnorWood.Genus

variable {R : Type} [CommRing R] {g : ℕ}

def matrixLinearDef_52 (C : CoreArithmeticNs2430 R g) (l : {l : ℕ // l ∉ C.card_le_of_prime_lem_16}) : C.ring :=
  ⟨C.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩

private theorem matrix_linear_eq_lem_8586 {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : (c • y).1 = c • y.1 := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, matrix_linear_le_lem_1900, HahnSeries.single_zero_mul_eq_smul]

theorem lin_indep_eq_lem_40 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) : LinearIndependent R (matrixLinearDef_52 C) := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) hs
  simp only [AddSubmonoidClass.coe_finsetSum, matrix_linear_eq_lem_8586, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul, ZeroMemClass.coe_zero, HahnSeries.coeff_zero, matrixLinearDef_52] at h
  rw [Finset.sum_eq_single i ?_ (fun h => absurd hi h), hC.mvpoly_poly_submodule_exists_lem_28 i.1 i.2 i.1 i.2] at h
  · simpa using h
  · intro j _ hji
    have coeff_ne_zero_of_val_lem : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [hC.mvpoly_poly_submodule_exists_lem_28 j.1 j.2 i.1 i.2]
    simp [coeff_ne_zero_of_val_lem]

theorem submodule_le_lem_166 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) :
    (⊤ : Submodule R C.ring) ≤ Submodule.span R (Set.range (matrixLinearDef_52 C)) := by
  classical
  intro y _
  let S := (PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs1716.MatrixLinearNs46.supp_coeff_abs_ne_zero_lem y.1).toFinset
  let w : ℕ → C.ring := fun l => if h : l ∈ C.card_le_of_prime_lem_16 then 0 else y.1.coeff (-(l : ℤ)) • matrixLinearDef_52 C ⟨l, h⟩
  have hw : ∀ l, w l ∈ Submodule.span R (Set.range (matrixLinearDef_52 C)) := fun l => by
    by_cases h : l ∈ C.card_le_of_prime_lem_16
    · simp only [w, h, ↓reduceDIte]; exact zero_mem _
    · simp only [w, h, ↓reduceDIte]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hw' : ∀ l, (w l).1 = y.1.coeff (-(l : ℤ)) • C.f l := fun l => by
    by_cases h : l ∈ C.card_le_of_prime_lem_16
    · simp only [w, h, ↓reduceDIte, ZeroMemClass.coe_zero, hC.zero l h, smul_zero]
    · simp only [w, h, ↓reduceDIte, matrix_linear_eq_lem_8586, matrixLinearDef_52]
  have hy : y.1 = ∑ l ∈ S, y.1.coeff (-(l : ℤ)) • C.f l := by
    conv_lhs => rw [(PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs1716.MatrixLinearNs46.ideal_prime_iff_of_fin_place_lem_2 C hC y.1).1 y.2]
    refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq, S]
    intro h0
    exact hl (by simp [h0])
  have hz : (∑ l ∈ S, w l) = y := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, hy]
    exact Finset.sum_congr rfl fun l _ => hw' l)
  rw [← hz]
  exact Submodule.sum_mem _ fun l _ => hw l

def MatrixLinearStruct10 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) : Module.Basis {l : ℕ // l ∉ C.card_le_of_prime_lem_16} R C.ring :=
  Module.Basis.mk (lin_indep_eq_lem_40 hC) (submodule_le_lem_166 hC)

theorem core_arithmetic_eq_lem_250 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (l : {l : ℕ // l ∉ C.card_le_of_prime_lem_16}) :
    MatrixLinearStruct10 hC l = matrixLinearDef_52 C l := by
  simp [MatrixLinearStruct10]

def schemesCurvesDef_528 (C : CoreArithmeticNs2430 R g) {L : Type} [CommRing L] (ρ : R →+* L) : C.ring →+* (C.map ρ).ring :=
  ((Arithmetic2.MilnorWood.Genus.BaseChange.matrixLinearDef_54 ρ).comp (C.ring.val : C.ring →+* R⸨X⸩)).codRestrict
    (C.map ρ).ring fun y => Arithmetic2.MilnorWood.Genus.BaseChange.matrix_linear_mem_lem_2406 ρ y.2

theorem matrix_linear_prop_lem_924 {R : Type} [CommRing R] {g : ℕ} (C : CoreArithmeticNs2430 R g)
    (hC : C.CoreArithmeticModelNs) [Algebra.FormallySmooth R C.ring] {L : Type} [Field L] (ρ : R →+* L) :
    Algebra.FormallySmooth L (C.map ρ).ring := by
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (C.map ρ).ring := ((algebraMap L (C.map ρ).ring).comp ρ).toAlgebra
  have : IsScalarTower R L (C.map ρ).ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : C.ring →ₐ[R] (C.map ρ).ring :=
    { schemesCurvesDef_528 C ρ with
      commutes' := fun r => by
        apply Subtype.ext
        show (algebraMap R R⸨X⸩ r).map ρ = algebraMap L L⸨X⸩ (ρ r)
        rw [matrix_linear_le_lem_1900, Arithmetic2.MilnorWood.Genus.BaseChange.deriv_coeff_lt_lem_10, matrix_linear_le_lem_1900] }
  let e₀ : L ⊗[R] C.ring →ₐ[L] (C.map ρ).ring :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) φ fun _ _ => Commute.all _ _
  let matrixLinearDef_164 := Algebra.TensorProduct.basis L (MatrixLinearStruct10 hC)
  have core_arithmetic_eq_lem_15176 : ∀ i, e₀ (matrixLinearDef_164 i) = ⟨(C.map ρ).f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := fun i => by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, core_arithmetic_eq_lem_250]
    rfl
  have hli : LinearIndependent L fun i => e₀ (matrixLinearDef_164 i) := by
    have h := lin_indep_eq_lem_40 (Arithmetic2.MilnorWood.Genus.BaseChange.artin_galois_prop_lem_444 ρ hC)
    have heq : (fun i : {l : ℕ // l ∉ C.card_le_of_prime_lem_16} => e₀ (matrixLinearDef_164 i)) = matrixLinearDef_52 (C.map ρ) :=
      funext fun i => by rw [core_arithmetic_eq_lem_15176]; rfl
    rw [heq]
    exact h
  have hinj : Function.Injective e₀ := by
    have heq : e₀.toLinearMap = (Finsupp.linearCombination L fun i => e₀ (matrixLinearDef_164 i)) ∘ₗ matrixLinearDef_164.repr.toLinearMap :=
      matrixLinearDef_164.ext fun i => by simp
    have h2 : Function.Injective ((Finsupp.linearCombination L fun i => e₀ (matrixLinearDef_164 i)) ∘ₗ matrixLinearDef_164.repr.toLinearMap) :=
      (show Function.Injective (Finsupp.linearCombination L fun i => e₀ (matrixLinearDef_164 i)) from hli).comp
        matrixLinearDef_164.repr.injective
    rw [← heq] at h2
    exact h2
  have hsurj : Function.Surjective e₀ := by
    intro w
    have hle : (C.map ρ).ring ≤ e₀.range.map (C.map ρ).ring.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨φ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
        ⟨1 ⊗ₜ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, by simp [e₀]⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle w.2
    exact ⟨t, Subtype.ext ht⟩
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩)

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs132.MatrixLinearNs226
