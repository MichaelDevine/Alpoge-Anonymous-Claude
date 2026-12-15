import Proofs.WittSubspace.WittSubspaceNs908SubmoduleAbsLe

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs1204

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def wittSubspaceDef_618 (v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n)) : ℤ := ((absDef_346 n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def schemesCurvesDef_280 : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K (wittSubspaceDef_618 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : CoreArithmeticNs16 K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem witt_subspace_eq_lem_1672 (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) :
    Finsupp.weight (wittSubspaceDef_618 p n k τ) a = (IsWittSubspaceLePred124 p n k τ a : ℤ) := by
  rw [IsWittSubspaceLePred124, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [wittSubspaceDef_618]

theorem witt_subspace_mem_lem_80 {F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)} {N : ℕ}
    (h : F ∈ (schemesCurvesDef_280 p K n k τ).F N) : F ∈ IsSubmoduleAbsLtPred p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [IsSubmoduleAbsLtPred, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [witt_subspace_eq_lem_1672] at h'
  exact_mod_cast h'

theorem witt_subspace_mem_lem_192 (l : PolynomialRingsStruct44 ι φ s) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (schemesCurvesDef_280 p K n k τ) (absDef_346 n k τ l) m (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K l) := by
  intro j _
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (wittSubspaceDef_618 p n k τ) (⟨(l, j), h⟩ : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n)) using 1
    simp [wittSubspaceDef_618]
  · exact zero_mem _

theorem witt_subspace_prop_lem_286 (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (ackermannBound n k τ) a ≤ E) :
    Finsupp.weight (absDef_346 (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι φ s) (E - Finsupp.weight (ackermannBound n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]), Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • ackermannBound n k τ l) + (E - Finsupp.weight (ackermannBound n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem supp_sum_mem_lem_12 (S : PolynomialRingsStruct44 ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (absDef_346 n k τ v : ℤ) = (Finsupp.weight (absDef_346 n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ}

theorem witt_eq_lem_70 (c : ℤ) : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (c : WittVector p S) := by
  refine Int.induction_on c ?_ ?_ ?_
  · rw [Int.cast_zero]; exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  · intro i ih
    rw [Int.cast_add, Int.cast_one]
    exact (ih.add WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem)
  · intro i ih
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem.mvpoly_poly_eq_lem_14

theorem witt_subspace_eq_of_witt_lem_48 {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, WittJetPolynomials.LinearRecurrenceNs54 Φ (γ v) m (f v)) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
  | insert v t core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end WittSubspaceNs1204

open WittSubspaceNs1204 in
theorem witt_subspace_eq_lem_2838 : MvpolyPolyPrimeStruct44 := by
  intro ι κ φ _ _ _ n s k τ ρ u p _ i j _
  apply witt_subspace_mem_lem_80
  have key : WittJetPolynomials.LinearRecurrenceNs54 (schemesCurvesDef_280 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ)
      (mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i) : ℤ) j (mvpolyPolyDef_494 (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [mvpolyPolyDef_494, mvpolyPolyAbsDef_80, hom]
    rw [map_sum]
    refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
    have hwt : Finsupp.weight (ackermannBound n k τ) a ≤ mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (ackermannBound n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine (witt_eq_lem_70 _ |>.mul (witt_subspace_eq_of_witt_lem_48 _ _ _ (fun v => (absDef_346 n k τ v : ℤ))
      fun v _ => witt_subspace_mem_lem_192 p _ n k τ v j)).core_arithmetic_eq_lem_216 ?_
    rw [zero_add, supp_sum_mem_lem_12, witt_subspace_prop_lem_286 (φ := φ) (s := s) n k τ _ a hwt]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end Arithmetic2.E.WittSubspaceNs908
