module
public import Proofs.WittSubspace.Arithmetic2WittPrime26

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
namespace WittSubspaceGenNs6
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {σ : Type} {dep : σ → ℕ}

theorem witt_subspace_mem_lem_66 (ω : σ → ℝ) : (1 : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω 0 := by
  have h := supp_abs_exists_lem_4 (zero_mem (submoduleAbsDef_16 p dep K ω 0)) 0
  simpa using h

theorem sum_prod_mem_lem_84 {ω : σ → ℝ} {α : Type} (s : Finset α) (g : α → CoreArithmeticNs16 K dep) (e : α → ℝ)
    (h : ∀ i ∈ s, g i ∈ submoduleAbsDef_16 p dep K ω (e i)) : ∏ i ∈ s, g i ∈ submoduleAbsDef_16 p dep K ω (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_66 (p := p) (K := K) (dep := dep) ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_mem_lem_150 (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mvpoly_poly_supp_mem_lem_18 (ω : σ → ℝ) (v : ConvexMeasureNs106 dep) : (X v : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω (ω v.1.1 * val_iff_lem_160 p v) := by
  rw [supp_iff_lem_32]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), deg_ne_lem, Finsupp.weight_single, one_smul]

theorem supp_mem_lem_42 (ω : σ → ℝ) (x : K) : (C x : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω 0 := by
  rw [supp_iff_lem_32]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem, map_zero]

variable (p K dep) in
def wittSubspaceDef_878 (ω : σ → ℝ) (c : ℝ) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep) where
  F γ := (submoduleAbsDef_16 p dep K ω (c * γ)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup]
    simpa using witt_subspace_mem_lem_66 (p := p) (K := K) (dep := dep) ω
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup] at ha hb ⊢
    have h := witt_subspace_mem_lem_150 ha hb
    rw [Int.cast_add, mul_add]
    exact h

theorem witt_subspace_iff_lem_46 {ω : σ → ℝ} {c : ℝ} {γ : ℤ} {x : CoreArithmeticNs16 K dep} :
    x ∈ (wittSubspaceDef_878 p K dep ω c).F γ ↔ x ∈ submoduleAbsDef_16 p dep K ω (c * γ) := Iff.rfl
end gen

section lin
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {d n : ℕ}

abbrev primeDef_214 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (ω : ι → ℝ) (l : ι) :
    WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K (fun _ : ι × Fin d => n)) :=
  wittSubspaceDef_878 p K (fun _ : ι × Fin d => n) (fun q => ω q.1) (ω l * ((p : ℝ) / (p : ℝ) ^ n))

omit [Fact p.Prime] in
theorem convex_measure_eq_lem_3452 (ω : ι → ℝ) (l : ι) (j : ℕ) :
    ω l * ((p : ℝ) / (p : ℝ) ^ n) * (((1 * (p : ℤ) ^ j : ℤ)) : ℝ) = ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  push_cast
  rw [pow_succ]
  ring

theorem witt_subspace_eq_lem_2724 (ω : ι → ℝ) (l : ι) (a : Fin d) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (primeDef_214 p K ι d n ω l) 1 m (threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) K (l, a)) := by
  intro j _
  rw [witt_subspace_iff_lem_46]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · have hx := mvpoly_poly_supp_mem_lem_18 (p := p) (K := K) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (⟨((l, a), j), h⟩ : ConvexMeasureNs106 (fun _ : ι × Fin d => n))
    rw [convex_measure_eq_lem_3452]
    exact hx
  · exact zero_mem _

theorem witt_eq_lem_234 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : WittVector p K) :
    WittJetPolynomials.LinearRecurrenceNs54 (primeDef_214 p K ι d n ω l) 0 m (WittVector.map (C : K →+* CoreArithmeticNs16 K (fun _ : ι × Fin d => n)) c) := by
  intro j _
  rw [witt_subspace_iff_lem_46, WittVector.map_coeff]
  simpa using supp_mem_lem_42 (p := p) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (c.coeff j)

theorem witt_sum_eq_lem_6 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : Fin d → WittVector p K) :
    WittJetPolynomials.LinearRecurrenceNs54 (primeDef_214 p K ι d n ω l) 1 m
      (∑ a : Fin d, WittVector.map (C : K →+* CoreArithmeticNs16 K (fun _ : ι × Fin d => n)) (c a) *
        threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) K (l, a)) :=
  WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a _ => ((witt_eq_lem_234 ω l m (c a)).mul (witt_subspace_eq_lem_2724 ω l a m)).core_arithmetic_eq_lem_216 (zero_add 1)

theorem witt_coeff_sum_mem_lem_4 (ω : ι → ℝ) (c : Fin d → Fin d → WittVector p K) (v : ConvexMeasureNs106 (fun _ : ι × Fin d => n)) :
    (∑ a : Fin d, WittVector.map (C : K →+* CoreArithmeticNs16 K (fun _ : ι × Fin d => n)) (c v.1.1.2 a) *
        threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) K (v.1.1.1, a)).coeff v.1.2 ∈
      submoduleAbsDef_16 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) ((fun q : ι × Fin d => ω q.1) v.1.1 * val_iff_lem_160 p v) := by
  have h := witt_sum_eq_lem_6 (n := n) ω v.1.1.1 v.1.2 (c v.1.1.2) v.1.2 le_rfl
  rw [witt_subspace_iff_lem_46, convex_measure_eq_lem_3452] at h
  exact h
end lin
end WittSubspaceGenNs6

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial WittSubspaceGenNs6 in
theorem supp_sum_mem_lem_44 : IsWittPrimeMemPred := by
  intro p _ K _ ι d n c ω a
  simp only [wittPrimeDef_26, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  have e : deg_ne_lem p (fun q : ι × Fin d => ω q.1) a =
      ∑ v ∈ a.support, (a v : ℝ) * ((fun q : ι × Fin d => ω q.1) v.1.1 * val_iff_lem_160 p v) := by
    simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [e]
  exact sum_prod_mem_lem_84 _ _ _ fun v _ => supp_abs_exists_lem_4 (witt_coeff_sum_mem_lem_4 ω c v) (a v)

end Arithmetic2
