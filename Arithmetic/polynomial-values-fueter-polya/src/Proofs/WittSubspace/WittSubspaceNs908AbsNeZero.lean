import Proofs.WittSubspace.WittSubspaceNs908SubmoduleAbsLe

noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial WittJetPolynomials

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def IsAbsNeZeroPred50 (N : ℤ) : Set (CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) :=
  {a | (IsWittSubspaceLePred124 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = coreArithmeticDef_1746 ∧ 0 < v.1.2}

def wittSubspaceDef_394 : FilteredRingGrading (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) where
  F N := (restrictSupport K (IsAbsNeZeroPred50 (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [IsWittSubspaceLePred124], fun v core_arithmetic_eq_lem_15176 => absurd rfl core_arithmetic_eq_lem_15176⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := supp_exists_lem_20 hc
    obtain ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := ha hd
    obtain ⟨he1, matrix_linear_eq_lem_6442⟩ := hb he
    refine ⟨?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · have : IsWittSubspaceLePred124 p n k τ (d + e) = IsWittSubspaceLePred124 p n k τ d + IsWittSubspaceLePred124 p n k τ e := by
        unfold IsWittSubspaceLePred124; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add core_arithmetic_eq_lem_3242 he1
    · rw [Finsupp.add_apply] at core_arithmetic_eq_lem_15176
      by_cases h : d v = 0
      · exact matrix_linear_eq_lem_6442 v (by rw [h, zero_add] at core_arithmetic_eq_lem_15176; exact core_arithmetic_eq_lem_15176)
      · exact has_deriv_eq_lem_62 v h

variable {p K n k τ}

theorem supp_iff_lem_6 {N : ℤ} {x : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)} :
    x ∈ (wittSubspaceDef_394 p K n k τ).F N ↔ ∀ a ∈ x.support, a ∈ IsAbsNeZeroPred50 (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem mono_eq_lem_96 : Monotone (wittSubspaceDef_394 (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [supp_iff_lem_6] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem witt_subspace_prop_lem_972 (m : ℕ) (c : ℤ) :
    LinearRecurrenceNs54 (wittSubspaceDef_394 (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m (c : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n))) := by
  have e : (c : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n))) = IsAbelianHeightsLePred24 p ℤ _ (c : WittVector p ℤ) := by
    rw [WittJetPolynomials.IsAbelianHeightsLePred24, map_intCast]
  classical
  rw [e]
  refine LinearRecurrenceNs54.IsAbelianHeightsLePred24 (fun d => ?_) _
  rw [supp_iff_lem_6]
  intro a ha
  have hC : algebraMap ℤ (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [IsWittSubspaceLePred124], fun v core_arithmetic_eq_lem_15176 => absurd rfl core_arithmetic_eq_lem_15176⟩

theorem witt_coeff_eq_lem_50 (m : ℕ) : LinearRecurrenceNs54 (wittSubspaceDef_394 (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (IsWittLtPred4 p K n) := by
  classical
  intro j _
  rw [IsWittLtPred4, WittVector.coeff_mk]
  split_ifs with h
  · rw [supp_iff_lem_6]
    intro a ha
    have ha' : Finsupp.single (⟨(coreArithmeticDef_1746, j), h.2⟩ : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n)) 1 = a := by
      by_contra coeff_ne_zero_of_val_lem
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg coeff_ne_zero_of_val_lem])
    subst ha'
    refine ⟨?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · unfold IsWittSubspaceLePred124
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [absDef_346, coreArithmeticDef_1746]
    · erw [Finsupp.single_apply] at core_arithmetic_eq_lem_15176
      split_ifs at core_arithmetic_eq_lem_15176 with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl core_arithmetic_eq_lem_15176
  · exact zero_mem _

theorem witt_subspace_prop_lem_876 (m IsCoreArithmeticLePred110 : ℕ) :
    LinearRecurrenceNs54 (wittSubspaceDef_394 (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (wittSumDef_2 p K n IsCoreArithmeticLePred110) := by
  unfold wittSumDef_2
  refine LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have deriv_coeff_nat_deg_le_lem_6 := ((witt_coeff_eq_lem_50 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) m).pow i).mono
    mono_eq_lem_96 (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((witt_subspace_prop_lem_972 m _).mul deriv_coeff_nat_deg_le_lem_6).core_arithmetic_eq_lem_216 (zero_add _)

end

theorem witt_subspace_eq_lem_314 : PrimeStruct24 := by
  intro ι φ _ _ n s k τ p _ K _ IsCoreArithmeticLePred110 j hj
  have h := witt_subspace_prop_lem_876 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) j IsCoreArithmeticLePred110 j le_rfl
  rw [supp_iff_lem_6] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold IsSubmoduleAbsLePred12
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show IsWittSubspaceLePred124 p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end Arithmetic2.E.WittSubspaceNs908
