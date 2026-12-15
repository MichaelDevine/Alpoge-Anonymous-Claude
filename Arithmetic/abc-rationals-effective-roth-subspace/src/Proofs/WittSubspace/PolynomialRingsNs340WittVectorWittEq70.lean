import Proofs.WittSubspace.PolynomialRingsNs340SuppLePred2

open scoped BigOperators Pointwise
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]

section WittVector

variable {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ}

private theorem witt_eq_lem_70 (c : ℤ) : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  | succ i ih => simpa using ih.add WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
  | pred i ih => simpa [sub_eq_add_neg] using ih.add WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem.mvpoly_poly_eq_lem_14

private theorem witt_subspace_eq_of_witt_lem_48 {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ)
    (γ : σ → ℤ) (h : ∀ v ∈ t, WittJetPolynomials.LinearRecurrenceNs54 Φ (γ v) m (f v)) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
  | insert v t core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

end WittVector

section MatrixDetSumStruct

variable (p) (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

private def IsAbsNeZeroPred6 (N : ℤ) : Set (CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n)) :=
  {a | (matrixDef_272 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = polynomialRingsDef_282 ∧ 0 < v.1.2}

private def wittSubspaceDef_92 : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) where
  F N := (restrictSupport K (IsAbsNeZeroPred6 (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    have h : (1 : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) ∈ restrictSupport K 0 := by
      rw [restrictSupport_zero]
      exact Submodule.one_le.1 le_rfl
    refine restrictSupport_mono (R := K) ?_ h
    rintro _ rfl
    simp [IsAbsNeZeroPred6, matrixDef_272]
  mul {x y f g} hf hg := by
    have hfg : f * g ∈ restrictSupport K (IsAbsNeZeroPred6 (ι := ι) (φ := φ) (s := s) p n k τ x +
        IsAbsNeZeroPred6 p n k τ y) := by
      rw [restrictSupport_add]
      exact Submodule.mul_mem_mul hf hg
    refine restrictSupport_mono (R := K) ?_ hfg
    rintro _ ⟨a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hb₂⟩, rfl⟩
    refine ⟨by simpa [matrixDef_272] using add_le_add ha₁ hb₁, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    by_cases h : a v = 0
    · exact hb₂ v (by simpa [h] using core_arithmetic_eq_lem_15176)
    · exact ha₂ v h

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem supp_iff_lem_22 {N : ℤ} {F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)} :
    F ∈ (wittSubspaceDef_92 p K n k τ).F N ↔
      ∀ a ∈ F.support, a ∈ IsAbsNeZeroPred6 (ι := ι) (φ := φ) (s := s) p n k τ N :=
  (mem_restrictSupport_iff _).trans ⟨fun h _ ha => h ha, fun h a ha => h a ha⟩

omit [Fact p.Prime] in
private theorem mono_prop_lem_28 :
    Monotone (wittSubspaceDef_92 (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy F hF
  rw [supp_iff_lem_22] at hF ⊢
  exact fun a ha => ⟨(hF a ha).1.trans hxy, (hF a ha).2⟩

omit [Fact p.Prime] in
private theorem witt_subspace_prop_lem_128 (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_92 (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (IsWittLtPred2 p K n) := by
  classical
  intro j _
  rw [IsWittLtPred2, WittVector.coeff_mk]
  split_ifs with h
  · rw [supp_iff_lem_22]
    intro a ha
    obtain rfl : a =
        Finsupp.single (⟨(polynomialRingsDef_282, j), h.2⟩ : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n)) 1 :=
      Finset.mem_singleton.1 (support_monomial_subset ha)
    refine ⟨?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · change (matrixDef_272 p n k τ (Finsupp.single _ 1) : ℤ) ≤ 1 * (p : ℤ) ^ j
      rw [matrixDef_272]
      erw [Finsupp.weight_single]
      simp [absDef_540, polynomialRingsDef_282]
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 core_arithmetic_eq_lem_15176
    exact ⟨rfl, h.1⟩
  · exact zero_mem _

theorem witt_subspace_prop_lem_812 (K : Type) [Field K] (n k : ℕ)
    (τ : ι → ℝ) (m : ℕ) {j : ℕ} (hj : j < n) :
    (wittSumDef (ι := ι) (φ := φ) (s := s) p K n m).coeff j ∈
      mvpolyPolyDef_922 p K n k τ ((n - 1) * p ^ j) ⊓
        restrictSupport K {a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n) |
          ∀ v, a v ≠ 0 → v.1.1 = polynomialRingsDef_282 ∧ 0 < v.1.2} := by
  have hb : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_92 (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) j
      (wittSumDef p K n m) := by
    refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i hi => ?_
    have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
      have := Finset.mem_range.1 hi
      omega
    exact ((witt_eq_lem_70 _).mul (((witt_subspace_prop_lem_128 j).pow i).mono mono_prop_lem_28
      (by simpa using hi'))).core_arithmetic_eq_lem_216 (zero_add _)
  have h := supp_iff_lem_22.1 (hb j le_rfl)
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff _).2 fun a ha => ?_,
    (mem_restrictSupport_iff _).2 fun a ha => (h a ha).2⟩
  exact_mod_cast (h a ha).1

end MatrixDetSumStruct

section Relation

variable (p) (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

private def wittSubspaceDef_618 (v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n)) : ℤ :=
  (absDef_540 n k τ v.1.1 * p ^ v.1.2 : ℕ)

private def wittSubspaceDef_456 : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
    (wittSubspaceDef_618 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := isWeightedHomogeneous_one _ _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem witt_subspace_mem_lem_274 {F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)}
    {N : ℕ} (h : F ∈ (wittSubspaceDef_456 p K n k τ).F N) : F ∈ submoduleDef_56 p K n k τ N :=
  (mem_restrictSupport_iff _).2 fun a ha => by
    have h' := h (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, wittSubspaceDef_618, nsmul_eq_mul] at h'
    change Finsupp.weight _ a = N
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact_mod_cast h'

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2724 (l : PolynomialRingsStruct210 ι φ s) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_456 p K n k τ) (absDef_540 n k τ l) m
      (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) K l) := by
  intro j _
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · change IsWeightedHomogeneous (wittSubspaceDef_618 p n k τ) _ _
    convert isWeightedHomogeneous_X K (wittSubspaceDef_618 p n k τ)
      (⟨(l, j), h⟩ : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n)) using 1
    simp [wittSubspaceDef_618]
  · exact zero_mem _

end Relation

theorem witt_subspace_prop_of_mvpoly_poly_lem_180 (n k : ℕ)
    (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ) {j : ℕ}
    (hj : j < n) :
    (mvpolyPolyDef_568 (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈
      submoduleDef_56 p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (ρ i) * p ^ j) := by
  classical
  refine witt_subspace_mem_lem_274 ?_
  have key : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_456 p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ)
      (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (ρ i) : ℤ) j
      (mvpolyPolyDef_568 (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [mvpolyPolyDef_568, mvpolyPolyAbsDef_20, mvpolyPolyDef_10, map_sum]
    refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
    have hwt : Finsupp.weight (mvpolyPolyDef_696 n k τ) a ≤ mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (mvpolyPolyDef_696 n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine ((witt_eq_lem_70 _).mul (witt_subspace_eq_of_witt_lem_48 _ _ _ (fun v => (absDef_540 n k τ v : ℤ))
      fun v _ => witt_subspace_eq_lem_2724 v j)).core_arithmetic_eq_lem_216 ?_
    have hw : Finsupp.weight (absDef_540 (φ := φ) (s := s) n k τ)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single polynomialRingsDef_282
          (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (ρ i) - Finsupp.weight (mvpolyPolyDef_696 n k τ) a)) =
        mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (ρ i) := by
      rw [map_add, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]),
        Finsupp.weight_single]
      change Finsupp.weight (mvpolyPolyDef_696 n k τ) a + (_ - _) • 1 = _
      rw [smul_eq_mul, mul_one]
      omega
    have hsum (S : PolynomialRingsStruct210 ι φ s →₀ ℕ) :
        ∑ v ∈ S.support, (S v : ℤ) * (absDef_540 n k τ v : ℤ) =
          (Finsupp.weight (absDef_540 n k τ) S : ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, Nat.cast_mul]
    rw [zero_add, hsum, hw]
  simpa using key j le_rfl

end ExplicitBounds.PolynomialRingsNs340
