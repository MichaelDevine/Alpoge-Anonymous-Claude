import Proofs.PolynomialRings.PolynomialRingsNs32MvpolyPolyPrime
import Proofs.WittSubspace.ConstantTupleGenWittSubspaceWitt

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

namespace MatrixLinearNs1820

theorem matrix_linear_mem_of_prime_lem {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → WittSubspaceNs46 p} {q : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N} (x₀ : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) (l : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)))
    (h0 : q ∈ submoduleAbsDef_22 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submoduleAbsDef_22 p dep N y w) : q ∈ submoduleAbsDef_22 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submoduleAbsDef_22 p dep N y a ⊓ submoduleAbsDef_22 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem matrix_linear_le_lem_1368 : ∀ t : CombinatoricsGraphNs618 ι κ Unit s, absDef_140 ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold absDef_140
  split <;> omega

theorem witt_subspace_prop_lem_266 [Fintype ι] [Fintype κ] (i : Fin s) (y : ArtinGaloisNs1088 p (CombinatoricsGraphNs618 ι κ Unit s) (MatrixLinearNs370.AlgClosureLoc6 p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (IsAbsLePred118 κ i) y) (-1) m
      (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := witt_subspace_mem_lem_446 (dep := absDef_140 ι κ Unit (m + 1) s) (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := m + 1) (IsAbsLePred118 κ i)
    y (.inl l : CombinatoricsGraphNs618 ι κ Unit s) (show m < absDef_140 ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := witt_subspace_mem_lem_446 (dep := absDef_140 ι κ Unit (m + 1) s) (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := m + 1) (IsAbsLePred118 κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : CombinatoricsGraphNs618 ι κ Unit s)
    (show m < absDef_140 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [WittSubspaceGenNs4.witt_subspace_mem_lem_200, WittSubspaceGenNs4.witt_subspace_mem_lem_114, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - absDef_140 ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - absDef_140 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (threeSiteGhzOrWittVar p (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl l) -
          ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit (m + 1) s)) y (.inl l)) -
        (threeSiteGhzOrWittVar p (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inr (.inr (.inl (i, l))))) -
          ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [polynomialRingsDef_1062, polynomialRingsDef_856, ArtinGaloisNs1088.map, hy]
    abel
  rw [key]
  exact WittSubspaceGenNs4.witt_subspace_prop_of_witt_lem_80 hm hc

theorem matrix_linear_prop_of_mvpoly_poly_lem_358 [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (matrixLinearDef_164 ι n s k + 1)) (l : ι) :
    mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [mvpolyPolyDef_328, ArtinGaloisNs1088.convexMeasureDef_12, IsAbsMvpolyPolyLePred4, absDef_140]

end MatrixLinearNs1820

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940 (matrix_linear_mem_lem_974 core_arithmetic_ne_zero_lem_34) in
theorem matrix_linear_exists_lem_408 : MatrixLinearNs1820 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N _ _ i C A IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_step_hyp_22448 : IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support,
        polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) := by
    rw [← WittSubspaceGenNs4.witt_subspace_eq_lem_730 (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← WittSubspaceGenNs4.witt_subspace_eq_lem_1496 (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [WittSubspaceGenNs4.witt_subspace_eq_lem_430]
  have IsPolyCoeffNatDegLePred6 : ∀ J : CombinatoricsGraphNs4 (fun _ : ι => m + 1),
      polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 := by
    intro J
    have hB := WittSubspaceGenNs4.witt_subspace_mem_lem_170 (MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (WittSubspaceGenNs4.witt_subspace_prop_lem_160 (p := p) i) (witt_subspace_mem_lem_516 J hC)
    have hH := WittSubspaceGenNs4.witt_subspace_mem_lem_164 (MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s))
      (WittSubspaceGenNs4.witt_subspace_prop_lem_488 (p := p) Finset.univ i) J 1
    rw [WittSubspaceGenNs4.witt_subspace_eq_lem_430, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940.witt_subspace_eq_lem_980] at hB
    rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940.witt_subspace_eq_lem_980] at hH
    exact matrix_linear_mem_lem_974 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (witt_subspace_mem_lem_190 hB hH)
  have hoff : ∀ J : CombinatoricsGraphNs4 (fun _ : ι => m + 1), deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N → ∀ i' : Fin s, i' < i →
      polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i')) (2 * artinGaloisDef_1422 k s * N) := by
    intro J matrix_eq_zero_lem_168 i' hi'
    have hB := WittSubspaceGenNs4.witt_subspace_mem_lem_170 (MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s)) le_rfl
      (WittSubspaceGenNs4.witt_subspace_prop_lem_632 (p := p) hi') (witt_subspace_mem_lem_516 J hC)
    have hH := WittSubspaceGenNs4.witt_subspace_mem_lem_164 (MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s))
      (WittSubspaceGenNs4.witt_subspace_prop_lem_488 (p := p) (IsAbsLePred118 κ i') i) J 1
    rw [WittSubspaceGenNs4.witt_subspace_eq_lem_430] at hB
    exact matrix_linear_mem_lem_974 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact matrix_eq_zero_lem_168) (witt_subspace_mem_lem_190 hB hH)
  refine ⟨(core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter (fun J => deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
    fun J matrix_eq_zero_lem_168 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 matrix_eq_zero_lem_168).2
    exact ⟨hJ', IsPolyCoeffNatDegLePred6 J, hoff J hJ'⟩
  ·
    have hsplit : IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => ¬ deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A := by
      rw [h_step_hyp_22448, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support (fun J => deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have h_prod_mem_hyp_44 : ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => ¬ deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleDef_258 p (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
      Submodule.sum_mem _ fun J _ => supp_iff_lem_40.2 fun a ha => (supp_iff_lem_50.1 (witt_subspace_mem_lem_190 (IsPolyCoeffNatDegLePred6 J) hA) a ha).trans_lt hN
    have matrix_linear_exists_lem_288 : ∀ g : ι → Fin (matrixLinearDef_164 ι (m + 1) s k + 1),
        ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => ¬ deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleDef_36 (absDef_140 ι κ Unit (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyDef_328 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (2 * artinGaloisDef_1422 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J matrix_eq_zero_lem_168 => ?_
      have hJ' : 2 * artinGaloisDef_1422 k s * N < deg_ne_lem p 1 J := not_le.1 (Finset.mem_filter.1 matrix_eq_zero_lem_168).2
      have hI := WittSubspaceGenNs4.witt_subspace_mem_lem_46 (MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s))
        (MatrixLinearNs1820.witt_subspace_prop_lem_266 (p := p) i _ (MatrixLinearNs1820.matrix_linear_prop_of_mvpoly_poly_lem_358 (m + 1) z ρ pl i g)) hJ'
      have := witt_subspace_mem_lem_166 (core_arithmetic_ne_zero_lem_34 _) hI (polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_prod_mem_hyp_44, ?_⟩
    unfold polynomialRingsDef_1168
    refine MatrixLinearNs1820.matrix_linear_mem_of_prime_lem _ _ (matrix_linear_exists_lem_288 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact matrix_linear_exists_lem_288 g

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
