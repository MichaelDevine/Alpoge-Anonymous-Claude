import Proofs.PolynomialRings.OverWittSubspaceGen
import Proofs.WittSubspace.PolynomialRingsNs32GenWittSubspaceEq
import Proofs.MatrixLinear.PolynomialRingsNs32MatrixLinearMem

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

open Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceGenNs8 in
theorem matrix_linear_le_lem_1830 [PolynomialRingsNs10] : WittSubspaceGenNs8 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A complex_analytic_eq_lem_248 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (CombinatoricsGraphNs618 ι κ Unit s)) l, 0 ≤ wittSubspaceDef_564 T l := fun T l => by unfold wittSubspaceDef_564; split_ifs <;> norm_num
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_72 (s := s) p ρ B, sum_mem_lem_1864 _ _ A (fun a => artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_88 κ)) a)]
  set G := ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (suppDef_6 κ n p) (monomial B 1) with hG
  set σ := ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred148 κ n) (wittMvpolyPolyDef_14 (n := n) s p ρ) with hσ
  set y := mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl with hy
  have IsPolyCoeffNatDegLePred6 : ∀ a ∈ G.support, deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (Bool × κ))) a = deg_ne_lem p 1 B := fun a ha => by
    have e1 : deg_ne_lem p (1 : κ → ℝ) B = deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [wittSubspaceDef_564]
    rw [e1, supp_sum_mem_lem_48 (p := p) (dep := IsWittSubspaceLePred148 κ n) (n := n) (fun _ => le_rfl) _ a,
      supp_sum_mem_lem_48 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, witt_subspace_eq_of_supp_lem_16 p B a ha]
  have h_prod_mem_hyp_44 : ∀ S : Finset (CombinatoricsGraphNs4 (IsWittSubspaceLePred148 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ submoduleDef_258 p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := witt_subspace_prop_of_mvpoly_poly_lem_86 (s := s) p hn hk ρ hρ a
      rw [IsPolyCoeffNatDegLePred6 a (hS ha)] at h1
      have h2 := witt_subspace_mem_lem_190 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact supp_iff_lem_40.2 fun b hb => (supp_iff_lem_50.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_88 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        submoduleDef_36 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (y (.inl ()))
          (wittSubspaceDef_564 (absDef_418 (ι := ι) (φ := Unit) (s := s) κ)) (artinGaloisDef_1422 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, witt_subspace_le_lem_392]
    refine Submodule.sum_mem _ fun a ha => ?_
    have matrix_linear_eq_lem_2406 := (Finset.mem_filter.1 ha).2
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_266 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ IsSubmoduleAbsLtPred6 p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p)
        (wittSubspaceDef_564 (absDef_418 (ι := ι) (φ := Unit) (s := s) κ)) (artinGaloisDef_1422 k s * N) :=
      supp_iff_lem_16.2 fun b hb => matrix_linear_eq_lem_2406.trans_le (supp_iff_lem_72.1 h1 b hb)
    have h3 := witt_subspace_mem_lem_364 h2 (supp_iff_lem_72.2 fun b _ => witt_subspace_le_lem_98 (hω _) b : A ∈ IsSubmoduleAbsLePred4 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_step_hyp_31558 : ∀ g : ι → Fin (matrixLinearDef_164 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_88 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        submoduleDef_36 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (y (.inr (.inr (i, g))))
          (wittSubspaceDef_564 (IsAbsLePred118 (ι := ι) (φ := Unit) κ i)) (2 * artinGaloisDef_1422 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := Finset.mem_filter.1 ha
    have hsplit : deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (Bool × κ))) a =
        deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_88 κ)) a + deg_ne_lem p (wittSubspaceDef_564 (IsCoeffLtPred2 κ)) a := by
      rw [← witt_subspace_eq_lem_1478]; congr 1; funext complexAnalyticDef_134
      rcases complexAnalyticDef_134 with ⟨b, c⟩; cases b <;> simp [wittSubspaceDef_564, wittSubspaceDef_88, IsCoeffLtPred2]
    have hE : 2 * artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (IsCoeffLtPred2 κ)) a := by
      have := IsPolyCoeffNatDegLePred6 a polynomial_rings_lt_lem_106; push Not at matrix_linear_eq_lem_2406; linarith
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_34 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ submoduleDef_36 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (y (.inr (.inr (i, g))))
        (wittSubspaceDef_564 (IsAbsLePred118 (ι := ι) (φ := Unit) κ i)) (2 * artinGaloisDef_1422 k s * N) :=
      Submodule.mem_comap.2 (supp_iff_lem_16.2 fun b hb => hE.trans_le (supp_iff_lem_72.1 h1 b hb))
    have h3 := witt_subspace_mem_lem_166 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold IsMvpolyPolyPrimeExistsPred58
  refine ⟨add_mem (h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)) (h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N y (polynomialRingsDef_1168 κ n i) ⊔ submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N y (absDef_304 κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold polynomialRingsDef_1168
  refine matrix_linear_mem_of_prime_lem p _ N y _ _ (h_step_hyp_31558 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_step_hyp_31558 _

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940 (matrix_linear_mem_lem_974 core_arithmetic_ne_zero_lem_34) in
theorem matrix_linear_exists_lem_408 [PolynomialRingsNs10] : MatrixLinearNs1820 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 _ hC hA hN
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
    have hB := WittSubspaceGenNs4.witt_subspace_mem_lem_170 (PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (WittSubspaceGenNs4.witt_subspace_prop_lem_160 (p := p) i) (witt_subspace_mem_lem_516 J hC)
    have hH := WittSubspaceGenNs4.witt_subspace_mem_lem_164 (PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s))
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
    have hB := WittSubspaceGenNs4.witt_subspace_mem_lem_170 (PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s)) le_rfl
      (WittSubspaceGenNs4.witt_subspace_prop_lem_632 (p := p) hi') (witt_subspace_mem_lem_516 J hC)
    have hH := WittSubspaceGenNs4.witt_subspace_mem_lem_164 (PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s))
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
      have hI := WittSubspaceGenNs4.witt_subspace_mem_lem_46 (PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_le_lem_1368 (ι := ι) (κ := κ) (s := s))
        (PolynomialRingsNs32.MatrixLinearNs1820.witt_subspace_prop_lem_266 (p := p) i _ (PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_prop_of_mvpoly_poly_lem_358 (m + 1) z ρ pl i g)) hJ'
      have := witt_subspace_mem_lem_166 (core_arithmetic_ne_zero_lem_34 _) hI (polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_prod_mem_hyp_44, ?_⟩
    unfold polynomialRingsDef_1168
    refine PolynomialRingsNs32.MatrixLinearNs1820.matrix_linear_mem_of_prime_lem _ _ (matrix_linear_exists_lem_288 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact matrix_linear_exists_lem_288 _

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
