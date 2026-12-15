import Proofs.PolynomialRings.Sized2MvpolyPolyPrime
import Proofs.WittSubspace.ConstantTupleGenWittSubspaceEq
import Proofs.ArtinGalois.ConstantTuplePrimeCoeffLt
import Proofs.WittSubspace.ConstantTupleGenWittSubspaceWitt

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.Sized2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

private theorem matrix_linear_mem_of_prime_lem_6 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N} (x₀ : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) (l : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)))
    (h0 : q ∈ submoduleAbsDef_12 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submoduleAbsDef_12 p dep N y w) : q ∈ submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submoduleAbsDef_12 p dep N y a ⊓ submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

private theorem log_le_lem_12 {ι κ φ : Type} {m s : ℕ} : ∀ t, absDef_140 ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold absDef_140
  split <;> omega

open WittSubspaceGenNs in
theorem matrix_linear_eq_lem_7042 : IsMvpolyPolyPrimeLePred2 := by
  intro h_step_hyp_32908 ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A complex_analytic_eq_lem_248 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (CombinatoricsGraphNs618 ι κ φ s)) l, 0 ≤ wittSubspaceDef_564 T l := fun T l => by unfold wittSubspaceDef_564; split_ifs <;> norm_num
  have absDef_164 : ∀ v l, artinGaloisDef_864 (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ absDef_140 ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (witt_subspace_le_lem_984 hn l))
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_378 p ρ B, sum_mem_lem_1864 _ _ A (fun a => artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_116 κ)) a)]
  set G := ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (integralDef_36 κ n p) (monomial B 1) with hG
  set σ := ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred10 κ n) (mvpolyPolyDef_556 (n := n) φ s p ρ) with hσ
  have IsPolyCoeffNatDegLePred6 : ∀ a ∈ G.support, deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (Bool × κ))) a = deg_ne_lem p 1 B := fun a ha => by
    have e1 : deg_ne_lem p (1 : κ → ℝ) B = deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [wittSubspaceDef_564]
    rw [e1, witt_subspace_eq_lem_3214 (p := p) (dep := IsWittSubspaceLePred10 κ n) (n := n) (fun _ => le_rfl) _ a,
      witt_subspace_eq_lem_3214 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, witt_subspace_eq_of_supp_lem_6 p B a ha]
  have h_prod_mem_hyp_44 : ∀ S : Finset (CombinatoricsGraphNs4 (IsWittSubspaceLePred10 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ submoduleDef_258 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := witt_subspace_prop_of_mvpoly_poly_lem_96 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [IsPolyCoeffNatDegLePred6 a (hS ha)] at h1
      have h2 := witt_subspace_mem_lem_190 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact supp_iff_lem_40.2 fun b hb => (supp_iff_lem_50.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_116 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      submoduleDef_36 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (y' (.inl ())))
        (wittSubspaceDef_564 (absDef_418 (ι := ι) (φ := φ) (s := s) κ)) (artinGaloisDef_1422 k s * N) := by
    refine h_step_hyp_32908 p (absDef_140 ι κ φ n s) (artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (artinGaloisDef_1422 k s * N)
      (fun l _ => absDef_164 _ l) subset_rfl ?_
    have h0 : wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [wittDef_82, artinGaloisDef_864]
    rw [h0, witt_subspace_le_lem_392]
    refine Submodule.sum_mem _ fun a ha => ?_
    have matrix_linear_eq_lem_2406 := (Finset.mem_filter.1 ha).2
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_118 (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ IsSubmoduleAbsLtPred6 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)
        (wittSubspaceDef_564 (absDef_418 (ι := ι) (φ := φ) (s := s) κ)) (artinGaloisDef_1422 k s * N) :=
      supp_iff_lem_16.2 fun b hb => matrix_linear_eq_lem_2406.trans_le (supp_iff_lem_72.1 h1 b hb)
    have h3 := witt_subspace_mem_lem_364 h2 (supp_iff_lem_72.2 fun b _ => witt_subspace_le_lem_98 (hω _) b : A ∈ IsSubmoduleAbsLePred4 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_step_hyp_31558 : ∀ g : ι → Fin (matrixLinearDef_164 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_116 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        submoduleDef_36 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (y' (.inr (.inr (i, g)))))
          (wittSubspaceDef_564 (IsAbsLePred118 (ι := ι) (φ := φ) κ i)) (2 * artinGaloisDef_1422 k s * N) := by
    intro g
    refine h_step_hyp_32908 p (absDef_140 ι κ φ n s) (artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * artinGaloisDef_1422 k s * N) (fun l _ => absDef_164 _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := Finset.mem_filter.1 ha
    have hsplit : deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (Bool × κ))) a =
        deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_116 κ)) a + deg_ne_lem p (wittSubspaceDef_564 (artinGaloisDef_162 κ)) a := by
      rw [← witt_subspace_eq_lem_2420]; congr 1; funext complexAnalyticDef_134
      rcases complexAnalyticDef_134 with ⟨b, c⟩; cases b <;> simp [wittSubspaceDef_564, wittSubspaceDef_116, artinGaloisDef_162]
    have hE : 2 * artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (artinGaloisDef_162 κ)) a := by
      have := IsPolyCoeffNatDegLePred6 a polynomial_rings_lt_lem_106; push_neg at matrix_linear_eq_lem_2406; linarith
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_312 (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ submoduleDef_36 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)
        (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (wittSubspaceDef_564 (IsAbsLePred118 (ι := ι) (φ := φ) κ i)) (2 * artinGaloisDef_1422 k s * N) :=
      Submodule.mem_comap.2 (supp_iff_lem_16.2 fun b hb => hE.trans_le (supp_iff_lem_72.1 h1 b hb))
    have h3 := witt_subspace_mem_lem_166 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold IsSuppSubsetPred2
  refine ⟨add_mem (h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)) (h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (polynomialRingsDef_1168 κ n i) ⊔ submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (absDef_304 κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold polynomialRingsDef_1168
  refine witt_subspace_mem_of_prime_lem_42 p _ N y' _ _ (h_step_hyp_31558 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_step_hyp_31558 g

section
open MatrixLinearNs1690
open Place

theorem matrix_linear_eq_lem_11390 : IsMvpolyPolyPrimeLePred16 := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ combinatoricsGraphDef_634 combinatoricsGraphDef_290 _ z ρ u p _ N y' hu hy i f gg E A complex_analytic_eq_lem_248 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have polynomial_rings_prop_of_mvpoly_poly_lem_702 : ∀ v l, artinGaloisDef_864 (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ absDef_140 ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold absDef_140; split <;> omega))
  have matrix_linear_eq_lem_1834 := (mvpoly_poly_supp_subset_lem_2 ι κ φ (m + 1) s k (fun _ => 0) u p combinatoricsGraphDef_634 (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : CombinatoricsGraphNs618 ι κ φ s → ℤ => mvpoly_poly_mem_lem_228 (p := p) (m := m) (T := IsAbsLePred118 (ι := ι) (φ := φ) κ i)
    (fun l => by simp [IsAbsLePred118]) y (u i f)
  generalize IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p (m + 1) (IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at matrix_linear_eq_lem_1834 iU ⊢
  have h0 : 0 < absDef_140 ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have h_eq_hyp_5042 := fun y => artin_galois_eq_lem_1462 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) y _ h0
  have h_eq_zero_hyp_74 := fun ω j => matrix_linear_mem_lem_1114 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at h_eq_zero_hyp_74
  generalize (X (IsPrimeCoeffLtPred _ h0) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) = π at h_eq_hyp_5042 h_eq_zero_hyp_74
  have h_step_hyp_9896 : π ∈ IsSubmoduleAbsLePred p _ _ 1 k := by
    have := WittSubspaceNs372.matrix_linear_mem_lem_370 (h_eq_zero_hyp_74 1 1)
    rw [pow_one] at this
    exact matrix_linear_le_lem_748 (by simpa using hk) this
  refine matrix_linear_mem_lem_1196.1 ?_
  have combinatoricsGraphDef_120 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [submodule_mem_lem_220, combinatoricsGraphDef_120, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_le_hyp_9772 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h_prod_mem_hyp_44 : π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDef_258 p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
    WittSubspaceNs372.witt_subspace_le_lem_714 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_step_hyp_9896 j) (abs_mem_lem_232 (Submodule.sub_mem _ matrix_linear_eq_lem_1834 h_step_hyp_9896) _)) hA) (by
      rw [Nat.cast_sub h_le_hyp_9772]
      linarith)
  by_cases hj' : (gg + artinGaloisDef_1422 k s) * N < j
  · refine Submodule.mem_sup_right (matrix_linear_mem_lem_1196.2 ⟨h_prod_mem_hyp_44, h1f p _ _ _ _ _ _ (fun l _ => polynomial_rings_prop_of_mvpoly_poly_lem_702 (.inl ()) l) subset_rfl ?_⟩)
    have e : wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (artinGaloisDef_864 (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, witt_subspace_le_lem_392, mul_assoc]
    refine WittSubspaceNs372.witt_subspace_mem_lem_300 (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 _)
      (WittSubspaceNs372.matrix_linear_le_lem_1962 (WittSubspaceNs372.matrix_linear_lt_lem_114 (h_eq_zero_hyp_74 _ j)) ?_) _
    rwa [wittSubspaceDef_564, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : CombinatoricsGraphNs618 ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDef_36 (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y)
          (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (2 * artinGaloisDef_1422 k s * N) := fun y e => by
      have h1 := WittSubspaceNs372.matrix_linear_lt_lem_114 (h_eq_zero_hyp_74 (wittSubspaceDef_564 (IsAbsLePred118 κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, wittSubspaceDef_564, if_pos (by simp [IsAbsLePred118])] at h1
      refine artin_galois_mem_lem_384 (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 _) ?_ ?_ _ _
      · rw [map_sub, h_eq_hyp_5042, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub h_le_hyp_9772]
        linarith
    have measurableDef_6 : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ IsSubmoduleIffPred42 p (absDef_140 ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (IsAbsLePred118 κ i) (2 * artinGaloisDef_1422 k s))) := fun g =>
      matrix_linear_mem_lem_1196.2 ⟨h_prod_mem_hyp_44, h1f p _ _ _ _ _ _ (fun l _ => polynomial_rings_prop_of_mvpoly_poly_lem_702 (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [artinGaloisDef_864]))⟩
    refine Submodule.mem_sup_left (matrix_linear_mem_lem_602 (measurableDef_6 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact measurableDef_6 g

end

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940 (matrix_linear_mem_lem_974 core_arithmetic_ne_zero_lem_34) in
theorem witt_subspace_exists_lem_120 : IsMvpolyPolyPrimeLePred56 := by
  intro h_step_hyp_51384 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_step_hyp_22448 : IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support,
        polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← WittSubspaceGenNs4.witt_subspace_eq_lem_730 (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← WittSubspaceGenNs4.witt_subspace_eq_lem_1496 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [WittSubspaceGenNs4.witt_subspace_eq_lem_430]
  have IsPolyCoeffNatDegLePred6 : ∀ J : CombinatoricsGraphNs4 (fun _ : ι => m + 1),
      polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 := by
    intro J
    have hB := WittSubspaceGenNs4.witt_subspace_mem_lem_170 (log_le_lem_12 (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (WittSubspaceGenNs4.witt_subspace_prop_lem_160 (p := p) i) (witt_subspace_mem_lem_516 J hC)
    have hH := WittSubspaceGenNs4.witt_subspace_mem_lem_164 (log_le_lem_12 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (WittSubspaceGenNs4.witt_subspace_prop_lem_488 (p := p) Finset.univ i) J 1
    rw [WittSubspaceGenNs4.witt_subspace_eq_lem_430, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940.witt_subspace_eq_lem_980] at hB
    rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940.witt_subspace_eq_lem_980] at hH
    exact matrix_linear_mem_lem_974 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (witt_subspace_mem_lem_190 hB hH)
  have hoff : ∀ J : CombinatoricsGraphNs4 (fun _ : ι => m + 1), deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N → ∀ i' : Fin s, i' < i →
      polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i')) (2 * artinGaloisDef_1422 k s * N) := by
    intro J matrix_eq_zero_lem_168 i' hi'
    have hB := WittSubspaceGenNs4.witt_subspace_mem_lem_170 (log_le_lem_12 (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (WittSubspaceGenNs4.witt_subspace_prop_lem_632 (p := p) hi') (witt_subspace_mem_lem_516 J hC)
    have hH := WittSubspaceGenNs4.witt_subspace_mem_lem_164 (log_le_lem_12 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (WittSubspaceGenNs4.witt_subspace_prop_lem_488 (p := p) (IsAbsLePred118 κ i') i) J 1
    rw [WittSubspaceGenNs4.witt_subspace_eq_lem_430] at hB
    exact matrix_linear_mem_lem_974 (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact matrix_eq_zero_lem_168)
      (witt_subspace_mem_lem_190 hB hH)
  refine ⟨(core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter (fun J => deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
    fun J matrix_eq_zero_lem_168 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 matrix_eq_zero_lem_168).2
    exact ⟨hJ', IsPolyCoeffNatDegLePred6 J, hoff J hJ'⟩
  ·
    have hsplit : IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => ¬ deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [h_step_hyp_22448, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support (fun J => deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have h_prod_mem_hyp_44 : ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => ¬ deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleDef_258 p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
      Submodule.sum_mem _ fun J _ => supp_iff_lem_40.2 fun a ha => (supp_iff_lem_50.1 (witt_subspace_mem_lem_190 (IsPolyCoeffNatDegLePred6 J) hA) a ha).trans_lt hN
    have matrix_linear_exists_lem_288 : ∀ g : ι → Fin (matrixLinearDef_164 ι (m + 1) s k + 1),
        ∑ J ∈ (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) C).support.filter
            (fun J => ¬ deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N),
          polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => m + 1) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleDef_36 (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p _ (y' (.inr (.inr (i, g))))) (wittSubspaceDef_564 (IsAbsLePred118 κ i))
          (2 * artinGaloisDef_1422 k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : artinGaloisDef_864 (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            artinGaloisDef_864 (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [artinGaloisDef_864]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J matrix_eq_zero_lem_168 => ?_
      have hJ' : 2 * artinGaloisDef_1422 k s * N < deg_ne_lem p 1 J := not_le.1 (Finset.mem_filter.1 matrix_eq_zero_lem_168).2
      have hI := WittSubspaceGenNs4.witt_subspace_mem_lem_46 (log_le_lem_12 (ι := ι) (κ := κ) (φ := φ) (s := s))
        (WittSubspaceGenNs4.witt_subspace_prop_lem_266 (p := p) i _ hy) hJ'
      have := witt_subspace_mem_lem_166 (core_arithmetic_ne_zero_lem_34 _) hI (polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_prod_mem_hyp_44, ?_⟩
    unfold polynomialRingsDef_1168
    refine matrix_linear_mem_of_prime_lem_6 _ _ (matrix_linear_exists_lem_288 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact matrix_linear_exists_lem_288 g

end Arithmetic2.ConstantTuple.Sized2
