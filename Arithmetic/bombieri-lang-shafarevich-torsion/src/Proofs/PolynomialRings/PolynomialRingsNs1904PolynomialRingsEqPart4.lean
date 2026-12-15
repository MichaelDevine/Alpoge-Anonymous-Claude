module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.PolynomialRings.AbelianHeightsSumMemMvpoly
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat

variable {g M : ℕ}

theorem PolynomialRingsNs1592.polynomial_rings_eq_of_mvpoly_poly_lem_330 (T : PolynomialRingsNs1592 g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    aeval (fun l => IsCardAbsSumLePred2 T (Sum.inl l)) F = algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 F) := by
  rw [PolynomialRingsNs1592.witt_subspace_eq_of_mvpoly_poly_lem_474]
  have h : (aeval (fun l => IsCardAbsSumLePred2 T (Sum.inl l)) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] CoreArithmeticStruct348 g).toRingHom =
      (coreArithmeticDef_1292 g).comp T.ρ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · have h1 := eq_intCast ((aeval (fun l => IsCardAbsSumLePred2 T (Sum.inl l)) :
        MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] CoreArithmeticStruct348 g).toRingHom.comp C) r
      have h2 := eq_intCast (((coreArithmeticDef_1292 g).comp T.ρ).comp C) r
      simp only [RingHom.comp_apply] at h1 h2
      rw [h1, h2]
    · simp [IsCardAbsSumLePred2]
      rfl
  exact RingHom.congr_fun h F

theorem PolynomialRingsNs1592.polynomial_rings_eq_lem_2284 (T : PolynomialRingsNs1592 g M) (c : CoreArithmeticNs3768 g M) :
    algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (X (Sum.inl (T.val_fld_4770.symm c)))) =
      injDef_124 g (matrixSumMatrixDef_10 M c) := by
  rw [PolynomialRingsNs1592.witt_subspace_eq_of_mvpoly_poly_lem_474, T.prop_fld_1262, Equiv.apply_symm_apply, polynomial_rings_eq_lem_6670]

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) a b H H).1 hab hb, hz⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : AlgOfSize b y 0 :=
  ⟨X none, X_ne_zero _, (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 1 b (X none) (X none)).1 hb
    ((combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 1 b (X none) (X none)).2.2.1 none), by simp⟩

open scoped Classical in
theorem mvpoly_poly_sum_exists_lem_56 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hA : IsWittSubspaceEqPred448 G) {s : ℕ} {T : PolynomialRingsNs1592 g M}
    (hs : PolynomialRingsBoundsNs2 T s) (k : Fin T.r) (r : CoreArithmeticNs3768 g M) :
    ∃ (N' : ℕ) (U : CoreArithmeticNs3768 g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ), 0 < N' ∧ N' ≤ G^[2] s ∧
      (∀ c, Bounded2 (G^[2] s) (U c)) ∧
      (N' : CoreArithmeticStruct348 g) * algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k)) =
        ∑ c, algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (U c)) *
          (if IsMatrixLinearEqPred618 c r then injDef_124 g (matrixSumMatrixDef_10 M c) else 0) := by
  classical
  obtain ⟨τ, _, y, hy, sumDef_588⟩ := hs.sized
  have hs1 : s ≤ G s := (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG s).le
  have val_fld_2938 : 1 ≤ G s := by have := CoreArithmeticNs3170.witt_subspace_le_lem_236 hG s; omega
  set w : (T.cone.θ ⊕ T.cone.η) → CoreArithmeticStruct348 g := fun l => IsCardAbsSumLePred2 T (Sum.inl l) with h_step_hyp_2108
  have h_card_hyp_100 : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
    have h := sumDef_588.2.1
    simp only [Fintype.card_sum] at h ⊢
    omega
  have h_step_hyp_8424 : card (CoreArithmeticNs3768 g M) ≤ s := by
    have h := sumDef_588.2.1
    have hc : card (CoreArithmeticNs3768 g M) = card T.cone.θ := (Fintype.card_congr T.val_fld_4770).symm
    simp only [Fintype.card_sum] at h
    omega
  have hθ : ∀ c, injDef_124 g (matrixSumMatrixDef_10 M c) = w (Sum.inl (T.val_fld_4770.symm c)) := fun c => by
    rw [← PolynomialRingsNs1592.polynomial_rings_eq_lem_2284 T c, ← PolynomialRingsNs1592.polynomial_rings_eq_of_mvpoly_poly_lem_330, aeval_X]
  have hw : (ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ y hy).ConvexMeasureNs1988 (G s) w :=
    ⟨sumDef_588.1.trans hs1, h_card_hyp_100.trans hs1, fun l => artin_galois_prop_lem_3028 hs1 (sumDef_588.2.2 (Sum.inl l))⟩
  set v : CoreArithmeticNs3768 g M × Unit → CoreArithmeticStruct348 g :=
    fun p => if IsMatrixLinearEqPred618 p.1 r then injDef_124 g (matrixSumMatrixDef_10 M p.1) else 0 with h_step_hyp_56988
  have core_arithmetic_eq_lem_15176 : (ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ y hy).ConvexMeasureNs1988 (G s) v := by
    refine ⟨sumDef_588.1.trans hs1, by rw [Fintype.card_prod, Fintype.card_unit, mul_one]; omega, fun p => ?_⟩
    rw [h_step_hyp_56988]
    dsimp only
    split_ifs
    · rw [hθ]
      exact artin_galois_prop_lem_3028 hs1 (sumDef_588.2.2 (Sum.inl _))
    · exact matrix_linear_le_lem_1434 _ val_fld_2938
  set x : Unit → CoreArithmeticStruct348 g := fun _ => algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k))
    with h_step_hyp_23350
  have hx : (ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ y hy).ConvexMeasureNs1988 (G s) x := by
    refine ⟨sumDef_588.1.trans hs1, by simp only [Fintype.card_unit]; exact val_fld_2938, fun _ => ?_⟩
    refine (hA.1.1.2.1 (ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ y hy) s (T.cone.θ ⊕ T.cone.η)).1 w _
      (fun l => sumDef_588.2.2 (Sum.inl l)) ⟨T.ch k, 1, hs.forms.2.2.1 k, ?_, by simp, ?_⟩
    · exact (combinatorics_graph_eq_lem_6106 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) s s 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · rw [map_one, one_mul, h_step_hyp_2108, PolynomialRingsNs1592.polynomial_rings_eq_of_mvpoly_poly_lem_330]
  set t₀ : CoreArithmeticNs3768 g 2 := (fun j => ⟨(r.1 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩,
    fun j => ⟨(r.2 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩) with ht₀
  have matrix_linear_mem_lem_1702 : ∀ σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M, IsCombinatoricsGraphEqPred32 σ → IsMatrixLinearEqPred618 (σ t₀) r :=
    fun σ hσ j => ⟨(hσ t₀ j).1, (hσ t₀ j).2⟩
  obtain ⟨h_ne_hyp_80, h_norm_le_hyp_6, hρ⟩ := T.prop_fld_122 k
  set R : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → CoreArithmeticStruct348 g :=
    fun σ => ∏ t ∈ Finset.univ.erase t₀, injDef_124 g (matrixSumMatrixDef_10 M (σ t)) with h_step_hyp_48382
  set h_mvpoly_poly_hyp_122 : CoreArithmeticNs3768 g M → CoreArithmeticStruct348 g :=
    fun c => ∑ σ, if σ t₀ = c then (h_ne_hyp_80 σ : CoreArithmeticStruct348 g) * R σ else 0 with h_step_hyp_58388
  have h_step_hyp_38420 : ∀ c, injDef_124 g (matrixSumMatrixDef_10 M c) ∈ matrixLinearDef_1596 w := fun c => by
    rw [hθ]
    exact Algebra.subset_adjoin (Set.mem_range_self _)
  have hmem : ∀ c, h_mvpoly_poly_hyp_122 c ∈ matrixLinearDef_1596 w := fun c => by
    refine Subalgebra.sum_mem _ fun σ _ => ?_
    split_ifs
    · exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.prod_mem _ fun t _ => h_step_hyp_38420 _)
    · exact Subalgebra.zero_mem _
  have h_step_hyp_44132 : x () = ∑ c, h_mvpoly_poly_hyp_122 c * v (c, ()) := by
    have h1 : x () = ∑ σ, (h_ne_hyp_80 σ : CoreArithmeticStruct348 g) * ∏ t, injDef_124 g (matrixSumMatrixDef_10 M (σ t)) := by
      rw [h_step_hyp_23350]
      dsimp only
      rw [PolynomialRingsNs1592.witt_subspace_eq_of_mvpoly_poly_lem_474]
      refine ((congrArg (coreArithmeticDef_1292 g) hρ).trans
        (sum_eq_lem_1370 h_ne_hyp_80 fun σ => (IsProdIffPred4 M σ).1)).trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_intCast, IsProdIffPred4]
      simp [map_prod]
    rw [h1, h_step_hyp_58388]
    dsimp only
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases h0 : h_ne_hyp_80 σ = 0
    · simp [h0]
    · rw [h_step_hyp_56988]
      dsimp only
      simp only [matrix_linear_mem_lem_1702 σ (h_norm_le_hyp_6 σ h0), ↓reduceIte]
      rw [h_step_hyp_48382]
      dsimp only
      rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ t₀)]
  obtain ⟨N', a, hpos, hle, supp_coeff_le_of_mvpoly_poly_lem_80, heq⟩ := hA.2.2.2.1 (ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ y hy) (G s)
    (T.cone.θ ⊕ T.cone.η) (CoreArithmeticNs3768 g M) Unit w v x hw core_arithmetic_eq_lem_15176 hx (by omega)
    ⟨fun c => ⟨h_mvpoly_poly_hyp_122 c, hmem c⟩, fun _ => h_step_hyp_44132⟩
  refine ⟨N', a, hpos, hle, supp_coeff_le_of_mvpoly_poly_lem_80, ?_⟩
  have h := heq ()
  rw [h_step_hyp_23350] at h
  dsimp only at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h_step_hyp_2108, PolynomialRingsNs1592.polynomial_rings_eq_of_mvpoly_poly_lem_330]

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
