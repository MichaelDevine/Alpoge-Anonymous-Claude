module
public import Proofs.WittSubspace.AbelianHeightsWittSubspace198

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

def mvpolyPolyDef_688 {η : Type} (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) :
    MvPolynomial (CoreArithmeticNs3768 g M ⊕ η) ℤ :=
  ∏ s, X (Sum.inl (σ s))

def mvpolyPolyDef_1282 {η : Type} (n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ) :
    MvPolynomial (CoreArithmeticNs3768 g M ⊕ η) ℤ :=
  ∑ σ, C (n σ) * mvpolyPolyDef_688 σ

namespace PolynomialRingsNs1208

variable (P : PolynomialRingsNs1208 g M)

private theorem matrix_card_norm_exists_lem : Fintype.card (CoreArithmeticNs3768 g 2) = 4 ^ g := by
  simp only [CoreArithmeticNs3768, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem abs_mem_lem_230 (i : P.WittSubspaceNs16) : WittSubspaceNs854 (P.mvpolyPolyIdealDef i) (P.wittSubspaceDef_824 i) := by
  rcases i with a | y
  · exact witt_subspace_prop_lem_36 (matrix_linear_eq_lem_3666 M a)
  · exact P.prop_fld_2058 y

private theorem witt_subspace_mem_lem_424 (a : CoreArithmeticNs3768 g M) : wittSubspaceDef_198 M a ∈ matrixLinearDef_674 g M :=
  Subalgebra.mem_map.2 ⟨matrixSumMatrixDef_10 M a, matrix_linear_mem_lem_1004 M a, rfl⟩

private theorem abs_mem_lem_236 (i : P.WittSubspaceNs16) : P.wittSubspaceDef_824 i ∈ matrixLinearDef_302 g M := by
  rcases i with a | y
  · exact matrix_linear_subset_lem_82 g M (witt_subspace_mem_lem_424 a)
  · exact P.prop_fld_2066 y

private theorem abs_eq_lem_1108 (i : P.WittSubspaceNs16) : IsIntegral (matrixLinearDef_674 g M) (P.wittSubspaceDef_824 i) := by
  rcases i with a | y
  · exact isIntegral_algebraMap (x := (⟨wittSubspaceDef_198 M a, witt_subspace_mem_lem_424 a⟩ : matrixLinearDef_674 g M))
  · obtain ⟨q, hq, e⟩ := P.integral y
    let φ : MvPolynomial (CoreArithmeticNs3768 g M) ℤ →+* matrixLinearDef_674 g M :=
      eval₂Hom (Int.castRingHom _) fun a => ⟨wittSubspaceDef_198 M a, witt_subspace_mem_lem_424 a⟩
    have hφ : (algebraMap (matrixLinearDef_674 g M) (WittSubspaceStruct322 g)).comp φ =
        eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M) :=
      MvPolynomial.ringHom_ext (fun r => by simp [φ]) (fun a => by simp [φ])
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact e

private theorem mvpoly_poly_exists_lem_236 (Q : MvPolynomial P.WittSubspaceNs16 ℚ) :
    ∃ (n : ℕ) (G : MvPolynomial P.WittSubspaceNs16 ℤ), 0 < n ∧ aeval P.wittSubspaceDef_824 G = n * aeval P.wittSubspaceDef_824 Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, C a.num, a.den_pos, ?_⟩
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, ← map_natCast (algebraMap ℚ (WittSubspaceStruct322 g)), ← map_mul,
      mul_comm, Rat.mul_den_eq_num, map_intCast]
  | add p q hp hq =>
    obtain ⟨n₁, G₁, h₁, e₁⟩ := hp
    obtain ⟨n₂, G₂, h₂, e₂⟩ := hq
    refine ⟨n₁ * n₂, C (n₂ : ℤ) * G₁ + C (n₁ : ℤ) * G₂, Nat.mul_pos h₁ h₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, e₁, e₂, Nat.cast_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨n, G, h, e⟩ := hp
    exact ⟨n, G * X i, h, by rw [map_mul, map_mul, e, aeval_X, aeval_X, mul_assoc]⟩

theorem witt_subspace_prop_lem_420 (n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ) :
    (mvpolyPolyDef_1282 (η := P.η) n).IsWeightedHomogeneous P.mvpolyPolyIdealDef (4 ^ g) := by
  unfold mvpolyPolyDef_1282
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => IsWeightedHomogeneous.C_mul ?_ _
  have h := IsWeightedHomogeneous.prod (w := P.mvpolyPolyIdealDef) Finset.univ
    (fun s => (X (Sum.inl (σ s)) : MvPolynomial P.WittSubspaceNs16 ℤ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℤ P.mvpolyPolyIdealDef (Sum.inl (σ s))
  rw [Finset.sum_const, Finset.card_univ, matrix_card_norm_exists_lem, smul_eq_mul, mul_one] at h
  exact h

theorem witt_subspace_prop_lem_438 (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) :
    aeval P.wittSubspaceDef_824 (mvpolyPolyDef_688 (η := P.η) σ) =
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ).1 := by
  simp [mvpolyPolyDef_688, IsProdIffPred4, wittSubspaceDef_824, wittSubspaceDef_198, map_prod]

theorem witt_subspace_prop_lem_818 (n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ) :
    aeval P.wittSubspaceDef_824 (mvpolyPolyDef_1282 (η := P.η) n) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n) := by
  simp only [mvpolyPolyDef_1282, sumDef_478, map_sum, map_mul, witt_subspace_prop_lem_438, eq_intCast, map_intCast]

theorem witt_subspace_mem_of_mvpoly_poly_lem_38 {G : MvPolynomial P.WittSubspaceNs16 ℤ} (hG : G ∈ P.mvpolyPolyIdealDef_2) (m : ℕ) :
    weightedHomogeneousComponent P.mvpolyPolyIdealDef m G ∈ P.mvpolyPolyIdealDef_2 := by
  exact RingHom.mem_ker.2 (witt_subspace_eq_zero_of_mvpoly_poly_lem_34 P.abs_mem_lem_230 (RingHom.mem_ker.1 hG) m)

theorem witt_subspace_prop_of_mvpoly_poly_lem_148 {G : MvPolynomial P.WittSubspaceNs16 ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous P.mvpolyPolyIdealDef d) : WittSubspaceNs854 d (aeval P.wittSubspaceDef_824 G) := by
  exact _root_.Arithmetic2.AbelianHeights.witt_subspace_prop_of_mvpoly_poly_lem_148 P.abs_mem_lem_230 hG

theorem mvpoly_poly_eq_of_matrix_lem_10 {F : combinatoricsGraphDef_64 g} (hF : F ∈ IsAbsMemPred30 g M) :
    ∃ (n : ℕ) (G : MvPolynomial P.WittSubspaceNs16 ℤ), 0 < n ∧
      aeval P.wittSubspaceDef_824 G = n * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F := by
  have hmem : algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F ∈ P.ring :=
    P.prop_fld_858 (Subalgebra.mem_map.2 ⟨F, hF, rfl⟩)
  rw [ring, Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  obtain ⟨n, G, hn, e⟩ := P.mvpoly_poly_exists_lem_236 Q
  exact ⟨n, G, hn, by rw [e, ← hQ]; rfl⟩

theorem mvpoly_poly_weighted_homog_exists_lem_2 {F : combinatoricsGraphDef_64 g} (hF : F ∈ IsAbsMemPred30 g M) {d : ℕ}
    (hd : WittSubspaceNs1122 d F) :
    ∃ (n : ℕ) (G : MvPolynomial P.WittSubspaceNs16 ℤ), 0 < n ∧ G.IsWeightedHomogeneous P.mvpolyPolyIdealDef d ∧
      aeval P.wittSubspaceDef_824 G = n * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F := by
  obtain ⟨n, G, hn, e⟩ := P.mvpoly_poly_eq_of_matrix_lem_10 hF
  refine ⟨n, weightedHomogeneousComponent P.mvpolyPolyIdealDef d G, hn,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  set y := algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F
  let s := insert d (Finset.range (weightedTotalDegree P.mvpolyPolyIdealDef G + 1))
  let x : ℕ → WittSubspaceStruct322 g := fun m => aeval P.wittSubspaceDef_824 (weightedHomogeneousComponent P.mvpolyPolyIdealDef m G) +
    if m = d then ((-1 : ℤ) : WittSubspaceStruct322 g) * (((n : ℤ) : WittSubspaceStruct322 g) * y) else 0
  have hx : ∀ m ∈ s, WittSubspaceNs854 m (x m) := by
    intro m _
    have hc := P.witt_subspace_prop_of_mvpoly_poly_lem_148
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := P.mvpolyPolyIdealDef) (φ := G) m)
    simp only [x]
    split_ifs with h
    · subst h
      exact hc.add (((witt_subspace_prop_lem_36 hd).witt_subspace_prop_lem n).witt_subspace_prop_lem (-1))
    · rwa [add_zero]
  have hsupp : (Function.support fun m => weightedHomogeneousComponent P.mvpolyPolyIdealDef m G) ⊆ (s : Set ℕ) := by
    intro m hm
    by_contra hms
    apply hm
    apply weightedHomogeneousComponent_eq_zero
    simp only [s, Finset.coe_insert, Finset.coe_range, Set.mem_insert_iff, Set.mem_Iio, not_or] at hms
    omega
  have hsum : ∑ m ∈ s, weightedHomogeneousComponent P.mvpolyPolyIdealDef m G = G := by
    rw [← finsum_eq_sum_of_support_subset _ hsupp, sum_weightedHomogeneousComponent]
  have hds : d ∈ s := Finset.mem_insert_self _ _
  have witt_subspace_eq_zero_lem_174 : ∑ m ∈ s, x m = 0 := by
    simp only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', ← map_sum, hsum, e, hds, ↓reduceIte]
    push_cast
    ring
  have h := WittSubspaceNs854.witt_subspace_eq_zero_of_sum_lem hx witt_subspace_eq_zero_lem_174 d hds
  simp only [x] at h
  push_cast at h
  linear_combination h

theorem mvpoly_poly_abs_mem_lem (G : MvPolynomial P.WittSubspaceNs16 ℤ) : aeval P.wittSubspaceDef_824 G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem witt_subspace_mem_of_mvpoly_poly_lem_42 (G : MvPolynomial P.WittSubspaceNs16 ℤ) :
    aeval P.wittSubspaceDef_824 G ∈ matrixLinearDef_302 g M ∧ IsIntegral (matrixLinearDef_674 g M) (aeval P.wittSubspaceDef_824 G) := by
  refine ⟨?_, ?_⟩
  · induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.abs_mem_lem_236 i)
  · suffices h : aeval P.wittSubspaceDef_824 G ∈ integralClosure (matrixLinearDef_674 g M) (WittSubspaceStruct322 g) from h
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.abs_eq_lem_1108 i)

end PolynomialRingsNs1208

end Arithmetic2.AbelianHeights
