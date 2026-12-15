import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.PolynomialRings.PolynomialRingsNs138TensorLiouville2
set_option autoImplicit false

open MvPolynomial
namespace ProjectiveVarieties
open SmoothHypersurfaces (Over)
open SmoothHypersurfaces.PolynomialRingsNs138
theorem ArtinGaloisNs96.mvpoly_poly_eq_lem (el : IsPolynomialRingsEqPred1062) (artin_galois_le_lem_2234 : IsCoeffEqPred10) (gi : IsComplexAnalyticMemPred10) (polynomial_rings_eq_lem_2330 : IsMvpolyPolyExistsPred90) (sl : IsMvpolyPolyMatrixExistsPred160) {s n c₀ d : ℕ} {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [IsAlgClosed L]
    [Algebra k L] (j : K →+* L) {F : PolynomialRingsNs1434 s n L} (hF : IsSuppSubsetPred d F) {O : ValuationSubring L} (o : Over k O) {F' : PolynomialRingsNs1434 s n K} {g' : GL (Fin n) L}
    (tac_step_4 : ArtinGaloisNs3078 c₀ d (O.comap j) F') (e : map j F' = matrixSumMatrixDef_20 g'.val F) : ∃ (g : GL (Fin n) L) (B : Set L), (∃ I, IsMvpolyPolyPropPred k ⊤ F g I) ∧ B.Finite ∧ B ⊆ O ∧
      ∀ O' : ValuationSubring L, Over k O' → B ⊆ O' → ArtinGaloisNs3078 c₀ d O' (matrixSumMatrixDef_20 g.val F) ∧ ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O'.comap j).valuation (z i) = 1) ∧
        ∀ α, ∃ c : Fin q' → L, (∀ i, c i ∈ O') ∧ ∀ D : Derivation k L L, D ((matrixSumMatrixDef_20 g.val F).coeff α) = ∑ i, c i * (D (j (z i)) / j (z i)) := by
  obtain ⟨ε⟩ := el s n c₀ d
  have h1 : IsSuppSubsetPred d (map j F') := e ▸ ((artin_galois_le_lem_2234 s n L F).2.2.2.1 d hF).1 _
  have g1 : ArtinGaloisNs3078 c₀ d O (map j F') := by
    obtain ⟨u, l, v⟩ := (ε.good K _ F' ((support_map_of_injective F' j.injective).ge.trans h1)).1 tac_step_4
    obtain ⟨v0, v1, v2⟩ := tensor_liouville_prop_lem_2.1 v
    refine (ε.good L O _ h1).2 ⟨fun α => (congrArg (· ∈ O) (coeff_map j F' α)).mpr (u α), l, ?_⟩
    rw [((artin_galois_le_lem_2234 s n K F').2.2.2.2.2.1 L j).2.2.2.1]
    exact tensor_liouville_prop_lem_2.2 ⟨(_root_.map_ne_zero j).2 v0, v1, (congrArg (· ∈ O) (map_inv₀ j _)).mp v2⟩
  obtain ⟨g, I, s1, s2, witt_subspace_eq_lem_2272⟩ := polynomial_rings_eq_lem_2330 s n c₀ d k L O _ o g1
  have h2 := ((artin_galois_le_lem_2234 s n L _).2.2.2.1 d h1).1 g.val
  obtain ⟨c2, l, hl⟩ := (ε.good L O _ h2).1 (gi s n c₀ d L O _ g h1 s1 g1)
  have h_le_hyp_10430 : matrixSumMatrixDef_20 (g' * g).val F = matrixSumMatrixDef_20 g.val (map j F') := by rw [e, (artin_galois_le_lem_2234 s n L F).2.1, Units.val_mul]
  obtain ⟨a0, a1, a2⟩ := tensor_liouville_prop_lem_2.1 witt_subspace_eq_lem_2272
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := tensor_liouville_prop_lem_2.1 hl
  refine ⟨g' * g, (Set.range (fun α => (map j F').coeff α) ∪ Set.range fun α => (matrixSumMatrixDef_20 g.val (map j F')).coeff α) ∪
      (Set.range (fun p : _ × _ => g.val p.1 p.2) ∪ Set.range fun p : _ × _ => (g⁻¹).val p.1 p.2) ∪ ({_, _} ∪ {_, _}),
    ⟨I, fun _ _ => ⟨trivial, trivial⟩, by rw [h_le_hyp_10430]; exact s2, by rw [h_le_hyp_10430]; exact tensor_liouville_prop_lem_2.2 ⟨a0, trivial, trivial⟩⟩,
    (((fin _).union (fin _)).union ((Set.finite_range _).union (Set.finite_range _))).union ((Set.toFinite _).union (Set.toFinite _)),
    Set.union_subset (Set.union_subset (Set.union_subset (Set.range_subset_iff.2 ((ε.good L O _ h1).1 g1).1) (Set.range_subset_iff.2 c2))
      (Set.union_subset (Set.range_subset_iff.2 fun p => (s1 _ _).1) (Set.range_subset_iff.2 fun p => (s1 _ _).2))) (Set.union_subset (Set.pair_subset a1 a2) (Set.pair_subset mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406)),
    fun O' _ m => ?_⟩
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.pair_subset_iff] at m
  obtain ⟨⟨⟨m1, log_sum_prod_exists_lem⟩, abelian_heights_eq_lem_2914, val_fld_1812⟩, val_fld_5106, val_fld_2816⟩ := m
  rw [h_le_hyp_10430]
  obtain ⟨q, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := sum_mem_of_val_lem (k := k) (O := O') j (map j F').support (a := fun β => F'.coeff β) fun β => (congrArg (· ∈ O') (coeff_map j F' β)).mp (m1 β)
  refine ⟨(ε.good L O' _ h2).2 ⟨log_sum_prod_exists_lem, l, tensor_liouville_prop_lem_2.2 ⟨matrix_linear_eq_lem_4104, val_fld_2816⟩⟩, q, z, matrix_linear_mem_lem_1776, fun α => ?_⟩
  obtain ⟨c, u, w⟩ := (sl s n k L O' _ g I ⟨fun a b => ⟨abelian_heights_eq_lem_2914 (a, b), val_fld_1812 (a, b)⟩, s2, tensor_liouville_prop_lem_2.2 ⟨a0, val_fld_5106⟩⟩ m1).1 α
  exact (matrix_linear_ne_zero_lem_38 c u).imp fun c' h => ⟨h.1, fun D => (w D).trans ((Finset.sum_congr rfl fun β _ => by rw [coeff_map]).trans (h.2 D))⟩

theorem polynomial_rings_eq_lem_1704 : CoreArithmeticStruct302 → IsPolynomialRingsEqPred1062 → IsComplexAnalyticMemPred10 → IsMvpolyPolyExistsPred90 → IsMvpolyPolyMatrixExistsPred160 → SmoothHypersurfaces.PolynomialRingsStruct176 → IsComplexAnalyticExistsPred26 := by
  intro coreArithmeticDef_352 el gi polynomial_rings_eq_lem_2330 sl norm_abs_le_lem_50 s n c₀ d k K _ _ _ _ F 𝒯 hF f h
  have := fun O : {O : ValuationSubring (AlgebraicClosure K) // Over k O ∧ IsMvpolyPolyMvpolyExistsPred2 c₀ d (O.comap (algebraMap K _)) F} =>
    ArtinGaloisNs96.mvpoly_poly_eq_lem el coreArithmeticDef_352.matrixSumMatrixDef_20 gi polynomial_rings_eq_lem_2330 sl (algebraMap K (AlgebraicClosure K)) (((coreArithmeticDef_352.matrixSumMatrixDef_20 s n K F).2.2.2.2.2.1 _ _).2.2.2.2 d hF) O.2.1 O.2.2.choose_spec.choose_spec.1 O.2.2.choose_spec.choose_spec.2
  choose g B h1 h2 h3 h4 using this
  obtain ⟨q, e, he⟩ := SchemesCurvesNs32 f (fun T (O : ValuationSubring (AlgebraicClosure K)) =>
      Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T ⊆ O) (fun i O => B i ⊆ O) fun T m => by
    refine norm_abs_le_lem_50 _ _ (Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T) B h2 fun O u => ?_
    rw [Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff] at u
    exact ⟨⟨O, u.1, h T m _ (fun a => (congrArg (· ∈ O) (IsScalarTower.algebraMap_apply k K _ a)).mp (u.1 a)) u.2⟩, h3 _⟩
  exact ⟨q, fun j => g (e j), fun j => h1 _, fun O o ⟨T, m, u⟩ =>
    (he O T m (Set.union_subset (Set.range_subset_iff.2 o) (Set.image_subset_iff.2 u))).imp fun j b => h4 _ O o b⟩
end ProjectiveVarieties
