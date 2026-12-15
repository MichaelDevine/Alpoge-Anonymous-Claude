import Proofs.PolynomialRings.SmoothHypersurfacesSuppAbsLe
import Proofs.PolynomialRings.PolynomialRingsNs138TensorLiouville2
set_option autoImplicit false

open MvPolynomial
namespace SmoothHypersurfaces
open PolynomialRingsNs138
theorem PolynomialRingsNs138.mvpoly_poly_eq_lem (el : IsPolynomialRingsEqPred1062) (artin_galois_le_lem_2234 : IsMvpolyPolyEqPred100) (gi : IsMvpolyPolyCoeffIffPred12) (polynomial_rings_eq_lem_2330 : IsMvpolyPolyExistsPred90) (sl : IsMvpolyPolyMatrixExistsPred160) {n d : ℕ} {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [IsAlgClosed L]
    [Algebra k L] (j : K →+* L) {F : MvPolynomial (Fin n) L} (d3 : 3 ≤ d) (hF : F.IsHomogeneous d) {O : ValuationSubring L} (o : Over k O) {F' : MvPolynomial (Fin n) K} {g' : GL (Fin n) L}
    (tac_step_4 : ArtinGaloisNs3078 (O.comap j) F') (e : map j F' = subst g'.val F) : ∃ (g : GL (Fin n) L) (B : Set L), (∃ I, IsMvpolyPolyPropPred k ⊤ F g I) ∧ B.Finite ∧ B ⊆ O ∧
      ∀ O' : ValuationSubring L, Over k O' → B ⊆ O' → ArtinGaloisNs3078 O' (subst g.val F) ∧ ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O'.comap j).valuation (z i) = 1) ∧
        ∀ α, ∃ c : Fin q' → L, (∀ i, c i ∈ O') ∧ ∀ D : Derivation k L L, D ((subst g.val F).coeff α) = ∑ i, c i * (D (j (z i)) / j (z i)) := by
  obtain ⟨ε⟩ := el n d
  have val_iff_lem_160 : ∀ O : ValuationSubring L, Over k O → O.valuation (d : L) = 1 := fun O o => by
    rw [← map_natCast (algebraMap k L)]
    exact tensor_liouville_prop_lem_2.2 ⟨(_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 (by omega)), o _, (congrArg (· ∈ O) (map_inv₀ _ _)).mp (o _)⟩
  have h1 : (map j F').IsHomogeneous d := e ▸ (artin_galois_le_lem_2234 n L F).2.2.1 _ d hF
  obtain ⟨F₀, e₀, s₀⟩ : ArtinGaloisNs3078 O (map j F') := by
    obtain ⟨F₀, rfl, s₀⟩ := tac_step_4
    exact ⟨map ((j.comp (O.comap j).subtype).codRestrict O fun a => a.2) F₀, by rw [map_map, map_map]; rfl, ((artin_galois_le_lem_2234 n _ F₀).2.2.2.2.2.1 _ _).2.2.2.2 s₀⟩
  obtain ⟨g, I, s1, s2, witt_subspace_eq_lem_2272⟩ := polynomial_rings_eq_lem_2330 n d k L O _ d3 o h1 ⟨F₀, e₀, s₀⟩
  have h2 := (artin_galois_le_lem_2234 n L _).2.2.1 g.val d h1
  obtain ⟨g₀, eg⟩ := convexMeasureDef_662 s1
  obtain ⟨c2, l, hl⟩ := (gi n d ε L O _ h2 (val_iff_lem_160 O o)).1 ⟨subst g₀.val F₀, by rw [((artin_galois_le_lem_2234 n _ F₀).2.2.2.2.2.1 _ _).1, eg, e₀], (artin_galois_le_lem_2234 n _ F₀).2.2.2.2.1 g₀ s₀⟩
  have h_le_hyp_10430 : subst (g' * g).val F = subst g.val (map j F') := by rw [e, (artin_galois_le_lem_2234 n L F).2.1, Units.val_mul]
  obtain ⟨a0, a1, a2⟩ := tensor_liouville_prop_lem_2.1 witt_subspace_eq_lem_2272
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := tensor_liouville_prop_lem_2.1 hl
  refine ⟨g' * g, (Set.range (fun α => (map j F').coeff α) ∪ Set.range fun α => (subst g.val (map j F')).coeff α) ∪
      (Set.range (fun p : _ × _ => g.val p.1 p.2) ∪ Set.range fun p : _ × _ => (g⁻¹).val p.1 p.2) ∪ ({_, _} ∪ {_, _}),
    ⟨I, fun _ _ => ⟨trivial, trivial⟩, by rw [h_le_hyp_10430]; exact s2, by rw [h_le_hyp_10430]; exact tensor_liouville_prop_lem_2.2 ⟨a0, trivial, trivial⟩⟩,
    (((fin _).union (fin _)).union ((Set.finite_range _).union (Set.finite_range _))).union ((Set.toFinite _).union (Set.toFinite _)),
    Set.union_subset (Set.union_subset (Set.union_subset (Set.range_subset_iff.2 ((gi n d ε L O _ h1 (val_iff_lem_160 O o)).1 ⟨F₀, e₀, s₀⟩).1) (Set.range_subset_iff.2 c2))
      (Set.union_subset (Set.range_subset_iff.2 fun p => (s1 _ _).1) (Set.range_subset_iff.2 fun p => (s1 _ _).2))) (Set.union_subset (Set.pair_subset a1 a2) (Set.pair_subset mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406)),
    fun O' o' m => ?_⟩
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.pair_subset_iff] at m
  obtain ⟨⟨⟨m1, log_sum_prod_exists_lem⟩, abelian_heights_eq_lem_2914, val_fld_1812⟩, val_fld_5106, val_fld_2816⟩ := m
  rw [h_le_hyp_10430]
  obtain ⟨q, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := sum_mem_of_val_lem (k := k) (O := O') j (map j F').support (a := fun β => F'.coeff β) fun β => (congrArg (· ∈ O') (coeff_map j F' β)).mp (m1 β)
  refine ⟨(gi n d ε L O' _ h2 (val_iff_lem_160 O' o')).2 ⟨log_sum_prod_exists_lem, l, tensor_liouville_prop_lem_2.2 ⟨matrix_linear_eq_lem_4104, val_fld_2816⟩⟩, q, z, matrix_linear_mem_lem_1776, fun α => ?_⟩
  obtain ⟨c, u, w⟩ := (sl n k L O' _ g I ⟨fun a b => ⟨abelian_heights_eq_lem_2914 (a, b), val_fld_1812 (a, b)⟩, s2, tensor_liouville_prop_lem_2.2 ⟨a0, val_fld_5106⟩⟩ m1).1 α
  exact (matrix_linear_ne_zero_lem_38 c u).imp fun c' h => ⟨h.1, fun D => (w D).trans ((Finset.sum_congr rfl fun β _ => by rw [coeff_map]).trans (h.2 D))⟩

theorem polynomial_rings_eq_lem_1704 : IsPolynomialRingsEqPred1062 → IsMvpolyPolyEqPred100 → IsMvpolyPolyCoeffIffPred12 → IsMvpolyPolyExistsPred90 → IsMvpolyPolyMatrixExistsPred160 → PolynomialRingsStruct176 → IsComplexAnalyticExistsPred26 := by
  intro el artin_galois_le_lem_2234 gi polynomial_rings_eq_lem_2330 sl norm_abs_le_lem_50 n d k K _ _ _ _ F 𝒯 d3 hF f h
  have := fun O : {O : ValuationSubring (AlgebraicClosure K) // Over k O ∧ IsMvpolyPolyMvpolyExistsPred2 (O.comap (algebraMap K _)) F} =>
    PolynomialRingsNs138.mvpoly_poly_eq_lem el artin_galois_le_lem_2234 gi polynomial_rings_eq_lem_2330 sl (algebraMap K (AlgebraicClosure K)) d3 (hF.map _) O.2.1 O.2.2.choose_spec.choose_spec.1 O.2.2.choose_spec.choose_spec.2
  choose g B h1 h2 h3 h4 using this
  obtain ⟨q, e, he⟩ := SchemesCurvesNs32 f (fun T (O : ValuationSubring (AlgebraicClosure K)) =>
      Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T ⊆ O) (fun i O => B i ⊆ O) fun T m => by
    refine norm_abs_le_lem_50 _ _ (Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T) B h2 fun O u => ?_
    rw [Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff] at u
    exact ⟨⟨O, u.1, h T m _ (fun a => (congrArg (· ∈ O) (IsScalarTower.algebraMap_apply k K _ a)).mp (u.1 a)) u.2⟩, h3 _⟩
  exact ⟨q, fun j => g (e j), fun j => h1 _, fun O o ⟨T, m, u⟩ =>
    (he O T m (Set.union_subset (Set.range_subset_iff.2 o) (Set.image_subset_iff.2 u))).imp fun j b => h4 _ O o b⟩
end SmoothHypersurfaces
