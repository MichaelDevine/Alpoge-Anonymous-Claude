import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly65
import Proofs.Derivation.DerivationMvpolyMatrixIff4
set_option autoImplicit false

open MvPolynomial
namespace aux_sym_4033
open AuxNs530
theorem AuxNs530.aux_sym_62 (el : auxDef_9113) (aux_sym_6682 : derivationMvpolyMatrixDef_4) (gi : mvpolyCoeffDef_21) (aux_sym_3644 : auxDef_3702) (sl : auxDef_13762) {n d : ℕ} {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [IsAlgClosed L]
    [Algebra k L] (j : K →+* L) {F : MvPolynomial (Fin n) L} (d3 : 3 ≤ d) (hF : F.IsHomogeneous d) {O : ValuationSubring L} (o : Over k O) {F' : MvPolynomial (Fin n) K} {g' : GL (Fin n) L}
    (aux_sym_1573 : AuxNs6688 (O.comap j) F') (e : map j F' = subst g'.val F) : ∃ (g : GL (Fin n) L) (B : Set L), (∃ I, auxDef_33 k ⊤ F g I) ∧ B.Finite ∧ B ⊆ O ∧
      ∀ O' : ValuationSubring L, Over k O' → B ⊆ O' → AuxNs6688 O' (subst g.val F) ∧ ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O'.comap j).valuation (z i) = 1) ∧
        ∀ α, ∃ c : Fin q' → L, (∀ i, c i ∈ O') ∧ ∀ D : Derivation k L L, D ((subst g.val F).coeff α) = ∑ i, c i * (D (j (z i)) / j (z i)) := by
  obtain ⟨ε⟩ := el n d
  have aux_sym_3308 : ∀ O : ValuationSubring L, Over k O → O.valuation (d : L) = 1 := fun O o => by
    rw [← map_natCast (algebraMap k L)]
    exact aux_sym_303.2 ⟨(_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 (by omega)), o _, (congrArg (· ∈ O) (map_inv₀ _ _)).mp (o _)⟩
  have h1 : (map j F').IsHomogeneous d := e ▸ (aux_sym_6682 n L F).2.2.1 _ d hF
  obtain ⟨F₀, e₀, s₀⟩ : AuxNs6688 O (map j F') := by
    obtain ⟨F₀, rfl, s₀⟩ := aux_sym_1573
    exact ⟨map ((j.comp (O.comap j).subtype).codRestrict O fun a => a.2) F₀, by rw [map_map, map_map]; rfl, ((aux_sym_6682 n _ F₀).2.2.2.2.2.1 _ _).2.2.2.2 s₀⟩
  obtain ⟨g, I, s1, s2, aux_sym_7098⟩ := aux_sym_3644 n d k L O _ d3 o h1 ⟨F₀, e₀, s₀⟩
  have h2 := (aux_sym_6682 n L _).2.2.1 g.val d h1
  obtain ⟨g₀, eg⟩ := aux_sym_8265 s1
  obtain ⟨c2, l, hl⟩ := (gi n d ε L O _ h2 (aux_sym_3308 O o)).1 ⟨subst g₀.val F₀, by rw [((aux_sym_6682 n _ F₀).2.2.2.2.2.1 _ _).1, eg, e₀], (aux_sym_6682 n _ F₀).2.2.2.2.1 g₀ s₀⟩
  have h_step_37178 : subst (g' * g).val F = subst g.val (map j F') := by rw [e, (aux_sym_6682 n L F).2.1, Units.val_mul]
  obtain ⟨a0, a1, a2⟩ := aux_sym_303.1 aux_sym_7098
  obtain ⟨aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := aux_sym_303.1 hl
  refine ⟨g' * g, (Set.range (fun α => (map j F').coeff α) ∪ Set.range fun α => (subst g.val (map j F')).coeff α) ∪
      (Set.range (fun p : _ × _ => g.val p.1 p.2) ∪ Set.range fun p : _ × _ => (g⁻¹).val p.1 p.2) ∪ ({_, _} ∪ {_, _}),
    ⟨I, fun _ _ => ⟨trivial, trivial⟩, by rw [h_step_37178]; exact s2, by rw [h_step_37178]; exact aux_sym_303.2 ⟨a0, trivial, trivial⟩⟩,
    (((fin _).union (fin _)).union ((Set.finite_range _).union (Set.finite_range _))).union ((Set.toFinite _).union (Set.toFinite _)),
    Set.union_subset (Set.union_subset (Set.union_subset (Set.range_subset_iff.2 ((gi n d ε L O _ h1 (aux_sym_3308 O o)).1 ⟨F₀, e₀, s₀⟩).1) (Set.range_subset_iff.2 c2))
      (Set.union_subset (Set.range_subset_iff.2 fun p => (s1 _ _).1) (Set.range_subset_iff.2 fun p => (s1 _ _).2))) (Set.union_subset (Set.pair_subset a1 a2) (Set.pair_subset aux_sym_8407 aux_sym_6691)),
    fun O' o' m => ?_⟩
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.pair_subset_iff] at m
  obtain ⟨⟨⟨m1, aux_sym_1112⟩, aux_sym_9946, aux_sym_3185⟩, aux_sym_8362, aux_sym_4723⟩ := m
  rw [h_step_37178]
  obtain ⟨q, z, aux_sym_7014, aux_sym_619⟩ := aux_sym_3732 (k := k) (O := O') j (map j F').support (a := fun β => F'.coeff β) fun β => (congrArg (· ∈ O') (coeff_map j F' β)).mp (m1 β)
  refine ⟨(gi n d ε L O' _ h2 (aux_sym_3308 O' o')).2 ⟨aux_sym_1112, l, aux_sym_303.2 ⟨aux_sym_3389, aux_sym_4723⟩⟩, q, z, aux_sym_7014, fun α => ?_⟩
  obtain ⟨c, u, w⟩ := (sl n k L O' _ g I ⟨fun a b => ⟨aux_sym_9946 (a, b), aux_sym_3185 (a, b)⟩, s2, aux_sym_303.2 ⟨a0, aux_sym_8362⟩⟩ m1).1 α
  exact (aux_sym_619 c u).imp fun c' h => ⟨h.1, fun D => (w D).trans ((Finset.sum_congr rfl fun β _ => by rw [coeff_map]).trans (h.2 D))⟩

theorem aux_lem_8006 : auxDef_9113 → derivationMvpolyMatrixDef_4 → mvpolyCoeffDef_21 → auxDef_3702 → auxDef_13762 → finsetDef_181 → derivationAlgHomCoeffDef := by
  intro el aux_sym_6682 gi aux_sym_3644 sl aux_sym_3384 n d k K _ _ _ _ F 𝒯 d3 hF f h
  have := fun O : {O : ValuationSubring (AlgebraicClosure K) // Over k O ∧ auxDef_105 (O.comap (algebraMap K _)) F} =>
    AuxNs530.aux_sym_62 el aux_sym_6682 gi aux_sym_3644 sl (algebraMap K (AlgebraicClosure K)) d3 (hF.map _) O.2.1 O.2.2.choose_spec.choose_spec.1 O.2.2.choose_spec.choose_spec.2
  choose g B h1 h2 h3 h4 using this
  obtain ⟨q, e, he⟩ := AuxNs334 f (fun T (O : ValuationSubring (AlgebraicClosure K)) =>
      Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T ⊆ O) (fun i O => B i ⊆ O) fun T m => by
    refine aux_sym_3384 _ _ (Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T) B h2 fun O u => ?_
    rw [Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff] at u
    exact ⟨⟨O, u.1, h T m _ (fun a => (congrArg (· ∈ O) (IsScalarTower.algebraMap_apply k K _ a)).mp (u.1 a)) u.2⟩, h3 _⟩
  exact ⟨q, fun j => g (e j), fun j => h1 _, fun O o ⟨T, m, u⟩ =>
    (he O T m (Set.union_subset (Set.range_subset_iff.2 o) (Set.image_subset_iff.2 u))).imp fun j b => h4 _ O o b⟩
end aux_sym_4033
