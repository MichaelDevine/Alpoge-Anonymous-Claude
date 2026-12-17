import Proofs.MvPolynomial.MvpolyMatrixDet128
import Proofs.MvPolynomial.MvpolyMatrixLinearMapNeZero4

set_option autoImplicit false

open MvPolynomial aux_sym_4033

namespace aux_sym_7646

open MvpolyMatrixNs29 in
theorem aux_lem_4989 : mvpolyRingHomEvalDef_6 → sumDef_155 := by
  intro gb N A J ι κ _ _ _ _ _ G d M r hG
  classical
  obtain ⟨D, hD, hD'⟩ : ∃ D, (∀ j i, (M j i).totalDegree + r i ≤ D) ∧ ∀ i, r i ≤ D := by
    obtain ⟨a, ha⟩ := Finite.exists_le fun p : κ × ι => (M p.1 p.2).totalDegree
    obtain ⟨b, hb⟩ := Finite.exists_le r
    exact ⟨a + b, fun j i => add_le_add (ha (j, i)) (hb i), fun i => (hb i).trans (Nat.le_add_left _ _)⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin N →₀ ℕ), ∀ (L : Type) [Field L] (p : aux_sym_123 N L), p.totalDegree ≤ D → p.support ⊆ F :=
    ⟨(Finsupp.finite_of_degree_le D).toFinset, fun L _ p h α m => (Set.Finite.mem_toFinset _).2 ((le_totalDegree m).trans h)⟩
  obtain ⟨u, u0, Z, h1, h2⟩ := aux_sym_9595 (aux_sym_139 F r M G)
  obtain ⟨q, ⟨ε⟩⟩ : ∃ q, Nonempty (Fin q ≃ ι × F ⊕ κ × J × F) := ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  refine ⟨q, fun t i => ∑ α : F, C (Z (.inl (i, α)) (ε t)) * aux_sym_1403 A (r i) α, fun t => ⟨fun i => IsHomogeneous.sum _ _ _ fun α _ =>
    (aux_lem_16113 _ _).C_mul _, fun j => ?_⟩, u, u0, fun L _ φ n g hg hm => ?_⟩
  · have := h1 (ε t) j
    rw [sum_eq_of_mvpoly_lem_10 F r M G fun s => Z s (ε t), sub_eq_zero] at this
    exact this ▸ Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)
  obtain ⟨c1, -, c2⟩ := (gb N L J (aux_sym_10091 φ G)).2.1 d fun j => (hG j).map φ
  have co : ∀ f ∈ gen (aux_sym_10091 φ G), f.totalDegree ≤ D → ∃ p : J → aux_sym_123 N L, (∀ l, (p l).totalDegree ≤ D) ∧ f = ∑ l, p l * map φ (G l) := fun f m aux_sym_3724 => by
    choose p p1 p2 using fun k => c2 _ (c1 f m k) k (homogeneousComponent_isHomogeneous k f)
    refine ⟨fun l => ∑ k ∈ Finset.range (f.totalDegree + 1), p k l, fun l => totalDegree_finsetSum_le fun k m =>
      (p1 k l).1.totalDegree_le.trans ((Nat.sub_le _ _).trans ((Nat.le_of_lt_succ (Finset.mem_range.1 m)).trans aux_sym_3724)), ?_⟩
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact (sum_homogeneousComponent f).symm.trans (Finset.sum_congr rfl fun k _ => p2 k)
  choose p p1 p2 using fun j => co _ (hm j) (totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans
    ((add_le_add (Finset.sup_mono (support_map_subset φ _)) (hg i).totalDegree_le).trans (hD j i)))
  have eg : ∀ i, ∑ α : F, C ((g i).coeff α) * aux_sym_1403 L (r i) α = g i := fun i => sum_eq_lem_580 F (hg i) (hF L _ ((hg i).totalDegree_le.trans (hD' i)))
  obtain ⟨v, v1, v2⟩ : ∃ v : ι × F ⊕ κ × J × F → L, (∀ i α, v (.inl (i, α)) = (g i).coeff α) ∧ ∀ j l α, v (.inr (j, l, α)) = (p j l).coeff α :=
    ⟨Sum.elim (fun s => (g s.1).coeff s.2) fun s => (p s.1 s.2.1).coeff s.2.2, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have h3 := h2 L φ v fun j => by
    simp only [mvpoly_eq_of_ring_hom_lem_6, sum_eq_of_mvpoly_lem_10, v1, v2, eg, aux_decl_412 F (hF L _ (p1 _ _))]
    exact sub_eq_zero.2 (p2 j)
  refine ⟨fun t => v (ε t) / φ u, fun i => ?_⟩
  simp only [map_sum, map_mul, map_C, mvpoly_eq_of_ring_hom_lem_21, Finset.mul_sum]
  simp only [← mul_assoc, ← C_mul]
  rw [Finset.sum_comm, ← eg i]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_mul, ← map_sum, ε.sum_comp fun s => v s / φ u * φ (Z (.inl (i, α)) s), ← v1]
  congr 2
  rw [← mul_div_cancel_left₀ (v _) n, ← h3, Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by ring

end aux_sym_7646
