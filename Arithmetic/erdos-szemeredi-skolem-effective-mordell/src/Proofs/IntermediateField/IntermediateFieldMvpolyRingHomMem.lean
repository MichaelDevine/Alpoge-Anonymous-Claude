module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_mem_lem_2368 {K σ : Type} [Field K] [CharZero K] {u : σ → K} {z : K}
    (hz : z ∈ Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)) :
    z ∈ Algebra.adjoin ℚ (Set.range u) := by
  have hbot : gen (Empty.elim : Empty → K) = ⊥ := by
    simp [gen, Set.range_eq_empty]
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact Algebra.subset_adjoin hy
  | algebraMap r =>
    have hr : (r : K) ∈ (⊥ : IntermediateField ℚ K) := hbot ▸ r.2
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hr
    change (r : K) ∈ _
    rw [← hq]
    exact Subalgebra.algebraMap_mem _ q
  | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
  | mul a b _ _ ha hb => exact Subalgebra.mul_mem _ ha hb

private theorem of_subalgebra_lem_24 {K : Type} [Field K] {k k' : Type} [CommRing k] [CommRing k']
    [Algebra k K] [Algebra k' K] (A : Subalgebra k K) (B : Subalgebra k' K) (hAB : ∀ z ∈ A, z ∈ B)
    {x : K} (h : IsIntegral A x) : IsIntegral B x := by
  let φ : A →+* B :=
    { toFun := fun z => ⟨z, hAB z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

private theorem coeff_sum_le_of_mvpoly_lem_16 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have ext : ∀ R : MvPolynomial σ ℤ, R.support ⊆ P.support ∪ Q.support →
      ∑ a ∈ R.support, (R.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (R.coeff a).natAbs :=
    fun R hR => Finset.sum_subset hR fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [ext _ (support_sub σ P Q), ext P Finset.subset_union_left, ext Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_sub_le (P.coeff a) (Q.coeff a)

theorem aux_lem_720 {K σ : Type} [Field K] [CharZero K] {u : σ → K}
    (h : AlgebraicIndependent (gen (Empty.elim : Empty → K)) u) : AlgebraicIndependent ℚ u :=
  h.restrictScalars (algebraMap ℚ _).injective

theorem option_lem_9 {K σ : Type} [Field K] [CharZero K] {u : σ → K} {x : K}
    (h : IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)) x) :
    ¬ AlgebraicIndependent ℚ (fun o : Option σ => o.elim x u) := by
  intro hind
  have hx : IsIntegral (Algebra.adjoin ℚ (Set.range u)) x :=
    of_subalgebra_lem_24 _ _ (fun _ hz => aux_mem_lem_2368 hz) h
  exact (AlgebraicIndependent.option_iff.mp hind).2 hx.isAlgebraic

theorem aux_lem_7350 {K σ : Type} [Field K] [CharZero K] {u : σ → K} {x : K}
    (h : IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)) x) :
    IsAlgebraic (gen u) x := by
  have hx : IsIntegral (gen u).toSubalgebra x :=
    of_subalgebra_lem_24 _ _ (fun _ hz => IntermediateField.algebra_adjoin_le_adjoin ℚ _
      (aux_mem_lem_2368 hz)) h
  exact hx.isAlgebraic

theorem aux_lem_13324 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : aux_sym_9536 1 y (y i) := by
  have aux_sym_8036 : (X none : MvPolynomial (Option τ) ℤ) ≠ X (some i) := fun h => by
    have := X_injective (σ := Option τ) (R := ℤ) h
    simp at this
  unfold aux_sym_9536 aux_sym_6190 aux_sym_388
  refine ⟨X none - X (some i), sub_ne_zero.mpr aux_sym_8036, ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · refine (coeff_sum_le_of_mvpoly_lem_16 _ _).trans ?_
    simp [support_X]
  · simp

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, aux_sym_6589⟩ := hx
  exact ⟨H, hH, (aux_lem_31905 (Option τ) (Option τ) g g' H H).1 h hb, aux_sym_6589⟩

theorem mvpoly_sum_lem_9 {ι : Type} [Fintype ι] (c : ι → ℤ) (s : ℕ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ s) :
    aux_sym_388 (s + 1 + Fintype.card ι) (∑ i, C (c i) * X i : MvPolynomial ι ℤ) := by
  have h_step_12338 :
      ∀ i ∈ (Finset.univ : Finset ι), aux_sym_388 (s + 1) (C (c i) * X i : MvPolynomial ι ℤ) := by
    intro i _
    have L := aux_lem_31905 ι ι s 1 (C (c i)) (X i)
    exact L.2.2.2.2.2.2.1 (L.2.2.2.1 (c i) (hc i)) (L.2.2.1 i)
  have := ((aux_lem_31905 ι ι (s + 1) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ h_step_12338).1
  simpa [Finset.card_univ] using this

end aux_sym_5167.AuxNs2876
