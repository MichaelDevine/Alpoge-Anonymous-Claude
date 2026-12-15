module
public import Proofs.ArtinGalois.Subspace2SkolemZerosPeriodic

@[expose] public section

namespace Arithmetic2.Roth.Subspace2
open NumberField Polynomial

theorem combinatorics_graph_eq_lem_440 : IsArtinGaloisEqPred2154 := by
  classical
  intro h_step_hyp_55496 hB hRoot hI K _ _ N M c u0 hlast hc hu hcard
  set g := (sumDef_112 (N + 1) c).map (Int.castRingHom K) with hg
  have hg0 : g ≠ 0 := by
    intro h; rw [h] at hcard; simp at hcard
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ x : K, aeval x (sumDef_112 (N + 1) c) = g.eval x := fun x =>
    (eval_map_algebraMap _ _).symm
  let S := g.roots.toFinset
  let e := S.equivFin.symm
  let α : Fin S.card → K := fun s => e s
  have hinj : Function.Injective α := Subtype.val_injective.comp e.injective
  have h_step_hyp_63444 : ∀ s, aeval (α s) (sumDef_112 (N + 1) c) = 0 := fun s => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact ((mem_roots hg0).1 (Multiset.mem_toFinset.1 (e s).2))
  have coeff_ne_zero_of_val_lem : ∀ s, α s ≠ 0 := fun s h => by
    have := h_step_hyp_63444 s
    rw [h, sumDef_112] at this
    simp only [map_sub, map_pow, aeval_X, map_sum, Fin.sum_univ_castSucc,
      Fin.rev_last, Fin.rev_castSucc, Fin.val_succ] at this
    simp at this
    exact hlast this
  have h_step_hyp_14310 := fun s => hRoot K (N + 1) M c hc _ (h_step_hyp_63444 s)
  let m : Fin S.card → ℕ := fun s => g.roots.count (α s)
  have hm : ∑ s, m s = N + 1 := by
    rw [← hcard, ← Multiset.toFinset_sum_count_eq,
      ← Finset.sum_coe_sort S (fun b => g.roots.count b)]
    exact Equiv.sum_comp e (fun b : S => g.roots.count (b : K))
  have h_step_hyp_34698 : ∀ s, m s ≤ N + 1 := fun s =>
    hm ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  obtain ⟨D, P, hD, h_step_hyp_52604, h_eq_hyp_4996, hPc, hPe⟩ := hI K (N + 1) M _ α m u0 hinj coeff_ne_zero_of_val_lem h_step_hyp_14310 hm hu
  refine ⟨_, α, D, P, hcard ▸ Multiset.toFinset_card_le _, hinj, coeff_ne_zero_of_val_lem, h_step_hyp_14310, ?_, hD, h_step_hyp_52604, ?_, hPc, ?_⟩
  · intro x hx
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at hx
    exact ⟨e.symm ⟨x, Multiset.mem_toFinset.2 ((mem_roots hg0).2 hx)⟩, by simp [α]⟩
  · intro i
    by_cases h : P i = 0
    · simp [h]
    · exact ((natDegree_lt_iff_degree_lt h).2 (h_eq_hyp_4996 i)).trans_le (h_step_hyp_34698 i)
  · have h1 : IsSumEqPred6 (N + 1) c fun k => D * (recSeq (N + 1) c u0 k : K) := by
      intro k
      simp only
      rw [(hB.1 (N + 1) c u0).2 k]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    have matrix_linear_eq_lem_5150 : ∀ k : ℕ, expPolySum α P k =
        ∑ s, ∑ j ∈ Finset.range (m s), (P s).coeff j * ((k : K) ^ j * α s ^ k) := by
      intro k
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : P s = 0
      · simp [h]
      · rw [eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h).2 (h_eq_hyp_4996 s)), Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : IsSumEqPred6 (N + 1) c (expPolySum α P) := by
      intro k
      simp only [matrix_linear_eq_lem_5150, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := h_step_hyp_55496 K (N + 1) c (α s) (m s) (coeff_ne_zero_of_val_lem s)
        (by simp only [m]; rw [count_roots]; exact pow_rootMultiplicity_dvd _ _) j
        (Finset.mem_range.1 hj) k
      simp only at this
      rw [this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have := hB.2 K (N + 1) c _ _ h1 h2 (fun k hk => by
      have := (hB.1 (N + 1) c u0).1 ⟨k, hk⟩
      simp only at this
      simp only [this]
      exact hPe ⟨k, hk⟩)
    exact fun k => congrFun this k

end Arithmetic2.Roth.Subspace2
