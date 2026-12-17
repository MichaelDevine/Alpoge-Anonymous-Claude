module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Polynomial

theorem aux_lem_2772 : auxDef_13589 := by
  classical
  intro h_step_49137 hB hRoot hI K _ _ N M c u0 hlast hc hu hcard
  set g := (polySumDef_9 (N + 1) c).map (Int.castRingHom K) with hg
  have hg0 : g ≠ 0 := by
    intro h; rw [h] at hcard; simp at hcard
  have aux_sym_398 : ∀ x : K, aeval x (polySumDef_9 (N + 1) c) = g.eval x := fun x =>
    (eval_map_algebraMap _ _).symm
  let S := g.roots.toFinset
  let e := S.equivFin.symm
  let α : Fin S.card → K := fun s => e s
  have hinj : Function.Injective α := Subtype.val_injective.comp e.injective
  have h_step_56181 : ∀ s, aeval (α s) (polySumDef_9 (N + 1) c) = 0 := fun s => by
    rw [aux_sym_398]; exact ((mem_roots hg0).1 (Multiset.mem_toFinset.1 (e s).2))
  have aux_sym_8036 : ∀ s, α s ≠ 0 := fun s h => by
    have := h_step_56181 s
    rw [h, polySumDef_9] at this
    simp only [map_sub, map_pow, aeval_X, map_sum, Fin.sum_univ_castSucc,
      Fin.rev_last, Fin.rev_castSucc, Fin.val_succ] at this
    simp at this
    exact hlast this
  have h_step_12611 := fun s => hRoot K (N + 1) M c hc _ (h_step_56181 s)
  let m : Fin S.card → ℕ := fun s => g.roots.count (α s)
  have hm : ∑ s, m s = N + 1 := by
    rw [← hcard, ← Multiset.toFinset_sum_count_eq,
      ← Finset.sum_coe_sort S (fun b => g.roots.count b)]
    exact Equiv.sum_comp e (fun b : S => g.roots.count (b : K))
  have h_step_30578 : ∀ s, m s ≤ N + 1 := fun s =>
    hm ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  obtain ⟨D, P, hD, h_step_46571, h_step_28935, hPc, hPe⟩ := hI K (N + 1) M _ α m u0 hinj aux_sym_8036 h_step_12611 hm hu
  refine ⟨_, α, D, P, hcard ▸ Multiset.toFinset_card_le _, hinj, aux_sym_8036, h_step_12611, ?_, hD, h_step_46571, ?_, hPc, ?_⟩
  · intro x hx
    rw [aux_sym_398] at hx
    exact ⟨e.symm ⟨x, Multiset.mem_toFinset.2 ((mem_roots hg0).2 hx)⟩, by simp [α]⟩
  · intro i
    by_cases h : P i = 0
    · simp [h]
    · exact ((natDegree_lt_iff_degree_lt h).2 (h_step_28935 i)).trans_le (h_step_30578 i)
  · have h1 : sumDef_21 (N + 1) c fun k => D * (recSeq_2 (N + 1) c u0 k : K) := by
      intro k
      simp only
      rw [(hB.1 (N + 1) c u0).2 k]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    have aux_sym_4200 : ∀ k : ℕ, expPolySum_2 α P k =
        ∑ s, ∑ j ∈ Finset.range (m s), (P s).coeff j * ((k : K) ^ j * α s ^ k) := by
      intro k
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : P s = 0
      · simp [h]
      · rw [eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h).2 (h_step_28935 s)), Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : sumDef_21 (N + 1) c (expPolySum_2 α P) := by
      intro k
      simp only [aux_sym_4200, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := h_step_49137 K (N + 1) c (α s) (m s) (aux_sym_8036 s)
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

end aux_sym_5167.AuxNs191.AuxNs380
