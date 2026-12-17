import Mathlib
import Proofs.Finset.FinsetCardSum87
import Proofs.Finset.FinsetEq14

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open AuxNs288.AuxNs3766.AuxNs3193

private theorem aux_mem_lem_2469 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (aux_sym_10491 : ℕ → AddSubgroup X) (h_step_52730 : ∀ r x, x ∈ aux_sym_10491 r → σ x ∈ aux_sym_10491 r) (r i : ℕ) (y : X)
    (hy : y ∈ aux_sym_10491 r) : (σ ^ i) y ∈ aux_sym_10491 r := by
  induction i generalizing y with
  | zero => rw [pow_zero]; exact hy
  | succ i ih => rw [pow_succ]; exact ih (σ y) (h_step_52730 r y hy)

private theorem aux_mem_lem_274 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X) (n : ℕ)
    (aux_sym_10491 : ℕ → AddSubgroup X) (h_step_52730 : ∀ r x, x ∈ aux_sym_10491 r → σ x ∈ aux_sym_10491 r) (r : ℕ) (y : X)
    (hy : y ∈ aux_sym_10491 r) : finsetSumDef_149 σ n y ∈ aux_sym_10491 r := by
  have e : finsetSumDef_149 σ n y = ∑ i ∈ Finset.range n, (σ ^ i) y := by
    unfold finsetSumDef_149; exact AddMonoidHom.finsetSum_apply _ _ _
  rw [e]
  exact AddSubgroup.sum_mem _ (fun i _ => aux_mem_lem_2469 σ aux_sym_10491 h_step_52730 r i y hy)

private theorem eq_of_finset_sum_lem {X : Type*} [AddCommGroup X] (aux_sym_10491 : ℕ → AddSubgroup X)
    (T : AddMonoid.End X) (K : AddSubgroup X) (h_step_16102 : ∀ r y, y ∈ aux_sym_10491 r → T y ∈ aux_sym_10491 r) (hTK : ∀ y, T y ∈ K)
    (hsep : ∀ x, (∀ r, x ∈ aux_sym_10491 r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ aux_sym_10491 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ aux_sym_10491 r)
    (step : ∀ r x, x ∈ aux_sym_10491 r → x ∈ K → ∃ y ∈ aux_sym_10491 r, x - T y ∈ aux_sym_10491 (r + 1))
    (htop : aux_sym_10491 0 = ⊤) (x : X) (hx : x ∈ K) : ∃ s, T s = x := by
  classical
  let f : ℕ → X → X := fun r z =>
    if h : z ∈ aux_sym_10491 r ∧ z ∈ K then Classical.choose (step r z h.1 h.2) else 0
  let xs : ℕ → X := fun r => Nat.rec (motive := fun _ => X) x (fun r z => z - T (f r z)) r
  let aux_sym_7479 : ℕ → X := fun r => f r (xs r)
  have h_step_13500 : xs 0 = x := rfl
  have h_step_25032 : ∀ r, xs (r + 1) = xs r - T (aux_sym_7479 r) := fun r => rfl
  have hf : ∀ r (h : xs r ∈ aux_sym_10491 r ∧ xs r ∈ K),
      aux_sym_7479 r = Classical.choose (step r (xs r) h.1 h.2) := fun r h => dif_pos h
  have hmem : ∀ r, xs r ∈ aux_sym_10491 r ∧ xs r ∈ K := by
    intro r
    induction r with
    | zero => exact ⟨by rw [htop]; exact AddSubgroup.mem_top _, hx⟩
    | succ r ih =>
      have hspec := Classical.choose_spec (step r (xs r) ih.1 ih.2)
      rw [h_step_25032, hf r ih]
      exact ⟨hspec.2, K.sub_mem ih.2 (hTK _)⟩
  have hy : ∀ r, aux_sym_7479 r ∈ aux_sym_10491 r := by
    intro r
    rw [hf r (hmem r)]
    exact (Classical.choose_spec (step r (xs r) (hmem r).1 (hmem r).2)).1
  have hsum : ∀ r, xs r = x - T (∑ i ∈ Finset.range r, aux_sym_7479 i) := by
    intro r
    induction r with
    | zero => rw [h_step_13500, Finset.sum_range_zero, map_zero, sub_zero]
    | succ r ih => rw [h_step_25032, ih, Finset.sum_range_succ, map_add]; abel
  obtain ⟨s, hs⟩ := hcomp aux_sym_7479 hy
  refine ⟨s, ?_⟩
  have h0 : x - T s = 0 := by
    apply hsep
    intro r
    have e : x - T s = xs r - T (s - ∑ i ∈ Finset.range r, aux_sym_7479 i) := by
      rw [hsum r, map_sub]; abel
    rw [e]
    exact (aux_sym_10491 r).sub_mem (hmem r).1 (h_step_16102 r _ (hs r))
  exact (sub_eq_zero.mp h0).symm

theorem card_eq_of_finset_sum_lem_2 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (n : ℕ) (hσ : σ ^ n = 1) (aux_sym_10491 : ℕ → AddSubgroup X) (hanti : ∀ r, aux_sym_10491 (r + 1) ≤ aux_sym_10491 r)
    (htop : aux_sym_10491 0 = ⊤) (h_step_52730 : ∀ r x, x ∈ aux_sym_10491 r → σ x ∈ aux_sym_10491 r)
    (hsep : ∀ x, (∀ r, x ∈ aux_sym_10491 r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ aux_sym_10491 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ aux_sym_10491 r)
    (aux_sym_6713 : ∀ r x, x ∈ aux_sym_10491 r → σ x - x ∈ aux_sym_10491 (r + 1) → ∃ y ∈ aux_sym_10491 r, x - finsetSumDef_149 σ n y ∈ aux_sym_10491 (r + 1))
    (g1 : ∀ r x, x ∈ aux_sym_10491 r → finsetSumDef_149 σ n x ∈ aux_sym_10491 (r + 1) →
      ∃ y ∈ aux_sym_10491 r, x - (y - σ y) ∈ aux_sym_10491 (r + 1)) :
    Nat.card (auxDef_6 σ n) = 1 ∧ Nat.card (auxDef_12638 σ n) = 1 := by
  have h_step_53245 : ∀ r y, y ∈ aux_sym_10491 r → finsetSumDef_149 σ n y ∈ aux_sym_10491 r := aux_mem_lem_274 σ n aux_sym_10491 h_step_52730
  constructor
  · have key : ∀ z : (1 - σ).ker, (z : X) ∈ (finsetSumDef_149 σ n).range := by
      intro z
      obtain ⟨s, hs⟩ := eq_of_finset_sum_lem aux_sym_10491 (finsetSumDef_149 σ n) (1 - σ).ker h_step_53245
        (fun y => aux_le_lem_2036 σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => aux_sym_6713 r w hw (by
          have h1 : w - σ w = 0 := AddMonoidHom.mem_ker.mp hwK
          have h2 : σ w - w = 0 := by rw [← neg_sub, h1, neg_zero]
          rw [h2]; exact zero_mem _)) htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : auxDef_6 σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : auxDef_6 σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (auxDef_6 σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : auxDef_6 σ n)
  · have hDf : ∀ r y, y ∈ aux_sym_10491 r → (1 - σ) y ∈ aux_sym_10491 r := by
      intro r y hy
      show y - σ y ∈ aux_sym_10491 r
      exact (aux_sym_10491 r).sub_mem hy (h_step_52730 r y hy)
    have key : ∀ z : (finsetSumDef_149 σ n).ker, (z : X) ∈ (1 - σ).range := by
      intro z
      obtain ⟨s, hs⟩ := eq_of_finset_sum_lem aux_sym_10491 (1 - σ) (finsetSumDef_149 σ n).ker hDf
        (fun y => aux_le_lem_4243 σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => g1 r w hw (by
          have h1 : finsetSumDef_149 σ n w = 0 := AddMonoidHom.mem_ker.mp hwK
          rw [h1]; exact zero_mem _))
        htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : auxDef_12638 σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : auxDef_12638 σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (auxDef_12638 σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : auxDef_12638 σ n)

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
