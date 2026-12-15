import Mathlib
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart2

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open Deduction.ArtinGaloisNs1706.CoreArithmeticNs1882

private theorem core_arithmetic_mem_lem_1192 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (absDef_552 : ℕ → AddSubgroup X) (h_step_hyp_59584 : ∀ r x, x ∈ absDef_552 r → σ x ∈ absDef_552 r) (r i : ℕ) (y : X)
    (hy : y ∈ absDef_552 r) : (σ ^ i) y ∈ absDef_552 r := by
  induction i generalizing y with
  | zero => rw [pow_zero]; exact hy
  | succ i ih => rw [pow_succ]; exact ih (σ y) (h_step_hyp_59584 r y hy)

private theorem witt_subspace_mem_lem_38 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X) (n : ℕ)
    (absDef_552 : ℕ → AddSubgroup X) (h_step_hyp_59584 : ∀ r x, x ∈ absDef_552 r → σ x ∈ absDef_552 r) (r : ℕ) (y : X)
    (hy : y ∈ absDef_552 r) : sumDef_608 σ n y ∈ absDef_552 r := by
  have e : sumDef_608 σ n y = ∑ i ∈ Finset.range n, (σ ^ i) y := by
    unfold sumDef_608; exact AddMonoidHom.finsetSum_apply _ _ _
  rw [e]
  exact AddSubgroup.sum_mem _ (fun i _ => core_arithmetic_mem_lem_1192 σ absDef_552 h_step_hyp_59584 r i y hy)

private theorem witt_subspace_exists_of_sum_lem {X : Type*} [AddCommGroup X] (absDef_552 : ℕ → AddSubgroup X)
    (T : AddMonoid.End X) (K : AddSubgroup X) (h_supp_finite_hyp_2 : ∀ r y, y ∈ absDef_552 r → T y ∈ absDef_552 r) (hTK : ∀ y, T y ∈ K)
    (hsep : ∀ x, (∀ r, x ∈ absDef_552 r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ absDef_552 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ absDef_552 r)
    (step : ∀ r x, x ∈ absDef_552 r → x ∈ K → ∃ y ∈ absDef_552 r, x - T y ∈ absDef_552 (r + 1))
    (htop : absDef_552 0 = ⊤) (x : X) (hx : x ∈ K) : ∃ s, T s = x := by
  classical
  let f : ℕ → X → X := fun r z =>
    if h : z ∈ absDef_552 r ∧ z ∈ K then Classical.choose (step r z h.1 h.2) else 0
  let xs : ℕ → X := fun r => Nat.rec (motive := fun _ => X) x (fun r z => z - T (f r z)) r
  let artinGaloisDef_1116 : ℕ → X := fun r => f r (xs r)
  have h_ne_zero_hyp_458 : xs 0 = x := rfl
  have h_step_hyp_28320 : ∀ r, xs (r + 1) = xs r - T (artinGaloisDef_1116 r) := fun r => rfl
  have hf : ∀ r (h : xs r ∈ absDef_552 r ∧ xs r ∈ K),
      artinGaloisDef_1116 r = Classical.choose (step r (xs r) h.1 h.2) := fun r h => dif_pos h
  have hmem : ∀ r, xs r ∈ absDef_552 r ∧ xs r ∈ K := by
    intro r
    induction r with
    | zero => exact ⟨by rw [htop]; exact AddSubgroup.mem_top _, hx⟩
    | succ r ih =>
      have hspec := Classical.choose_spec (step r (xs r) ih.1 ih.2)
      rw [h_step_hyp_28320, hf r ih]
      exact ⟨hspec.2, K.sub_mem ih.2 (hTK _)⟩
  have hy : ∀ r, artinGaloisDef_1116 r ∈ absDef_552 r := by
    intro r
    rw [hf r (hmem r)]
    exact (Classical.choose_spec (step r (xs r) (hmem r).1 (hmem r).2)).1
  have hsum : ∀ r, xs r = x - T (∑ i ∈ Finset.range r, artinGaloisDef_1116 i) := by
    intro r
    induction r with
    | zero => rw [h_ne_zero_hyp_458, Finset.sum_range_zero, map_zero, sub_zero]
    | succ r ih => rw [h_step_hyp_28320, ih, Finset.sum_range_succ, map_add]; abel
  obtain ⟨s, hs⟩ := hcomp artinGaloisDef_1116 hy
  refine ⟨s, ?_⟩
  have h0 : x - T s = 0 := by
    apply hsep
    intro r
    have e : x - T s = xs r - T (s - ∑ i ∈ Finset.range r, artinGaloisDef_1116 i) := by
      rw [hsum r, map_sub]; abel
    rw [e]
    exact (absDef_552 r).sub_mem (hmem r).1 (h_supp_finite_hyp_2 r _ (hs r))
  exact (sub_eq_zero.mp h0).symm

theorem witt_subspace_prop_of_sum_lem_2 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (n : ℕ) (hσ : σ ^ n = 1) (absDef_552 : ℕ → AddSubgroup X) (hanti : ∀ r, absDef_552 (r + 1) ≤ absDef_552 r)
    (htop : absDef_552 0 = ⊤) (h_step_hyp_59584 : ∀ r x, x ∈ absDef_552 r → σ x ∈ absDef_552 r)
    (hsep : ∀ x, (∀ r, x ∈ absDef_552 r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ absDef_552 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ absDef_552 r)
    (matrixLinearDef_936 : ∀ r x, x ∈ absDef_552 r → σ x - x ∈ absDef_552 (r + 1) → ∃ y ∈ absDef_552 r, x - sumDef_608 σ n y ∈ absDef_552 (r + 1))
    (g1 : ∀ r x, x ∈ absDef_552 r → sumDef_608 σ n x ∈ absDef_552 (r + 1) →
      ∃ y ∈ absDef_552 r, x - (y - σ y) ∈ absDef_552 (r + 1)) :
    Nat.card (CardStruct σ n) = 1 ∧ Nat.card (CoreArithmeticStruct458 σ n) = 1 := by
  have h_step_hyp_60142 : ∀ r y, y ∈ absDef_552 r → sumDef_608 σ n y ∈ absDef_552 r := witt_subspace_mem_lem_38 σ n absDef_552 h_step_hyp_59584
  constructor
  · have key : ∀ z : (1 - σ).ker, (z : X) ∈ (sumDef_608 σ n).range := by
      intro z
      obtain ⟨s, hs⟩ := witt_subspace_exists_of_sum_lem absDef_552 (sumDef_608 σ n) (1 - σ).ker h_step_hyp_60142
        (fun y => core_arithmetic_le_lem_1398 σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => matrixLinearDef_936 r w hw (by
          have h1 : w - σ w = 0 := AddMonoidHom.mem_ker.mp hwK
          have h2 : σ w - w = 0 := by rw [← neg_sub, h1, neg_zero]
          rw [h2]; exact zero_mem _)) htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : CardStruct σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : CardStruct σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (CardStruct σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : CardStruct σ n)
  · have hDf : ∀ r y, y ∈ absDef_552 r → (1 - σ) y ∈ absDef_552 r := by
      intro r y hy
      show y - σ y ∈ absDef_552 r
      exact (absDef_552 r).sub_mem hy (h_step_hyp_59584 r y hy)
    have key : ∀ z : (sumDef_608 σ n).ker, (z : X) ∈ (1 - σ).range := by
      intro z
      obtain ⟨s, hs⟩ := witt_subspace_exists_of_sum_lem absDef_552 (1 - σ) (sumDef_608 σ n).ker hDf
        (fun y => core_arithmetic_le_lem_2784 σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => g1 r w hw (by
          have h1 : sumDef_608 σ n w = 0 := AddMonoidHom.mem_ker.mp hwK
          rw [h1]; exact zero_mem _))
        htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : CoreArithmeticStruct458 σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : CoreArithmeticStruct458 σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (CoreArithmeticStruct458 σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : CoreArithmeticStruct458 σ n)

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
