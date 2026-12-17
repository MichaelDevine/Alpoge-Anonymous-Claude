import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem iff_of_ideal_lem_15 (p : Ideal (𝓞 K)) [p.IsPrime] (k : ℕ) (a : Kˣ) :
    a ∈ idealSubgroupDef K p k ↔
      ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k := by
  unfold idealSubgroupDef
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one =>
      refine ⟨1, 1, ?_, ?_, by simp, by simp⟩ <;>
        exact (Ideal.ne_top_iff_one p).1 (Ideal.IsPrime.ne_top ‹_›)
    | mul a b _ _ iha ihb =>
      obtain ⟨x, y, hx, hy, he, hm⟩ := iha
      obtain ⟨x', y', hx', hy', aux_sym_7719, hm'⟩ := ihb
      refine ⟨x * x', y * y', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hx hx',
        fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hy hy', ?_, ?_⟩
      · calc ((a * b : Kˣ) : K) * ((y * y' : 𝓞 K) : K) = ((a : K) * (y : K)) * ((b : K) * (y' : K)) := by
              push_cast; ring
          _ = ((x * x' : 𝓞 K) : K) := by rw [he, aux_sym_7719]; push_cast; ring
      · have e : x * x' - y * y' = x * (x' - y') + y' * (x - y) := by ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm') (Ideal.mul_mem_left _ _ hm)
    | inv a _ iha =>
      obtain ⟨x, y, hx, hy, he, hm⟩ := iha
      refine ⟨y, x, hy, hx, ?_, ?_⟩
      · rw [← he, Units.val_inv_eq_inv_val, ← mul_assoc, inv_mul_cancel₀ a.ne_zero, one_mul]
      · have := neg_mem hm
        rwa [neg_sub] at this
  · intro h
    exact Subgroup.subset_closure h

theorem le_of_ideal_lem_7 (p : Ideal (𝓞 K)) [p.IsPrime] {k k' : ℕ} (h : k ≤ k') :
    idealSubgroupDef K p k' ≤ idealSubgroupDef K p k := by
  unfold idealSubgroupDef
  apply Subgroup.closure_mono
  rintro a ⟨x, y, hx, hy, he, hm⟩
  exact ⟨x, y, hx, hy, he, Ideal.pow_le_pow_right h hm⟩

theorem aux_iff_lem_1741 (a : Kˣ) :
    a ∈ subgroupDef_42 K M ↔ ∀ v ∈ placeAlgHomFinsetDef K M, 0 < embedding_of_isReal v.2 (a : K) := by
  unfold subgroupDef_42
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => intro v _; simp
    | mul a b _ _ iha ihb =>
      intro v aux_sym_6589
      rw [Units.val_mul, map_mul]
      exact mul_pos (iha v aux_sym_6589) (ihb v aux_sym_6589)
    | inv a _ iha =>
      intro v aux_sym_6589
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_pos.mpr (iha v aux_sym_6589)
  · intro h
    exact Subgroup.subset_closure h

end AuxNs5869

end AuxNs3766

end AuxNs288
