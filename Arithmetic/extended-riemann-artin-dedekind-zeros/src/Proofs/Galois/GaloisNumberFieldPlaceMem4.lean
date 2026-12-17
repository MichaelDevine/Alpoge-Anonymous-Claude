import Mathlib
import Proofs.Galois.GaloisNumberFieldPlaceEq14
import Proofs.Galois.GaloisNumberFieldPlaceLe10

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private lemma aux_mem_lem_1220 (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ aux_sym_5846 K M v α i → y ∈ aux_sym_5846 K M v α j →
      x * y ∈ aux_sym_5846 K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ aux_sym_5846 K M v α j) :
    ∀ n : ℕ, (-x) ^ (n + 1) ∈ aux_sym_5846 K M v α (j + n) := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have h1 := hmul _ _ _ _ ih ((aux_sym_5846 K M v α j).neg_mem hx)
    rw [pow_succ]
    refine aux_le_lem_3120 (K := K) (M := M) (v := v) α ?_ h1
    push_cast
    omega

private lemma eq_of_lin_indep_lem_3 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ aux_sym_5846 K M v α i → y ∈ aux_sym_5846 K M v α j →
      x * y ∈ aux_sym_5846 K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ aux_sym_5846 K M v α j) :
    ∃ s : (v.adicCompletion K ⊗[K] M), (1 + x) * s = 1 ∧ s - 1 ∈ aux_sym_5846 K M v α j := by
  have hp := aux_mem_lem_1220 α c hmul j hj x hx
  have hdiff : ∀ r : ℕ, (∑ i ∈ Finset.range (r + 1 + 1), (-x) ^ i) -
      (∑ i ∈ Finset.range (r + 1), (-x) ^ i) ∈ aux_sym_5846 K M v α (j + r) := by
    intro r
    rw [Finset.sum_range_succ _ (r + 1)]
    simpa using hp r
  obtain ⟨s, hs⟩ := mem_of_lin_indep_lem α hα j (fun r => ∑ i ∈ Finset.range (r + 1), (-x) ^ i) hdiff
  refine ⟨s, ?_, ?_⟩
  · have key : ∀ r : ℕ, (1 + x) * s - 1 ∈ aux_sym_5846 K M v α (j + r) := by
      intro r
      have hsr := hs r
      have h_step_54523 := mul_neg_geom_sum (-x) (r + 1)
      rw [sub_neg_eq_add] at h_step_54523
      have hsplit : (1 + x) * s - 1 =
          ((s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i) +
            x * (s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i)) + -((-x) ^ (r + 1)) := by
        have e : (1 + x) * s - 1 = (1 + x) * (s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i) +
            ((1 + x) * ∑ i ∈ Finset.range (r + 1), (-x) ^ i - 1) := by ring
        rw [e, h_step_54523]
        ring
      rw [hsplit]
      refine add_mem (add_mem hsr ?_) ((aux_sym_5846 K M v α (j + r)).neg_mem (hp r))
      have h2 := hmul _ _ _ _ hx hsr
      refine aux_le_lem_3120 (K := K) (M := M) (v := v) α ?_ h2
      omega
    have h0 : (1 + x) * s - 1 = 0 := by
      refine eq_zero_of_lin_indep_lem α hα _ ?_
      intro k
      refine aux_le_lem_3120 (K := K) (M := M) (v := v) α ?_ (key (k - j).toNat)
      omega
    exact sub_eq_zero.mp h0
  · simpa using hs 0

theorem aux_sym_5644 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ aux_sym_5846 K M v α i → y ∈ aux_sym_5846 K M v α j →
      x * y ∈ aux_sym_5846 K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (u : (v.adicCompletion K ⊗[K] M)ˣ) :
    u ∈ auxDef_13256 K M v α j ↔ (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ aux_sym_5846 K M v α j := by
  let H : Subgroup (v.adicCompletion K ⊗[K] M)ˣ :=
    { carrier := {u | (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ aux_sym_5846 K M v α j}
      mul_mem' := by
        intro a b ha hb
        change ((a : (v.adicCompletion K ⊗[K] M)) - 1) ∈ aux_sym_5846 K M v α j at ha
        change ((b : (v.adicCompletion K ⊗[K] M)) - 1) ∈ aux_sym_5846 K M v α j at hb
        change (((a * b : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          aux_sym_5846 K M v α j
        have h := hmul _ _ _ _ ha hb
        have e : (((a * b : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) =
            ((a : (v.adicCompletion K ⊗[K] M)) - 1) * ((b : (v.adicCompletion K ⊗[K] M)) - 1) +
              ((a : (v.adicCompletion K ⊗[K] M)) - 1) + ((b : (v.adicCompletion K ⊗[K] M)) - 1) := by
          rw [Units.val_mul]
          ring
        rw [e]
        refine add_mem (add_mem (aux_le_lem_3120 (K := K) (M := M) (v := v) α ?_ h) ha) hb
        omega
      one_mem' := by
        change (((1 : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          aux_sym_5846 K M v α j
        simp
      inv_mem' := by
        intro w hw
        change ((w : (v.adicCompletion K ⊗[K] M)) - 1) ∈ aux_sym_5846 K M v α j at hw
        change (((w⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          aux_sym_5846 K M v α j
        obtain ⟨s, hs, hs1⟩ := eq_of_lin_indep_lem_3 α hα c hmul j hj _ hw
        have aux_sym_10045 : (w : (v.adicCompletion K ⊗[K] M)) * s = 1 := by simpa using hs
        rw [Units.inv_eq_of_mul_eq_one_right aux_sym_10045]
        exact hs1 }
  constructor
  · intro h
    have hle : auxDef_13256 K M v α j ≤ H := (Subgroup.closure_le H).mpr (fun w hw => hw)
    exact hle h
  · intro h
    exact Subgroup.subset_closure h

theorem of_lin_indep_lem (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ aux_sym_5846 K M v α i → y ∈ aux_sym_5846 K M v α j →
      x * y ∈ aux_sym_5846 K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ aux_sym_5846 K M v α j) : IsUnit (1 + x) := by
  obtain ⟨s, hs, -⟩ := eq_of_lin_indep_lem_3 α hα c hmul j hj x hx
  exact ⟨⟨1 + x, s, hs, by rw [mul_comm]; exact hs⟩, rfl⟩

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
