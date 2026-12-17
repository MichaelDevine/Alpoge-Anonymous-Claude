import Proofs.Scheme.SchemeSheafIntermediateField2

open aux_sym_5167.AuxNs5459 aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs2899

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def AuxNs4074 (ξ : Fin n → K) (J : ℕ) (w : K) : Prop :=
  AuxNs4911 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ J) w

variable {ξ : Fin n → K} {J J' : ℕ} {w w' : K}

theorem aux_iff_lem_1635 : AuxNs4074 k ξ J w ↔
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
    ∀ i0 : Fin (n + 1), (∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) →
        O.valuation w ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) ^ J := by
  constructor
  · intro h O hO i0 hmax
    obtain ⟨j, hj⟩ := h O hO
    rw [map_pow] at hj
    exact hj.trans (pow_le_pow_left₀ zero_le (hmax j) J)
  · intro h O hO
    obtain ⟨i0, aux_sym_8999⟩ := Finite.exists_max fun i => O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i)
    exact ⟨i0, by rw [map_pow]; exact h O hO i0 aux_sym_8999⟩

theorem aux_le_lem_10627 {O : ValuationSubring K} {i0 : Fin (n + 1)}
    (hmax : ∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) :
    1 ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) := by
  simpa using hmax 0

theorem AuxNs4074.aux_sym_256 : AuxNs4074 k ξ J 0 :=
  aux_iff_lem_1635.2 fun O _ _ _ => by simp

theorem AuxNs4074.add (h : AuxNs4074 k ξ J w) (h' : AuxNs4074 k ξ J w') :
    AuxNs4074 k ξ J (w + w') := by
  refine aux_iff_lem_1635.2 fun O hO i0 hmax => ?_
  exact (O.valuation.map_add w w').trans
    (max_le (aux_iff_lem_1635.1 h O hO i0 hmax) (aux_iff_lem_1635.1 h' O hO i0 hmax))

theorem AuxNs4074.smul (c : k) (h : AuxNs4074 k ξ J w) :
    AuxNs4074 k ξ J (algebraMap k K c * w) := by
  refine aux_iff_lem_1635.2 fun O hO i0 hmax => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans
    (aux_iff_lem_1635.1 h O hO i0 hmax)

theorem AuxNs4074.mul (h : AuxNs4074 k ξ J w) (h' : AuxNs4074 k ξ J' w') :
    AuxNs4074 k ξ (J + J') (w * w') := by
  refine aux_iff_lem_1635.2 fun O hO i0 hmax => ?_
  rw [map_mul, pow_add]
  exact mul_le_mul' (aux_iff_lem_1635.1 h O hO i0 hmax) (aux_iff_lem_1635.1 h' O hO i0 hmax)

theorem AuxNs4074.mono (aux_sym_5952 : J ≤ J') (h : AuxNs4074 k ξ J w) : AuxNs4074 k ξ J' w := by
  refine aux_iff_lem_1635.2 fun O hO i0 hmax => ?_
  exact (aux_iff_lem_1635.1 h O hO i0 hmax).trans (pow_le_pow_right₀ (aux_le_lem_10627 hmax) aux_sym_5952)

theorem AuxNs4074.aux_sym_39 {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ a ∈ s, AuxNs4074 k ξ J (f a)) :
    AuxNs4074 k ξ J (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (AuxNs4074.aux_sym_256 : AuxNs4074 k ξ J 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem AuxNs6166.alg_hom_sum_lem_10 {N r E : ℕ} {x : Fin N → K} (c : Fin r → k) (s : Fin r → K)
    (h : ∀ a, AuxNs6166 k x ξ E J (s a)) :
    AuxNs6166 k x ξ E J (∑ a, algebraMap k K (c a) * s a) := by
  intro b
  rw [Finset.sum_mul]
  refine AuxNs4074.aux_sym_39 _ _ fun a _ => ?_
  rw [mul_assoc]
  exact AuxNs4074.smul (c a) (h a b : AuxNs4074 k ξ J _)

theorem AuxNs6166.aux_sym_94 {E : ℕ} (Y : AuxNs400 k K) {s : K} (h : AuxNs6166 k Y.x ξ E J s) :
    AuxNs4074 k ξ J s := by
  simpa [AuxNs4074, Y.x_zero] using h 0

end aux_sym_5167.AuxNs5459.AuxNs2899
