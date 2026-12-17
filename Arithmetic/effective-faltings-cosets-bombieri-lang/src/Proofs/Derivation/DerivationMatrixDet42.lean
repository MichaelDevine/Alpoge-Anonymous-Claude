module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs2543

namespace AuxNs1902

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] (D : Derivation R K K)

def aux_sym_5974 {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) : K :=
  ∑ i, c i * D^[j] (φ i)

theorem matrix_eq_lem_147 {n : ℕ} (φ : Fin n → K) (c : Fin n → K) (j : Fin n) :
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).mulVec c j = aux_sym_5974 D φ j c := by
  simp [Matrix.mulVec, dotProduct, aux_sym_5974, mul_comm]

theorem aux_lem_28421 {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) :
    D (aux_sym_5974 D φ j c) =
      aux_sym_5974 D φ j (fun i => D (c i)) + aux_sym_5974 D φ (j + 1) c := by
  simp only [aux_sym_5974, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.iterate_succ_apply']
  ring

theorem aux_eq_lem_15343 {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (a : K) (c : ι → K) :
    aux_sym_5974 D φ j (fun i => a * c i) = a * aux_sym_5974 D φ j c := by
  simp only [aux_sym_5974, Finset.mul_sum, mul_assoc]

theorem aux_lem_20437 {n : ℕ} (φ : Fin (n + 1) → K) (j : ℕ) (c : Fin (n + 1) → K) :
    aux_sym_5974 D φ j c =
      aux_sym_5974 D (fun i : Fin n => φ i.castSucc) j (fun i => c i.castSucc) +
      c (Fin.last n) * D^[j] (φ (Fin.last n)) := by
  simp only [aux_sym_5974, Fin.sum_univ_castSucc]

theorem eq_zero_of_sum_lem_12 {ι : Type} [Fintype ι] (φ : ι → K) (c : ι → K)
    (hc : ∀ i, D (c i) = 0)
    (h : ∑ i, c i * φ i = 0) (j : ℕ) : aux_sym_5974 D φ j c = 0 := by
  induction j with
  | zero => simpa [aux_sym_5974] using h
  | succ j ih =>
    have := aux_lem_28421 D φ j c
    simp only [hc, ih, map_zero] at this
    simpa [aux_sym_5974] using this.symm

theorem matrix_det_ne_zero_lem_17 : ∀ (n : ℕ) (φ : Fin n → K),
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det = 0 →
      ∃ c : Fin n → K, (∀ i, D (c i) = 0) ∧ ∑ i, c i * φ i = 0 ∧ c ≠ 0
  | 0, φ, h => by simp [Matrix.det_isEmpty] at h
  | n + 1, φ, h => by
    set ψ : Fin n → K := fun i => φ i.castSucc
    by_cases hψ : (Matrix.of fun j i : Fin n => D^[j] (ψ i)).det = 0
    · obtain ⟨c, hc, hsum, aux_sym_8036⟩ := matrix_det_ne_zero_lem_17 n ψ hψ
      refine ⟨Fin.snoc c 0, fun i => ?_, ?_, fun h0 => aux_sym_8036 (funext fun i => ?_)⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hc]
      · simpa [Fin.sum_univ_castSucc, ψ] using hsum
      · simpa using congr_fun h0 i.castSucc
    ·
      have key : ∀ d : Fin (n + 1) → K, d (Fin.last n) = 0 →
          (∀ j < n, aux_sym_5974 D φ j d = 0) → d = 0 := by
        intro d hl hd
        have hz : (fun i => d (Fin.castSucc i)) = 0 := by
          refine Matrix.eq_zero_of_mulVec_eq_zero hψ (funext fun j => ?_)
          rw [matrix_eq_lem_147 D]
          simpa [aux_lem_20437, hl] using hd j j.2
        funext i
        refine Fin.lastCases hl (fun i => ?_) i
        simpa using congr_fun hz i
      obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
      have hv' : ∀ j < n + 1, aux_sym_5974 D φ j v = 0 := fun j hj => by
        have := congr_fun aux_sym_6589 ⟨j, hj⟩
        rwa [matrix_eq_lem_147 D] at this
      have hlast : v (Fin.last n) ≠ 0 := fun hl =>
        aux_sym_10642 (key v hl fun j hj => hv' j (Nat.lt_succ_of_lt hj))
      set c : Fin (n + 1) → K := fun i => (v (Fin.last n))⁻¹ * v i with h_step_47321
      have hc1 : c (Fin.last n) = 1 := inv_mul_cancel₀ hlast
      have hc' : ∀ j < n + 1, aux_sym_5974 D φ j c = 0 := fun j hj => by
        rw [h_step_47321, aux_eq_lem_15343, hv' j hj, mul_zero]
      have hdc : (fun i => D (c i)) = 0 := by
        refine key _ (by simp [hc1]) fun j hj => ?_
        have := aux_lem_28421 D φ j c
        rw [hc' j (Nat.lt_succ_of_lt hj), hc' (j + 1) (Nat.succ_lt_succ hj), map_zero] at this
        simpa using this.symm
      refine ⟨c, fun i => congr_fun hdc i, by simpa [aux_sym_5974] using hc' 0 n.succ_pos,
        fun h0 => ?_⟩
      simp [h0] at hc1

end AuxNs1902

open AuxNs1902 in
theorem aux_sym_7010 : AuxNs1902 := by
  intro K _ _ D n φ
  constructor
  · intro h aux_sym_6395
    obtain ⟨c, hc, hsum, aux_sym_8036⟩ := matrix_det_ne_zero_lem_17 D n φ aux_sym_6395
    exact aux_sym_8036 (h c hc hsum)
  · intro aux_sym_6395 c hc hsum
    refine Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 (funext fun j => ?_)
    rw [matrix_eq_lem_147 D]
    exact eq_zero_of_sum_lem_12 D φ c hc hsum j

end aux_sym_5167.AuxNs288.AuxNs2543
