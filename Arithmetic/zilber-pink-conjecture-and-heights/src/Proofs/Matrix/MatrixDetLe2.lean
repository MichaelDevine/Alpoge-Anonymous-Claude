import Proofs.Matrix.MatrixDetTraceNeZero11
import Proofs.General.AuxLemmas1461

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_5566
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_5566
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (AuxNs1249)
variable {n l R : ℕ} {H : AuxNs4060 n l} (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem aux_le_lem_8838 : ∃ c ≤ aux_sym_6157 R 3, 0 < c ∧ (∀ {i j m ν}, AuxNs1361 H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → aux_sym_8465 H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), aux_sym_2600 s h, fun _ e A _ u => (aux_lem_24504 σ s h e A u).1⟩
theorem aux_le_lem_8572 : ∃ c ≤ aux_sym_6157 R 3, 0 < c ∧ ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → aux_sym_8465 H A ∧ AuxNs1249 H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), fun _ e A _ u => (aux_lem_24504 σ s h e A u).imp_right And.left⟩
theorem aux_le_lem_7984 : ∃ c ≤ aux_sym_6157 R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → AuxNs1249 H A :=
  ⟨_, le_rfl, fun _ e A _ u => (aux_lem_24504 σ s h e A u).2.1⟩
theorem aux_le_lem_9093 : ∃ c ≤ aux_sym_6157 R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → aux_sym_1905 H A :=
  ⟨_, le_rfl, fun _ e A _ u => (aux_lem_24504 σ s h e A u).2.2⟩
omit s in
theorem aux_lem_749 {i j m ν} (c : AuxNs1361 H i j m ν) (k) : aux_sym_7419 R 1 (ν k) := by
  obtain ⟨a, e⟩ := σ.base.1 k
  have := c.aux_sym_2926 a
  rw [e, single_one_dotProduct] at this
  rw [aux_sym_7419, pow_one]; omega
theorem det_le_of_matrix_lem_10 {c} {V : Matrix (Fin l) (Fin l) ℤ} (a : c ≤ aux_sym_6157 R 3) (b : ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ AuxNs1361 H i j m (V k)) :
    c * V.det.natAbs ≤ aux_sym_6157 R 4 := (Nat.mul_le_mul a ((det_lem_48 h ((aux_le_lem_36 σ).trans s.1) fun k j => let ⟨_, _, _, _, d⟩ := b k; aux_lem_749 σ h d j).aux_sym_8248 h
      (by nlinarith [Nat.mul_le_mul h h]))).trans ((sq _).symm.trans_le (aux_le_lem_6745 (e := 1) h (by rw [pow_one]; omega)))

end aux_sym_4729.aux_sym_5566
