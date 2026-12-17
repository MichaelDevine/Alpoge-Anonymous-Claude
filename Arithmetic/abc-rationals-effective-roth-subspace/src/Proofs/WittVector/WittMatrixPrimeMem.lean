import Proofs.WittVector.WittMvpolyFinsetEq
import Proofs.WittVector.WittMvpolyRingHom7

namespace aux_sym_5167.AuxNs2379
open aux_sym_4249.AuxNs4096.aux_sym_9450

section
variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem coeff_mem_lem_40 (g : ℕ → ℤ) {u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ}
    (hu : ∀ v : aux_sym_384 (auxDef_2553 2 (m + 1)), u v = g v.1.2) (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K l).coeff j ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (g j) := by
  rw [AuxNs5079.coeff_eq_lem_45 (dep := auxDef_2553 2 (m + 1)) (l := l) (Nat.lt_succ_of_le hj)]
  convert aux_sym_6310.aux_mem_lem_2527 (R := K) u (AuxNs5079.auxDef_156 l j (Nat.lt_succ_of_le hj)) using 2
  exact (hu (AuxNs5079.auxDef_156 l j (Nat.lt_succ_of_le hj))).symm

private theorem coeff_mem_of_witt_matrix_lem_7 [Fact p.Prime]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : aux_sym_384 (auxDef_2553 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (v : aux_sym_384 (auxDef_2553 2 (m + 1))) :
    (aux_sym_6310.aux_sym_47 B' (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (u v) := by
  rw [hu v]
  exact aux_sym_6310.aux_sym_3264.aux_sym_47 (fun c => aux_sym_6310.aux_mem_lem_2219 u c) B'
    (fun l j hj => coeff_mem_lem_40 (fun j => γ * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)

private theorem coeff_mem_of_witt_matrix_lem_5 [Fact p.Prime] [CharP K p]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ)
    (hu : ∀ v : aux_sym_384 (auxDef_2553 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (v : aux_sym_384 (auxDef_2553 2 (m + 1))) :
    (aux_sym_6310.aux_sym_47 B' (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (u v) := by
  have h := aux_sym_6310.AuxNs5581.aux_sym_47 (S := AuxStruct4 K (auxDef_2553 2 (m + 1))) (γ := 0) (aux_sym_6310.aux_mono_lem_153 u)
    (fun c => aux_sym_6310.aux_mem_lem_2219 u c) B'
    (fun l j hj => by simpa only [zero_add] using
      coeff_mem_lem_40          (p := p) (fun j : ℕ => (j : ℤ) * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

end

theorem aux_lem_26217 : wittMatrixPrimeDef_3 := by
  intro p _ K _ _ m B' a b hb
  have hle (u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ) (γ : ℤ)
      (hu : ∀ v : aux_sym_384 (auxDef_2553 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    finsupp_le_of_coeff_lem (coeff_mem_of_witt_matrix_lem_7 B' u γ hu) a b hb
  have aux_sym_10764 := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have h_step_7145 := hle (fun v => -1 * ((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [aux_sym_6310.finsupp_eq_lem_164 (w := fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => p ^ v.1.2),
    aux_sym_6310.finsupp_eq_lem_164 (w := fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => p ^ v.1.2)] at aux_sym_10764
  rw [finsupp_eq_lem_36, finsupp_eq_lem_36] at h_step_7145
  refine ⟨?_, ?_⟩
  · rw [aux_eq_lem_10287, aux_eq_lem_10287, AuxNs2445.wt, AuxNs2445.wt]
    omega
  · have hu (v : aux_sym_384 (auxDef_2553 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := finsupp_le_of_coeff_lem (coeff_mem_of_witt_matrix_lem_5 B' _ hu) a b hb
    rwa [aux_sym_6310.finsupp_eq_lem_164, aux_sym_6310.finsupp_eq_lem_164, Nat.cast_le] at h

end aux_sym_5167.AuxNs2379
