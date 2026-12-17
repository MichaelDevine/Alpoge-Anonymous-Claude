import Proofs.WittVector.WittMvpolyMatrix20

open MvPolynomial

noncomputable section
namespace aux_sym_5167.AuxNs2379
open aux_sym_4249.AuxNs4096.aux_sym_9450

section wittMatrixPrimeDef_3
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

omit [Fact p.Prime] in
private theorem coeff_lem_44 (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K l).coeff j = X ⟨(l, j), Nat.lt_succ_of_le hj⟩ := by
  simp [aux_sym_3790, auxDef_2553, hj]

omit [Fact p.Prime] in
private theorem aux_lem_10328 (u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : aux_sym_384 (auxDef_2553 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) γ m (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K l) := fun j hj => by
  rw [coeff_lem_44 p K m l hj]
  convert aux_sym_6310.aux_mem_lem_2527 (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

omit [Fact p.Prime] in
private theorem aux_lem_15972 (u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ)
    (hu : ∀ v : aux_sym_384 (auxDef_2553 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    aux_sym_6310.AuxNs5581 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) 0 m (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K l) := fun j hj => by
  rw [coeff_lem_44 p K m l hj, zero_add]
  convert aux_sym_6310.aux_mem_lem_2527 (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

private theorem finsupp_le_of_witt_matrix_lem (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ)
    (hu : ∀ v : aux_sym_384 (auxDef_2553 2 (m + 1)),
      (aux_sym_6310.aux_sym_47 B' (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (u v))
    (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ∀ b ∈ (aux_decl_784 p K m B' (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight u a :=
  aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 (aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_lem _ (fun c => aux_sym_6310.aux_mem_lem_2219 u c) u _ _ _ (fun v _ => hu v)
    fun c hc => by rw [Finset.mem_singleton.1 (support_monomial_subset hc)])

private theorem coeff_mem_of_witt_matrix_lem_11 [CharP K p] (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ) (hu : ∀ v : aux_sym_384 (auxDef_2553 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2)
    (v : aux_sym_384 (auxDef_2553 2 (m + 1))) :
    (aux_sym_6310.aux_sym_47 B' (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (u v) := by
  have h := aux_sym_6310.AuxNs5581.aux_sym_47 (S := AuxStruct4 K (auxDef_2553 2 (m + 1))) (aux_sym_6310.aux_mono_lem_153 u) (fun c => aux_sym_6310.aux_mem_lem_2219 u c) B'
    (aux_lem_15972 p K m u hu) v.1.1 v.1.2 (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

omit [Fact p.Prime] in
private theorem finsupp_eq_lem_111 (b : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    aux_sym_8248 p b 0 + aux_sym_8248 p b 1 = Finsupp.weight (fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => p ^ v.1.2) b := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

private theorem finsupp_eq_lem_23 {σ : Type*} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← aux_sym_6310.finsupp_eq_lem_164]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

end wittMatrixPrimeDef_3

theorem aux_lem_26217 : wittMatrixPrimeDef_3 := by
  intro p _ K _ _ m B' a b hb
  have hle (u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ) (γ : ℤ) (hu : ∀ v : aux_sym_384 (auxDef_2553 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    finsupp_le_of_witt_matrix_lem p K m B' u (fun v => by
      have h := aux_sym_6310.aux_sym_3264.aux_sym_47 (fun c => aux_sym_6310.aux_mem_lem_2219 u c) B' (aux_lem_10328 p K m u γ hu) v.1.1 v.1.2
        (Nat.lt_succ_iff.mp v.2)
      rwa [← hu] at h) a b hb
  have aux_sym_10764 := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have h_step_7145 := hle (fun v => -((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [aux_sym_6310.finsupp_eq_lem_164 (w := fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => p ^ v.1.2),
    aux_sym_6310.finsupp_eq_lem_164 (w := fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => p ^ v.1.2)] at aux_sym_10764
  rw [finsupp_eq_lem_23, finsupp_eq_lem_23] at h_step_7145
  refine ⟨?_, ?_⟩
  · rw [finsupp_eq_lem_111, finsupp_eq_lem_111]
    omega
  · have hu (v : aux_sym_384 (auxDef_2553 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := finsupp_le_of_witt_matrix_lem p K m B' _ (coeff_mem_of_witt_matrix_lem_11 p K m B' _ hu) a b hb
    rw [aux_sym_6310.finsupp_eq_lem_164, aux_sym_6310.finsupp_eq_lem_164, Nat.cast_le] at h
    exact h

end aux_sym_5167.AuxNs2379
