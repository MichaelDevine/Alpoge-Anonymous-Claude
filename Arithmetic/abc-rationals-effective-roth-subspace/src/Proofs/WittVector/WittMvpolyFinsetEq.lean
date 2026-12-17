import Proofs.WittVector.WittMvpolyMatrix20

open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

namespace aux_sym_5167.AuxNs2379

theorem finsupp_eq_lem_36 {σ : Type*} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

theorem aux_eq_lem_10287 (p : ℕ) {m : ℕ} (b : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    aux_sym_8248 p b 0 + aux_sym_8248 p b 1 = AuxNs2445.wt p b := by
  simp only [aux_sym_8248, AuxNs2445.wt, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib,
    ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

theorem finsupp_le_of_coeff_lem {u ω : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ}
    {z : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_2553 2 (m + 1)))}
    (hz : ∀ v : aux_sym_384 (auxDef_2553 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (ω v))
    (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 (aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_lem _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]
    exact aux_sym_6310.aux_mem_lem_2219 u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem coeff_mem_lem_44 {ι : Type} {dep : ι → ℕ} (l : ι) {u : aux_sym_384 dep → ℤ} {c : ℕ → ℤ}
    (hc : 0 ≤ c 0) (hle : ∀ j (hj : j < dep l), 0 < j → u ⟨(l, j), hj⟩ ≤ c j) (j : ℕ) :
    (aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p dep K l).coeff).coeff j ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (c j) := by
  simp only [aux_sym_6310.aux_sym_3211, aux_sym_3790, WittVector.coeff_mk]
  split_ifs with aux_sym_1391 hj
  · subst aux_sym_1391
    exact aux_sym_6310.aux_mono_lem_153 u hc (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).one
  · exact aux_sym_6310.aux_mono_lem_153 u (hle j hj (Nat.pos_of_ne_zero aux_sym_1391)) (aux_sym_6310.aux_mem_lem_2527 u _)
  · exact zero_mem _

end aux_sym_5167.AuxNs2379
