import Proofs.General.AuxLemmas912

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.NumberFieldMvpolyNs28
open AuxNs3968

theorem eq_of_mvpoly_lem_190 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : mvpolyCoeffSumDef_32 δ Δ) {K : Type} [Field K]
    (a : K) (G : AuxNs781 K) : aux_sym_42 Δ (C a * G) = a ^ (3 * (δ - 1) ^ 2) * aux_sym_42 Δ G := by
  unfold aux_sym_42
  have hc : (fun m => (C a * G).coeff m) = fun m => a * G.coeff m := by
    funext m; simp [coeff_C_mul]
  rw [hc]
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 := hΔ.1 (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← aux_sym_8921]
  simp [Finsupp.weight_apply, Finsupp.sum]
  ring

theorem ne_zero_of_mvpoly_lem_23 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ) (hΔ : mvpolyCoeffSumDef_32 δ Δ)
    {K : Type} [Field K] [CharZero K] (G : AuxNs781 K) (hG : G.IsHomogeneous δ) (hs : mvpolyDef_82 G) :
    aux_sym_42 Δ G ≠ 0 := by
  intro h0
  set L := AlgebraicClosure K
  have aux_sym_5060 : aux_sym_42 Δ (map (algebraMap K L) G) = algebraMap K L (aux_sym_42 Δ G) := by
    unfold aux_sym_42
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 1
  obtain ⟨x, hx, h_step_31858⟩ := ((hΔ.2.2 L (map (algebraMap K L) G) (hG.map _)).1 (by rw [aux_sym_5060, h0, map_zero]))
  have hpd : ∀ i, (pderiv i G).eval₂ (algebraMap K L) x = 0 := by
    intro i
    have := congrFun h_step_31858 i
    simp only [aux_sym_5438, Pi.zero_apply] at this
    rw [pderiv_map, aeval_map_algebraMap] at this
    simpa [aeval_def] using this
  apply hx
  refine hs L (algebraMap K L) x ?_ hpd
  have he := congrArg (eval₂ (algebraMap K L) x) hG.sum_X_mul_pderiv
  simp only [eval₂_sum, eval₂_mul, eval₂_X, hpd, mul_zero, Finset.sum_const_zero, nsmul_eq_mul, eval₂_natCast] at he
  have aux_sym_6035 : (δ : L) ≠ 0 := by exact_mod_cast (show δ ≠ 0 by omega)
  exact (mul_eq_zero.mp he.symm).resolve_left aux_sym_6035

end aux_sym_5167.aux_sym_7962.AuxNs1513.NumberFieldMvpolyNs28
