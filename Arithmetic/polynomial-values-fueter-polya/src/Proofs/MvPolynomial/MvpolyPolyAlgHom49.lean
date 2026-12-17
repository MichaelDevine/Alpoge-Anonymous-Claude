module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
namespace AuxNs2481
open MvPolynomial

def aux_decl_483 (a : ℝ) : aux_sym_3199 :=
  X 0 ^ 2 + C ((minpoly ℚ a).coeff 1) * X 0 * X 1 + C ((minpoly ℚ a).coeff 0) * X 1 ^ 2

theorem aux_eq_lem_16158 (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem aux_eq_lem_4711 (m n : Fin 2 →₀ ℕ) (h : m 0 + m 1 = n 0 + n 1) (h0 : m 0 = n 0) :
    m = n := by
  ext i
  fin_cases i
  · exact h0
  · simp only [Fin.mk_one, Fin.isValue]
    omega

theorem aux_eq_lem_5142 (m : Fin 2 →₀ ℕ) (k : ℕ) (h : wt 1 m = 2 * k) : m 0 + m 1 = 2 * k := by
  simp only [wt, mul_one] at h
  exact_mod_cast h

theorem aux_le_lem_2466 (m : Fin 2 →₀ ℕ) (k : ℕ) (h : wt 1 m ≤ 2 * k) : m 0 + m 1 ≤ 2 * k := by
  simp only [wt, mul_one] at h
  exact_mod_cast h

def aux_sym_8476 : aux_sym_3199 →ₐ[ℚ] Polynomial ℚ := aeval ![Polynomial.X, 1]

theorem aux_eq_lem_6487 (m : Fin 2 →₀ ℕ) (r : ℚ) :
    aux_sym_8476 (monomial m r) = Polynomial.monomial (m 0) r := by
  rw [aux_sym_8476, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [Polynomial.C_mul_X_pow_eq_monomial]

theorem coeff_sum_lem_3 (S : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → ℚ) (d : ℕ)
    (hS : ∀ n ∈ S, n 0 + n 1 = d) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = d) :
    (∑ n ∈ S, Polynomial.monomial (n 0) (g n)).coeff (m 0) = if m ∈ S then g m else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h_step_19773
  · rw [Finset.sum_eq_single_of_mem m h_step_19773]
    · simp
    · intro n hn aux_sym_8036
      split_ifs with h0
      · exact absurd (aux_eq_lem_4711 n m (by rw [hS n hn, hm]) h0) aux_sym_8036
      · rfl
  · refine Finset.sum_eq_zero fun n hn => ?_
    split_ifs with h0
    · exact absurd (aux_eq_lem_4711 n m (by rw [hS n hn, hm]) h0 ▸ hn) h_step_19773
    · rfl

theorem coeff_eq_lem_168 (G : aux_sym_3199) (d : ℕ) (hG : G.IsHomogeneous d) (m : Fin 2 →₀ ℕ)
    (hm : m 0 + m 1 = d) : (aux_sym_8476 G).coeff (m 0) = G.coeff m := by
  conv_lhs => rw [G.as_sum, map_sum]
  simp only [aux_eq_lem_6487]
  rw [coeff_sum_lem_3 G.support (fun n => G.coeff n) d _ m hm]
  · split_ifs with h
    · rfl
    · exact (notMem_support_iff.mp h).symm
  · intro n hn
    have := hG.degree_eq_sum_deg_support hn
    rw [← Finsupp.degree_apply, aux_eq_lem_16158] at this
    omega

theorem coeff_eq_lem_192 (f : aux_sym_3199) (k : ℕ) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = 2 * k) :
    (aux_decl_391 f 1 (2 * k)).coeff (m 0) = f.coeff m := by
  unfold aux_decl_391
  rw [coeff_sum_lem_3 _ _ (2 * k) (fun n hn => aux_eq_lem_5142 n k (Finset.mem_filter.mp hn).2)
    m hm]
  split_ifs with h
  · rfl
  · by_contra aux_sym_8036
    apply h
    refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr (Ne.symm aux_sym_8036), ?_⟩
    simp only [wt, mul_one]
    exact_mod_cast hm

theorem poly_le_lem_149 (f : aux_sym_3199) (k : ℕ) : (aux_decl_391 f 1 (2 * k)).natDegree ≤ 2 * k := by
  unfold aux_decl_391
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
  have := aux_eq_lem_5142 n k (Finset.mem_filter.mp hn).2
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

theorem poly_alg_hom_ne_zero_lem (a : ℝ) (ha : (minpoly ℚ a).natDegree = 2) (i : ℕ) :
    ∀ Q : Polynomial ℚ, Q ≠ 0 → i ≤ (Q.map (algebraMap ℚ ℝ)).rootMultiplicity a →
      minpoly ℚ a ^ i ∣ Q := by
  have hint : IsIntegral ℚ a := minpoly.ne_zero_iff.mp (by intro h; simp [h] at ha)
  induction i with
  | zero => intro Q _ _; simp
  | succ i ih =>
    intro Q hQ hi
    have aux_sym_5102 : Polynomial.aeval a Q = 0 := by
      have hpos : 0 < (Q.map (algebraMap ℚ ℝ)).rootMultiplicity a := by omega
      rw [Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hQ)] at hpos
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hpos
    obtain ⟨Q', rfl⟩ := minpoly.dvd ℚ a aux_sym_5102
    have hQ' : Q' ≠ 0 := right_ne_zero_of_mul hQ
    have hsep : ((minpoly ℚ a).map (algebraMap ℚ ℝ)).Separable :=
      (minpoly.irreducible hint).separable.map
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable hsep a
    rw [Polynomial.map_mul, Polynomial.rootMultiplicity_mul
      (by rw [← Polynomial.map_mul]; exact Polynomial.map_ne_zero hQ)] at hi
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih Q' hQ' (by omega))

theorem poly_ne_zero_of_alg_hom_lem (E : Polynomial ℚ) (a : ℝ) (k : ℕ)
    (ha : (minpoly ℚ a).natDegree = 2) (hE : E ≠ 0) (aux_sym_8921 : E.natDegree ≤ 2 * k)
    (hm : (E.map (algebraMap ℚ ℝ)).rootMultiplicity a = k) :
    ∃ c : ℚ, c ≠ 0 ∧ E = Polynomial.C c * minpoly ℚ a ^ k := by
  obtain ⟨Q, rfl⟩ := poly_alg_hom_ne_zero_lem a ha k E hE hm.ge
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hE
  have hp : minpoly ℚ a ^ k ≠ 0 := left_ne_zero_of_mul hE
  rw [Polynomial.natDegree_mul hp hQ, Polynomial.natDegree_pow, ha] at aux_sym_8921
  have h0 : Q.natDegree = 0 := by omega
  refine ⟨Q.coeff 0, ?_, ?_⟩
  · intro h
    apply hQ
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero]
  · rw [mul_comm, ← Polynomial.eq_C_of_natDegree_eq_zero h0]

theorem eq_of_poly_lem_4 (a : ℝ) (ha : (minpoly ℚ a).natDegree = 2) :
    aux_sym_8476 (aux_decl_483 a) = minpoly ℚ a := by
  have hint : IsIntegral ℚ a := minpoly.ne_zero_iff.mp (by intro h; simp [h] at ha)
  have h_step_16576 : (minpoly ℚ a).Monic := minpoly.monic hint
  conv_rhs => rw [h_step_16576.as_sum, ha]
  simp [aux_decl_483, aux_sym_8476, Finset.sum_range_succ]
  ring

theorem aux_lem_33232 (a : ℝ) : (aux_decl_483 a).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow _ _).add ((isHomogeneous_C_mul_X _ _).mul (isHomogeneous_X _ _))).add
    (isHomogeneous_C_mul_X_pow _ _ _)

theorem mvpoly_ne_zero_of_poly_lem (f : aux_sym_3199) (k : ℕ) (a : ℝ) (hk : 1 ≤ k) (htop : AuxNs103 f 1 (2 * k))
    (ha : (minpoly ℚ a).natDegree = 2) (hm : aux_sym_199 f 1 (2 * k) a = k) :
    ∃ (c : ℚ) (R : aux_sym_3199), c ≠ 0 ∧ R.totalDegree < 2 * k ∧ f = C c * aux_decl_483 a ^ k + R := by
  have h_step_4308 : aux_decl_391 f 1 (2 * k) ≠ 0 := by
    obtain ⟨m, hm, hw⟩ := htop.2
    intro h
    have := coeff_eq_lem_192 f k m (aux_eq_lem_5142 m k hw)
    rw [h, Polynomial.coeff_zero] at this
    exact (mem_support_iff.mp hm) this.symm
  obtain ⟨c, hc, h_step_7328⟩ := poly_ne_zero_of_alg_hom_lem _ a k ha h_step_4308 (poly_le_lem_149 f k) hm
  refine ⟨c, f - C c * aux_decl_483 a ^ k, hc, ?_, by ring⟩
  have hF : (C c * aux_decl_483 a ^ k : aux_sym_3199).IsHomogeneous (2 * k) :=
    ((aux_lem_33232 a).pow k).C_mul c
  have h_step_23571 : aux_sym_8476 (C c * aux_decl_483 a ^ k) = aux_decl_391 f 1 (2 * k) := by
    rw [map_mul, map_pow, eq_of_poly_lem_4 a ha, h_step_7328]
    simp [aux_sym_8476]
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, (f - C c * aux_decl_483 a ^ k).coeff m ≠ 0 → m 0 + m 1 < 2 * k := by
    intro m hm'
    rw [coeff_sub] at hm'
    by_contra hlt
    rcases (not_lt.mp hlt).lt_or_eq with hgt | heq
    · apply hm'
      have h1 : f.coeff m = 0 := by
        by_contra h
        have := aux_le_lem_2466 m k (htop.1 m (mem_support_iff.mpr h))
        omega
      have h2 : (C c * aux_decl_483 a ^ k : aux_sym_3199).coeff m = 0 :=
        hF.coeff_eq_zero (by rw [aux_eq_lem_16158]; omega)
      rw [h1, h2, sub_zero]
    · apply hm'
      rw [← coeff_eq_lem_168 _ (2 * k) hF m heq.symm, h_step_23571, coeff_eq_lem_192 f k m heq.symm, sub_self]
  rw [totalDegree, Finset.sup_lt_iff (by rw [bot_eq_zero]; omega)]
  intro m hm'
  have := hcoeff m (mem_support_iff.mp hm')
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

end AuxNs2481
end aux_sym_5167.AuxNs288.AuxNs4518
