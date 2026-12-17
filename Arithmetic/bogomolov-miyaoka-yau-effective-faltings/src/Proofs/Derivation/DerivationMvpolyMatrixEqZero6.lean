import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5362

open aux_sym_5167.AuxNs6291

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem eq_zero_of_alg_hom_coprime_lem (hL : AuxNs2638) (P : aux_sym_9762 k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m n : ℕ} (hmn : m.Coprime n) (hxm : P.aux_sym_61 x = -m) (h_step_16070 : P.aux_sym_61 y = -n) (e : ℕ × ℕ → k)
    (he : ∑ p ∈ aux_sym_277 m n, algebraMap k F (e p) * x ^ p.1 * y ^ p.2 = 0) :
    ∀ p ∈ aux_sym_277 m n, e p = 0 := by
  classical
  have hM := hL.aux_sym_7194
  have hA := hL.aux_sym_3120
  have hC := hL.fld_124
  have hinj : ∀ p ∈ aux_sym_277 m n, ∀ q ∈ aux_sym_277 m n,
      m * p.1 + n * p.2 = m * q.1 + n * q.2 → p = q := by
    intro p hp q hq h
    simp only [aux_sym_277, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
    have aux_sym_8282 : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hmn
    have h' : (m : ℤ) * p.1 + n * p.2 = m * q.1 + n * q.2 := by exact_mod_cast h
    have hd : (m : ℤ) ∣ (n : ℤ) * ((q.2 : ℤ) - p.2) := ⟨(p.1 : ℤ) - q.1, by linear_combination -h'⟩
    have hd' : (m : ℤ) ∣ (q.2 : ℤ) - p.2 := aux_sym_8282.dvd_of_dvd_mul_left hd
    obtain ⟨t, ht⟩ := hd'
    have hp2 : p.2 < m := hp.1.2
    have aux_sym_5010 : q.2 < m := hq.1.2
    have aux_sym_9449 : t = 0 := by
      by_contra aux_sym_9449
      rcases lt_or_gt_of_ne aux_sym_9449 with hlt | hgt
      · have : (m : ℤ) * t ≤ -(m : ℤ) := by nlinarith
        omega
      · have : (m : ℤ) ≤ (m : ℤ) * t := by nlinarith
        omega
    subst aux_sym_9449
    have h2 : q.2 = p.2 := by omega
    have hm : 0 < m := by omega
    have h1 : p.1 = q.1 := by
      rw [h2] at h
      exact Nat.eq_of_mul_eq_mul_left hm (by omega)
    exact Prod.ext h1 h2.symm
  have h_step_26621 : ∀ p ∈ aux_sym_277 m n, e p ≠ 0 →
      P.aux_sym_61 (algebraMap k F (e p) * x ^ p.1 * y ^ p.2) = -((m * p.1 + n * p.2 : ℕ) : ℤ) := by
    intro p _ hp
    rw [mul_assoc, P.alg_hom_eq_lem_51 hM hC hp, hM k F P _ _ (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      P.aux_lem_108 hM hx, P.aux_lem_108 hM hy, hxm, h_step_16070]
    push_cast
    ring
  intro p hp
  by_contra aux_sym_8036
  have h_step_50788 : ((aux_sym_277 m n).filter (fun q => e q ≠ 0)).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨hp, aux_sym_8036⟩⟩
  obtain ⟨p0, h_step_11200, hmax⟩ :=
    ((aux_sym_277 m n).filter (fun q => e q ≠ 0)).exists_max_image (fun q => m * q.1 + n * q.2) h_step_50788
  obtain ⟨hp0, h_step_10306⟩ := Finset.mem_filter.mp h_step_11200
  have h_step_12352 : P.aux_decl_218 (-((m * p0.1 + n * p0.2 : ℕ) : ℤ) + 1)
      (∑ q ∈ (aux_sym_277 m n).erase p0, algebraMap k F (e q) * x ^ q.1 * y ^ q.2) := by
    apply P.sum_mem_of_finset_lem_38 hA
    intro q hq
    obtain ⟨h_step_9806, hq⟩ := Finset.mem_erase.mp hq
    by_cases aux_sym_2439 : e q = 0
    · left
      simp [aux_sym_2439]
    · right
      rw [h_step_26621 q hq aux_sym_2439]
      have hle := hmax q (Finset.mem_filter.mpr ⟨hq, aux_sym_2439⟩)
      have hne' : m * q.1 + n * q.2 ≠ m * p0.1 + n * p0.2 := fun h => h_step_9806 (hinj q hq p0 hp0 h)
      have hlt : m * q.1 + n * q.2 < m * p0.1 + n * p0.2 := lt_of_le_of_ne hle hne'
      push_cast at hlt ⊢
      omega
  rw [← Finset.add_sum_erase (aux_sym_277 m n) _ hp0] at he
  have h_step_7688 := eq_neg_of_add_eq_zero_left he
  have aux_sym_1561 := P.aux_sym_7075 hM h_step_12352
  rw [← h_step_7688] at aux_sym_1561
  have aux_sym_706 : algebraMap k F (e p0) * x ^ p0.1 * y ^ p0.2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr h_step_10306) (pow_ne_zero _ hx)) (pow_ne_zero _ hy)
  rcases aux_sym_1561 with h | h
  · exact aux_sym_706 h
  · rw [h_step_26621 p0 hp0 h_step_10306] at h
    omega

omit [AuxNs699 k F] in
theorem alg_hom_sum_eq_zero_of_derivation_lem {d : Derivation ℤ k k} {a : Derivation ℤ F F} (hl : AuxNs1031 d a) {m n : ℕ}
    {c : ℕ × ℕ → k} {x y : F} (heq : MvPolynomial.aeval ![x, y] (aux_sym_3472 m n c) = 0)
    (hax : a x = 0) (hay : a y = 0) :
    ∑ p ∈ aux_sym_277 m n, algebraMap k F (d (c p)) * x ^ p.1 * y ^ p.2 = 0 := by
  have aux_sym_5406 : ∀ z : F, a z = 0 → ∀ r : ℕ, a (z ^ r) = 0 := by
    intro z hz r
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  have h0 : a (MvPolynomial.aeval ![x, y] (aux_sym_3472 m n c)) = 0 := by rw [heq, map_zero]
  simp only [aux_sym_3472, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C] at h0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0
  rw [aux_sym_5406 y hay, zero_add] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz, aux_sym_5406 x hax, aux_sym_5406 y hay, hl]
  simp only [smul_eq_mul]
  ring

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5362
