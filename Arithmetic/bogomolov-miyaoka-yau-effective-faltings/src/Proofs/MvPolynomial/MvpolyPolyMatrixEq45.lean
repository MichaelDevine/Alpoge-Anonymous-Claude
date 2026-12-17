import Proofs.MvPolynomial.MvpolyPolyAlgHom24
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs486

open aux_sym_5167.AuxNs6291 Polynomial

theorem aux_eq_lem_13449 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (hL : AuxNs2638) (P : aux_sym_9762 k F) (t : F) (n : ℕ) (hn : 1 ≤ n) (hP : P.aux_sym_61 t = -n)
    (hreg : ∀ Q : aux_sym_9762 k F, Q ≠ P → Q.aux_decl_218 0 t) : (aux_decl_448 k t).aux_sym_5160 = n := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [aux_sym_9762.aux_sym_210] at hP
    omega
  unfold AuxNs84.aux_sym_5160
  rw [Finsupp.sum_eq_single P]
  · rw [aux_sym_171 hL.fld_2726 ht, hP]
    omega
  · intro Q _ hQ
    rw [aux_sym_171 hL.fld_2726 ht]
    have := (hreg Q hQ).resolve_left ht
    omega
  · intro _
    simp

private theorem aux_lt_lem_338 {a b : ℕ} (ha : 1 ≤ a) (hab : a.Coprime b) {p : ℕ × ℕ}
    (hp : p ∈ AuxNs4657.aux_sym_277 a b) (aux_sym_8036 : p ≠ (b, 0)) : a * p.1 + b * p.2 < a * b := by
  simp only [AuxNs4657.aux_sym_277, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨⟨_, hj⟩, hle⟩ := hp
  refine lt_of_le_of_ne hle fun heq => aux_sym_8036 ?_
  have hdvd : a ∣ p.2 * b := by
    refine ⟨b - p.1, ?_⟩
    rw [Nat.mul_sub, ← heq, Nat.add_sub_cancel_left, mul_comm]
  have hj0 : p.2 = 0 := by
    by_contra h0
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (hab.dvd_of_dvd_mul_right hdvd)) (by omega)
  rw [hj0, mul_zero, add_zero] at heq
  have hi : p.1 = b := Nat.eq_of_mul_eq_mul_left (by omega) heq
  exact Prod.ext hi hj0

theorem ne_zero_of_coprime_lem_2 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (hL : AuxNs2638) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : aux_sym_9762 k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : AuxNs4657.AuxNs3650 F a b c x y P) :
    c (b, 0) ≠ 0 := by
  intro h0
  have hx0 : x ≠ 0 := by
    intro hx
    have := hIs.pole.1
    rw [hx, aux_sym_9762.aux_sym_210] at this
    omega
  have hy0 : y ≠ 0 := by
    intro hy
    have := hIs.pole.2
    rw [hy, aux_sym_9762.aux_sym_210] at this
    omega
  have heq : y ^ a + ∑ p ∈ AuxNs4657.aux_sym_277 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0 := by
    have := hIs.eq
    simpa only [AuxNs4657.aux_sym_3472, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] using this
  have hS : P.aux_decl_218 (1 - ((a * b : ℕ) : ℤ))
      (∑ p ∈ AuxNs4657.aux_sym_277 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) := by
    refine P.sum_mem_of_finset_lem_38 hL.aux_sym_3120 _ _ _ fun p hp => ?_
    by_cases hp0 : p = (b, 0)
    · subst hp0
      exact Or.inl (by simp [h0])
    have hlt := aux_lt_lem_338 (by omega) hab hp hp0
    have hxp : P.aux_decl_218 ((p.1 : ℤ) * -a) (x ^ p.1) :=
      Or.inr (le_of_eq (by rw [P.aux_lem_108 hL.aux_sym_7194 hx0, hIs.pole.1]))
    have hyp : P.aux_decl_218 ((p.2 : ℤ) * -b) (y ^ p.2) :=
      Or.inr (le_of_eq (by rw [P.aux_lem_108 hL.aux_sym_7194 hy0, hIs.pole.2]))
    refine P.aux_lem_27824 ?_ (P.aux_sym_1014 hL.aux_sym_7194 (P.aux_sym_1014 hL.aux_sym_7194 (P.aux_sym_1816 hL.fld_124 _) hxp) hyp)
    have : ((a * p.1 + b * p.2 + 1 : ℕ) : ℤ) ≤ ((a * b : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this ⊢
    nlinarith
  have hya : P.aux_sym_61 (y ^ a) = (a : ℤ) * -b := by rw [P.aux_lem_108 hL.aux_sym_7194 hy0, hIs.pole.2]
  have hneg : y ^ a = -∑ p ∈ AuxNs4657.aux_sym_277 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 :=
    eq_neg_of_add_eq_zero_left heq
  have h_step_50788 : (∑ p ∈ AuxNs4657.aux_sym_277 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) ≠ 0 := by
    intro hz
    rw [hz, neg_zero] at hneg
    exact pow_ne_zero a hy0 hneg
  have h1 := hS.resolve_left h_step_50788
  rw [← P.aux_sym_285 hL.aux_sym_7194, ← hneg, hya] at h1
  push_cast at h1
  nlinarith

theorem poly_eq_lem_136 {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) :
    (mvpolyPolyAevalDef_13 1 (AuxNs4657.aux_sym_3472 a b c)).Monic ∧ (mvpolyPolyAevalDef_13 1 (AuxNs4657.aux_sym_3472 a b c)).natDegree = a := by
  have aux_sym_4200 : mvpolyPolyAevalDef_13 1 (AuxNs4657.aux_sym_3472 a b c) =
      X ^ a + ∑ p ∈ AuxNs4657.aux_sym_277 a b, C (C (c p) * X ^ p.1) * X ^ p.2 := by
    simp [mvpolyPolyAevalDef_13, AuxNs4657.aux_sym_3472, Polynomial.algebraMap_apply, C_mul, C_pow]
  have aux_sym_8921 : (∑ p ∈ AuxNs4657.aux_sym_277 a b, C (C (c p) * X ^ p.1) * X ^ p.2).degree < (a : WithBot ℕ) := by
    rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [mem_degreeLT]
    simp only [AuxNs4657.aux_sym_277, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hp.1.2)
  rw [aux_sym_4200]
  refine ⟨monic_X_pow_add aux_sym_8921, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem mvpoly_poly_eq_lem_87 {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : c (b, 0) ≠ 0) :
    (mvpolyPolyAevalDef_13 0 (MvPolynomial.C (c (b, 0))⁻¹ * AuxNs4657.aux_sym_3472 a b c)).Monic ∧
      (mvpolyPolyAevalDef_13 0 (MvPolynomial.C (c (b, 0))⁻¹ * AuxNs4657.aux_sym_3472 a b c)).natDegree = b := by
  have hmem : ((b, 0) : ℕ × ℕ) ∈ AuxNs4657.aux_sym_277 a b := by
    simp only [AuxNs4657.aux_sym_277, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  set R : (Polynomial k)[X] := C X ^ a + ∑ p ∈ (AuxNs4657.aux_sym_277 a b).erase (b, 0),
    C (C (c p)) * X ^ p.1 * C X ^ p.2 with hR
  have aux_sym_4200 : mvpolyPolyAevalDef_13 0 (MvPolynomial.C (c (b, 0))⁻¹ * AuxNs4657.aux_sym_3472 a b c) =
      X ^ b + C (C (c (b, 0))⁻¹) * R := by
    have h1 : mvpolyPolyAevalDef_13 0 (MvPolynomial.C (c (b, 0))⁻¹ * AuxNs4657.aux_sym_3472 a b c) =
        C (C (c (b, 0))⁻¹) * (C X ^ a + ∑ p ∈ AuxNs4657.aux_sym_277 a b,
          C (C (c p)) * X ^ p.1 * C X ^ p.2) := by
      simp [mvpolyPolyAevalDef_13, AuxNs4657.aux_sym_3472, Polynomial.algebraMap_apply]
    have h_step_27643 : C (C (c (b, 0))⁻¹) * C (C (c (b, 0))) = (1 : (Polynomial k)[X]) := by
      rw [← C_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, C_1]
    rw [h1, ← Finset.add_sum_erase _ _ hmem, hR]
    linear_combination (X : (Polynomial k)[X]) ^ b * h_step_27643
  have h_step_51560 : R.degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, hR]
    refine add_mem ?_ (Submodule.sum_mem _ fun p hp => ?_)
    · rw [mem_degreeLT, ← C_pow]
      exact (degree_C_le).trans_lt (by exact_mod_cast hb)
    · rw [mem_degreeLT, mul_right_comm, ← C_pow, ← C_mul]
      have aux_sym_8036 := Finset.ne_of_mem_erase hp
      have hp' := Finset.mem_of_mem_erase hp
      simp only [AuxNs4657.aux_sym_277, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp'
      have hi : p.1 < b := by
        obtain ⟨⟨hi, _⟩, hle⟩ := hp'
        by_contra aux_sym_1561
        have hpb : p.1 = b := by omega
        have hj : p.2 = 0 := by
          rw [hpb] at hle
          by_contra hj
          have : b ≤ b * p.2 := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hj)
          nlinarith
        exact aux_sym_8036 (Prod.ext hpb hj)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hi)
  have aux_sym_8794 : (C (C (c (b, 0))⁻¹) * R).degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (mem_degreeLT.mpr h_step_51560)
  rw [aux_sym_4200]
  refine ⟨monic_X_pow_add aux_sym_8794, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs486
