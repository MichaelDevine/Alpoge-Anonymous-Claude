import Proofs.MvPolynomial.MvpolyMatrixLinIndep5
import Proofs.MvPolynomial.MvpolyFinsetSumEq3
import Proofs.MvPolynomial.MvpolyPolyMatrix146

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxStruct14.AuxNs5428
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 MvPolynomial Height aux_sym_5167.V.aux_sym_7037
open Fintype (card)

def aux_sym_10946 {ι : Type} (u : ℚ) (y : ι → ℚ) : Option ι → ℚ := fun o => o.elim u y

def mvpolyOptionDef_10 {ι Φ : Type} (ξ : Φ → MvPolynomial ι ℤ) : Option (Φ ⊕ Φ ⊕ Φ) →
    MvPolynomial (Option ι) ℤ
  | none => X none
  | some (Sum.inl i) => rename some (ξ i)
  | some (Sum.inr (Sum.inl i)) => rename some (ξ i) + X none
  | some (Sum.inr (Sum.inr i)) => rename some (ξ i) + C 1

def mvpolyAevalDef_66 {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (P : MvPolynomial ι ℤ) :
    Fin s → ℚ := fun a => aux_sym_6637 y (v a) P / aeval y P

def auxDef_5571 (K : ℕ) (t : ℚ) : Fin (2 * K + 1) :=
  ⟨min (Int.toNat (⌊(2 : ℚ) * t⌋ + K)) (2 * K),
      lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩

theorem eq_of_mvpoly_lem_253 {σ : Type} [Fintype σ] (e v : σ → ℚ) (p q : MvPolynomial σ ℤ) :
    aux_sym_6637 e v (p + q) = aux_sym_6637 e v p + aux_sym_6637 e v q := by
  simp [aux_sym_6637, mul_add, Finset.sum_add_distrib]

theorem eq_of_mvpoly_lem_105 {σ : Type} [Fintype σ] (e v w : σ → ℚ) (f : MvPolynomial σ ℤ) :
    aux_sym_6637 e (v - w) f = aux_sym_6637 e v f - aux_sym_6637 e w f := by
  simp [aux_sym_6637, sub_mul, Finset.sum_sub_distrib]

theorem aux_eq_zero_lem_717 {σ : Type} [Fintype σ] (e v : σ → ℚ) (c : ℤ) : aux_sym_6637 e v (C c) = 0 := by
  simp [aux_sym_6637]

theorem aux_eq_lem_13700 {σ : Type} [Fintype σ] (e v : σ → ℚ) (j : σ) : aux_sym_6637 e v (X j) = v j := by
  unfold aux_sym_6637
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [pderiv_X_of_ne (Ne.symm hi)]; simp) (by simp)]
  simp [pderiv_X_self]

theorem aeval_sum_eq_of_mvpoly_lem_5 {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (z : Fin s → ℚ)
    (P : MvPolynomial ι ℤ) : z ⬝ᵥ mvpolyAevalDef_66 y v P = aux_sym_6637 y (∑ a, z a • v a) P / aeval y P := by
  rw [aux_sym_2335.aux_sym_6477.sum_eq_of_mvpoly_lem_11, Finset.sum_div]
  simp only [dotProduct, mvpolyAevalDef_66, mul_div_assoc]

variable {ι Φ : Type} [Fintype ι]

omit [Fintype ι] in
theorem aeval_eq_of_mvpoly_lem_197 (u : ℚ) (y : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (aux_sym_10946 u y) (rename some f) = aeval y f := by
  rw [aeval_rename]; rfl

theorem eq_of_mvpoly_option_lem (u : ℚ) (y : ι → ℚ) (w : Option ι → ℚ) (f : MvPolynomial ι ℤ) :
    aux_sym_6637 (aux_sym_10946 u y) w (rename some f) = aux_sym_6637 y (w ∘ some) f :=
  aux_sym_2335.aux_sym_6477.aux_sym_10567 (Option.some_injective ι) _ _ _

omit [Fintype ι] in
theorem aeval_eq_of_mvpoly_lem_55 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) :
    aeval (aux_sym_10946 u y) (mvpolyOptionDef_10 ξ none) = u := by
  simp [mvpolyOptionDef_10, aux_sym_10946]

omit [Fintype ι] in
theorem aeval_eq_of_mvpoly_lem_126 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (aux_sym_10946 u y) (mvpolyOptionDef_10 ξ (some (Sum.inl i))) = aeval y (ξ i) :=
  aeval_eq_of_mvpoly_lem_197 u y (ξ i)

omit [Fintype ι] in
theorem aeval_eq_of_mvpoly_lem_146 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (aux_sym_10946 u y) (mvpolyOptionDef_10 ξ (some (Sum.inr (Sum.inl i)))) = aeval y (ξ i) + u := by
  show aeval (aux_sym_10946 u y) (rename some (ξ i) + X none) = _
  rw [map_add, aeval_eq_of_mvpoly_lem_197, aeval_X]; rfl

omit [Fintype ι] in
theorem aeval_eq_of_mvpoly_lem_28 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (aux_sym_10946 u y) (mvpolyOptionDef_10 ξ (some (Sum.inr (Sum.inr i)))) = aeval y (ξ i) + 1 := by
  show aeval (aux_sym_10946 u y) (rename some (ξ i) + C 1) = _
  rw [map_add, aeval_eq_of_mvpoly_lem_197, aeval_C, map_one]

theorem eq_of_mvpoly_option_lem_18 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ) :
    aux_sym_6637 (aux_sym_10946 u y) w (mvpolyOptionDef_10 ξ none) = w none :=
  aux_eq_lem_13700 _ _ _

theorem eq_of_mvpoly_option_lem_8 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ)
    (i : Φ) :
    aux_sym_6637 (aux_sym_10946 u y) w (mvpolyOptionDef_10 ξ (some (Sum.inl i))) = aux_sym_6637 y (w ∘ some) (ξ i) :=
  eq_of_mvpoly_option_lem u y w (ξ i)

theorem of_mvpoly_option_lem_10 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    aux_sym_6637 (aux_sym_10946 u y) w (mvpolyOptionDef_10 ξ (some (Sum.inr (Sum.inl i)))) =
        aux_sym_6637 y (w ∘ some) (ξ i) + w none := by
  show aux_sym_6637 (aux_sym_10946 u y) w (rename some (ξ i) + X none) = _
  rw [eq_of_mvpoly_lem_253, eq_of_mvpoly_option_lem, aux_eq_lem_13700]

theorem of_mvpoly_option_lem_22 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    aux_sym_6637 (aux_sym_10946 u y) w (mvpolyOptionDef_10 ξ (some (Sum.inr (Sum.inr i)))) =
        aux_sym_6637 y (w ∘ some) (ξ i) := by
  show aux_sym_6637 (aux_sym_10946 u y) w (rename some (ξ i) + C 1) = _
  rw [eq_of_mvpoly_lem_253, eq_of_mvpoly_option_lem, aux_eq_zero_lem_717, add_zero]

theorem log_eq_lem_41 (n : ℕ) : logHeight₁ ((2 : ℚ) ^ n) = n * Real.log 2 := by
  rw [logHeight₁_pow]
  congr 1
  simpa using Rat.logHeight₁_natCast 2

theorem eq_zero_of_prime_lem_2 {x : ℚ} (h : ∀ q : ℕ, q.Prime → padicNorm q x ≤ 1)
    (hx : |x| < 1) :
    x = 0 := by
  have hden : x.den = 1 := by
    by_contra hd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
    haveI := Fact.mk hp
    have hnum : ¬ (p : ℤ) ∣ x.num := by
      intro hn
      have h2 := Nat.dvd_gcd (Int.natCast_dvd.1 hn) hpd
      rw [x.reduced.gcd_eq_one] at h2
      exact hp.not_dvd_one h2
    have hn1 : padicNorm p (x.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hnum
    have aux_sym_1538 : padicNorm p (x.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).2 hpd
    have aux_sym_6653 : 0 < padicNorm p (x.den : ℚ) := by
      rcases (padicNorm.nonneg (p := p) (x.den : ℚ)).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (padicNorm.zero_of_padicNorm_eq_zero h'.symm) (by exact_mod_cast x.den_nz)
    have h3 := h p hp
    rw [← Rat.num_div_den x, padicNorm.div, hn1, div_le_one aux_sym_6653] at h3
    linarith
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, x = z := ⟨x.num, (Rat.coe_int_num_of_den_eq_one hden).symm⟩
  have h3 : |z| < 1 := by exact_mod_cast hx
  have h4 : z = 0 := by rw [abs_lt] at h3; omega
  simp [h4]

theorem le_of_prime_lem_62 {M n q : ℕ} (hq : q.Prime) {x z : ℚ} (hz : z = 2 ^ n)
    (h : padicNorm q x ≤ ((if q ∣ M ∨ padicNorm q z = 1 then 1 else q : ℕ) : ℚ)) :
        padicNorm q (2 * x) ≤ 1 := by
  haveI := Fact.mk hq
  subst hz
  rw [padicNorm.mul]
  by_cases h2 : q = 2
  · subst h2
    have h_step_11716 : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
      have := padicNorm.padicNorm_p_of_prime (p := 2)
      exact_mod_cast this
    have hle : padicNorm 2 x ≤ 2 := h.trans (by split_ifs <;> norm_num)
    rw [h_step_11716]
    linarith
  · have hnd : ¬ q ∣ 2 ^ n := fun hd => h2
        ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow hd))
    have hu : padicNorm q ((2 : ℚ) ^ n) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) (2 ^ n)).2 hnd
      exact_mod_cast this
    have h2' : padicNorm q (2 : ℚ) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) 2).2
        (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd))
      exact_mod_cast this
    rw [if_pos (Or.inr hu), Nat.cast_one] at h
    rw [h2', one_mul]
    exact h

end AuxNs5428

open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 MvPolynomial Height aux_sym_5167.V.aux_sym_7037
open Fintype (card)

open AuxNs5428 in
theorem aux_lem_29267 : AuxNs5428 := by
  intro _ h_step_49945 h_step_50015 A m k M ρ C ι Φ _ _ y ξ t J aux_sym_3630 hA hk hM hξ hy aux_sym_5952 h_step_16697 h_step_40890
  classical
  have hJ1 : (1 : ℝ) ≤ J := le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))) aux_sym_5952
  set n : ℕ := ⌈J⌉₊ with hn
  have h_step_15334 : J ≤ n := Nat.le_ceil J
  have hn1 : (n : ℝ) < J + 1 := Nat.ceil_lt_add_one (by linarith)
  have h_step_11388 := Real.log_two_gt_d9
  have h_step_33162 := Real.log_two_lt_d9
  have aux_sym_4200 : Real.exp (J / 2) < (2 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2, Real.exp_lt_exp]
    nlinarith [mul_le_mul_of_nonneg_right h_step_15334 (le_of_lt (lt_trans (by norm_num) h_step_11388))]
  have h_step_32508 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have h_step_41257 : 2 ^ A ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAn : 2 ^ A + 1 ≤ 2 ^ (3 * A + 2) := by
    calc 2 ^ A + 1 ≤ 2 ^ A + 2 ^ A := Nat.add_le_add_left h_step_32508 _
      _ = 2 ^ (A + 1) := by ring
      _ ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcard : card (Option ι) + card (Option (Φ ⊕ Φ ⊕ Φ)) ≤ 3 * A + 2 := by
    simp only [Fintype.card_option, Fintype.card_sum]; omega
  have hsym : ∀ o, aux_sym_388 (2 ^ (3 * A + 2)) (mvpolyOptionDef_10 ξ o) := by
    have hX : aux_sym_388 (2 ^ A) (X none : MvPolynomial (Option ι) ℤ) :=
      AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 h_step_32508 (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _)
    have hC : aux_sym_388 (2 ^ A) (MvPolynomial.C 1 : MvPolynomial (Option ι) ℤ) :=
      AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    rintro (_ | i | i | i)
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 Nat.one_le_two_pow
        (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _)
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 h_step_41257
        (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 (hξ i) _)
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 hAn
          (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_33424 (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023
              (hξ i) _) hX)
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 hAn
          (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_33424 (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023
              (hξ i) _) hC)
  have aux_sym_9466 : (4 : ℝ) ≤ 2 ^ (3 * A + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_step_38742 : (2 : ℝ) ^ A ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_step_43670 : ∀ l, logHeight₁ (aux_sym_10946 (2 ^ n) y l) ≤ 2 ^ (3 * A + 2) * J := by
    rintro (_ | l)
    · show logHeight₁ ((2 : ℚ) ^ n) ≤ _
      rw [log_eq_lem_41]
      nlinarith [mul_le_mul_of_nonneg_left h_step_33162.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
        mul_le_mul_of_nonneg_right aux_sym_9466 (by linarith : (0 : ℝ) ≤ J)]
    · exact (hy l).trans (mul_le_mul_of_nonneg_right h_step_38742 (by linarith))
  rcases h_step_50015 (3 * A + 2) m k (Option ι) (Option (Φ ⊕ Φ ⊕ Φ)) (aux_sym_10946 (2 ^ n) y)
      (mvpolyOptionDef_10 ξ)
      (t.trans Function.Embedding.some) J hcard hk hsym h_step_43670 aux_sym_5952 with h_step_26619 | ⟨s, v, aux_sym_1427, hli, hfr⟩
  · exact Or.inl h_step_26619
  right
  have hsA : s ≤ A + 1 := by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at this
    omega
  have h_step_4685 : (0 : ℝ) < (ρ : ℝ) ^ k := lt_of_le_of_lt (by positivity) h_step_40890
  have h_step_36804 : 1 ≤ ρ := by
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_pow hk.ne'] at h_step_4685
      exact absurd h_step_4685 (lt_irrefl 0)
    · exact h0
  set R : ℕ := (A + 1) * ρ with hR
  have h_step_14080 : (4 * (R : ℚ)) < 2 ^ n := by
    have h : 4 * (R : ℝ) < (2 : ℝ) ^ n := by
      have : (R : ℝ) = (A + 1) * ρ := by rw [hR]; push_cast; ring
      rw [this]
      linarith [h_step_16697, aux_sym_4200]
    exact_mod_cast h
  set N : ℕ := 2 * (2 * R) + 1 with hN
  let h_step_13247 : (Fin s → ℚ) → Fin (C * N) := fun x =>
    finProdFinEquiv (aux_sym_3630 (fun l => (∑ a, x a • v a) (some l)),
      auxDef_5571 (2 * R) (x ⬝ᵥ mvpolyAevalDef_66 (aux_sym_10946 (2 ^ n) y) v (mvpolyOptionDef_10 ξ none)))
  have h_step_46996 : ((C * N : ℕ) : ℝ) * M * Real.exp (2 * J) < (ρ : ℝ) ^ s := by
    have h_step_21857 : (ρ : ℝ) ^ k ≤ (ρ : ℝ) ^ s := pow_le_pow_right₀ (by exact_mod_cast h_step_36804) aux_sym_1427
    have : ((C * N : ℕ) : ℝ) = C * (4 * ((A + 1) * ρ) + 1) := by rw [hN, hR]; push_cast; ring
    rw [this]
    linarith
  obtain ⟨x, x', aux_sym_8036, hcol, aux_sym_7917, aux_sym_5417⟩ :=
      h_step_49945 s {o // aeval (aux_sym_10946 (2 ^ n) y) (mvpolyOptionDef_10 ξ o) ≠ 0}
      (fun o => aeval (aux_sym_10946 (2 ^ n) y) (mvpolyOptionDef_10 ξ o.1))
      (fun o => mvpolyAevalDef_66 (aux_sym_10946 (2 ^ n) y) v (mvpolyOptionDef_10 ξ o.1)) (2 * J) M ρ
      (C * N) h_step_13247 (fun o => o.2) hM hfr h_step_46996
  set X₁ : Option ι → ℚ := ∑ a, x a • v a with hX₁
  set X₂ : Option ι → ℚ := ∑ a, x' a • v a with hX₂
  set W : Option ι → ℚ := ∑ a, (x - x') a • v a with hW
  have h_step_50407 : W = X₁ - X₂ := by
    simp only [hW, hX₁, hX₂, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have h_step_30850 : W ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.1 hli (x - x') h0
    exact aux_sym_8036 (sub_eq_zero.1 (funext fun a => by simpa using this a))
  have h_step_16059 : aux_sym_3630 (fun l => X₁ (some l)) = aux_sym_3630 (fun l => X₂ (some l)) ∧
      auxDef_5571 (2 * R) (x ⬝ᵥ mvpolyAevalDef_66 (aux_sym_10946 (2 ^ n) y) v (mvpolyOptionDef_10 ξ none)) =
        auxDef_5571 (2 * R) (x' ⬝ᵥ mvpolyAevalDef_66 (aux_sym_10946 (2 ^ n) y) v (mvpolyOptionDef_10 ξ none)) :=
    Prod.mk.inj (finProdFinEquiv.injective hcol)
  have h_step_9116 : ∀ P, (x - x') ⬝ᵥ mvpolyAevalDef_66 (aux_sym_10946 (2 ^ n) y) v P =
      aux_sym_6637 (aux_sym_10946 (2 ^ n) y) W P / aeval (aux_sym_10946 (2 ^ n) y) P :=
    fun P => aeval_sum_eq_of_mvpoly_lem_5 _ _ (x - x') P
  have h_step_2664 : (s : ℚ) * ρ ≤ (R : ℚ) := by
    rw [hR]; push_cast; gcongr; exact_mod_cast hsA
  have hbd' : ∀ o, aeval (aux_sym_10946 (2 ^ n) y) (mvpolyOptionDef_10 ξ o) ≠ 0 →
      |x ⬝ᵥ mvpolyAevalDef_66 (aux_sym_10946 (2 ^ n) y) v (mvpolyOptionDef_10 ξ o)| ≤ R ∧
      |x' ⬝ᵥ mvpolyAevalDef_66 (aux_sym_10946 (2 ^ n) y) v (mvpolyOptionDef_10 ξ o)| ≤ R := by
    intro o ho
    have h := aux_sym_7917 ⟨o, ho⟩
    exact ⟨h.1.trans h_step_2664, h.2.trans h_step_2664⟩
  have h_step_14686 : ∀ o, aeval (aux_sym_10946 (2 ^ n) y) (mvpolyOptionDef_10 ξ o) ≠ 0 →
      |aux_sym_6637 (aux_sym_10946 (2 ^ n) y) X₁ (mvpolyOptionDef_10 ξ o)| ≤
          R * |aeval (aux_sym_10946 (2 ^ n) y) (mvpolyOptionDef_10 ξ o)| ∧
      |aux_sym_6637 (aux_sym_10946 (2 ^ n) y) X₂ (mvpolyOptionDef_10 ξ o)| ≤
          R * |aeval (aux_sym_10946 (2 ^ n) y) (mvpolyOptionDef_10 ξ o)| := by
    intro o ho
    have h := hbd' o ho
    rw [aeval_sum_eq_of_mvpoly_lem_5, aeval_sum_eq_of_mvpoly_lem_5, abs_div, abs_div,
      div_le_iff₀ (abs_pos.2 ho), div_le_iff₀ (abs_pos.2 ho)] at h
    exact h
  have h_step_22923 : ∀ o, aeval (aux_sym_10946 (2 ^ n) y) (mvpolyOptionDef_10 ξ o) ≠ 0 → ∀ q : ℕ, q.Prime →
      padicNorm q ((x - x') ⬝ᵥ mvpolyAevalDef_66 (aux_sym_10946 (2 ^ n) y) v (mvpolyOptionDef_10 ξ o)) ≤
        ((if q ∣ M ∨ padicNorm q (aeval (aux_sym_10946 (2 ^ n) y) (mvpolyOptionDef_10 ξ o)) =
            1 then 1 else q : ℕ) : ℚ) :=
    fun o ho q hq => aux_sym_5417 ⟨o, ho⟩ q hq
  have aux_sym_6647 : ∀ o, aeval (aux_sym_10946 (2 ^ n) y) (mvpolyOptionDef_10 ξ o) = 2 ^ n →
      |2 * ((x - x') ⬝ᵥ mvpolyAevalDef_66 (aux_sym_10946 (2 ^ n) y) v (mvpolyOptionDef_10 ξ o))| < 1 →
      (x - x') ⬝ᵥ mvpolyAevalDef_66 (aux_sym_10946 (2 ^ n) y) v (mvpolyOptionDef_10 ξ o) = 0 := by
    intro o aux_sym_6589 h_step_41736
    have ho : aeval (aux_sym_10946 (2 ^ n) y) (mvpolyOptionDef_10 ξ o) ≠ 0 := by rw [aux_sym_6589]; positivity
    have := eq_zero_of_prime_lem_2 (fun q hq =>
        le_of_prime_lem_62 hq aux_sym_6589 (h_step_22923 o ho q hq)) h_step_41736
    linarith
  have h_step_2295 : W none = 0 := by
    have aux_sym_1189 : aeval (aux_sym_10946 (2 ^ n) y) (mvpolyOptionDef_10 ξ none) ≠ 0 := by
      rw [aeval_eq_of_mvpoly_lem_55]; positivity
    have hb := hbd' none aux_sym_1189
    have h_step_18966 := aux_sym_2335.aux_sym_6477.aux_lt_lem_109 (c := 2) (B := (R : ℚ))
      (K := 2 * R) (by norm_num) (le_of_eq (by push_cast; ring)) hb.1 hb.2
      (congrArg Fin.val h_step_16059.2)
    have h0 := aux_sym_6647 none (aeval_eq_of_mvpoly_lem_55 _ y ξ) (by
      rw [sub_dotProduct, abs_mul, abs_two]
      linarith)
    rw [h_step_9116, eq_of_mvpoly_option_lem_18, aeval_eq_of_mvpoly_lem_55] at h0
    exact (div_eq_zero_iff.1 h0).resolve_right (by positivity)
  have h_step_46400 : W ∘ some = X₁ ∘ some - X₂ ∘ some := by rw [h_step_50407]; rfl
  have hD : ∀ i, aeval y (ξ i) = 0 → aux_sym_6637 y (W ∘ some) (ξ i) = 0 := by
    intro i h0
    have hv1 : aeval (aux_sym_10946 (2 ^ n) y)
        (mvpolyOptionDef_10 ξ (some (Sum.inr (Sum.inr i)))) = 1 := by
      rw [aeval_eq_of_mvpoly_lem_28, h0, zero_add]
    have hb := h_step_14686 _ (by rw [hv1]; exact one_ne_zero)
    rw [hv1, of_mvpoly_option_lem_22, of_mvpoly_option_lem_22, abs_one, mul_one] at hb
    have aux_sym_8433 : |aux_sym_6637 y (W ∘ some) (ξ i)| ≤ 2 * R := by
      rw [h_step_46400, eq_of_mvpoly_lem_105]
      have h1 := abs_le.1 hb.1
      have h2 := abs_le.1 hb.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hvu : aeval (aux_sym_10946 (2 ^ n) y) (mvpolyOptionDef_10 ξ (some (Sum.inr (Sum.inl i)))) =
        2 ^ n := by
      rw [aeval_eq_of_mvpoly_lem_146, h0, zero_add]
    have hz := aux_sym_6647 _ hvu (by
      rw [h_step_9116, hvu, of_mvpoly_option_lem_10, h_step_2295, add_zero, abs_mul, abs_two, abs_div,
        abs_of_pos (by positivity : (0 : ℚ) < 2 ^ n)]
      rw [show 2 * (|aux_sym_6637 y (W ∘ some) (ξ i)| / 2 ^ n) =
          2 * |aux_sym_6637 y (W ∘ some) (ξ i)| / 2 ^ n by ring,
        div_lt_one (by positivity)]
      linarith)
    rw [h_step_9116, hvu, of_mvpoly_option_lem_10, h_step_2295, add_zero] at hz
    exact (div_eq_zero_iff.1 hz).resolve_right (by positivity)
  have hsome : (fun l => X₁ (some l)) - (fun l => X₂ (some l)) = W ∘ some := by rw [h_step_50407]; rfl
  refine ⟨fun l => X₁ (some l), fun l => X₂ (some l), ?_, h_step_16059.1, fun i => ⟨?_, fun hi => ?_⟩⟩
  · intro h
    apply h_step_30850
    funext o
    rcases o with _ | l
    · exact h_step_2295
    · have hl := congrFun h l
      show W (some l) = 0
      rw [h_step_50407, Pi.sub_apply]
      exact sub_eq_zero.2 hl
  · intro q hq
    rw [hsome]
    by_cases h0 : aeval y (ξ i) = 0
    · rw [hD i h0, h0]
      simp
    · haveI := Fact.mk hq
      have aux_sym_6589 := aeval_eq_of_mvpoly_lem_126 (2 ^ n) y ξ i
      have h := h_step_22923 (some (Sum.inl i)) (by rw [aux_sym_6589]; exact h0) q hq
      rw [h_step_9116, aux_sym_6589, eq_of_mvpoly_option_lem_8] at h
      rw [show aux_sym_6637 y (W ∘ some) (ξ i) =
          aeval y (ξ i) * (aux_sym_6637 y (W ∘ some) (ξ i) / aeval y (ξ i)) by
        field_simp, padicNorm.mul]
      exact mul_le_mul_of_nonneg_left h (padicNorm.nonneg _)
  · have aux_sym_6589 := aeval_eq_of_mvpoly_lem_126 (2 ^ n) y ξ i
    have hb := h_step_14686 (some (Sum.inl i)) (by rw [aux_sym_6589]; exact hi)
    rw [aux_sym_6589, eq_of_mvpoly_option_lem_8, eq_of_mvpoly_option_lem_8] at hb
    exact hb

end aux_sym_4781.aux_sym_2335.AuxStruct14

end
