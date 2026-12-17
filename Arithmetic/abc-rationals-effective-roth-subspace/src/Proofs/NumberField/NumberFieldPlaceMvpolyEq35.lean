import Proofs.NumberField.NumberFieldMvpolyPoly119
import Proofs.Computability.ComputableLe8
import Proofs.NumberField.NumberFieldPlacePolyLe26

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs609
open aux_sym_5167.V.AuxNs5038.AuxNs609
namespace AuxNs879
open _root_.NumberField MvPolynomial aux_sym_5167.V.aux_sym_7037

section Algebra
variable {F : Type} [Field F] [CharZero F]

theorem aeval_eq_of_mvpoly_lem_171 {ι : Type} (e : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (fun i => (e i : F)) f = ((aeval e f : ℚ) : F) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem eq_of_mvpoly_lem_254 {ι : Type} [Fintype ι] (e v : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aux_sym_6637 (fun i => (e i : F)) (fun i => (v i : F)) f = ((aux_sym_6637 e v f : ℚ) : F) := by
  simp only [aux_sym_6637, aeval_eq_of_mvpoly_lem_171, Rat.cast_sum, Rat.cast_mul]

theorem aeval_le_of_mvpoly_lem_18 (w : AbsoluteValue F ℝ) {p n : ℕ}
    (aux_sym_1515 : ∀ t : ℚ, w (t : F) = ((padicNorm p t : ℚ) : ℝ) ^ n) {ι : Type} [Fintype ι] (e v : ι → ℚ)
    (f : MvPolynomial ι ℤ) {c : ℚ} (hc : 0 ≤ c)
        (h : padicNorm p (aux_sym_6637 e v f) ≤ padicNorm p (aeval e f) * c) :
    w (aux_sym_6637 (fun i => (e i : F)) (fun i => (v i : F)) f) ≤ (c : ℝ) ^ n * w
        (aeval (fun i => (e i : F)) f) := by
  rw [eq_of_mvpoly_lem_254, aeval_eq_of_mvpoly_lem_171, aux_sym_1515, aux_sym_1515, ← mul_pow]
  refine pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) ?_ n
  rw [mul_comm]
  exact_mod_cast h

end Algebra

theorem aux_eq_lem_2450 {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a : ι) : aux_sym_6637 y u
    (X a) = u a := by
  classical
  simp [aux_sym_6637, pderiv_X, Pi.single_apply]

theorem aux_eq_lem_7076 {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a b : ι) :
    aux_sym_6637 y u (X a - X b) = u a - u b := by
  rw [← aux_eq_lem_2450 y u a, ← aux_eq_lem_2450 y u b]
  simp only [aux_sym_6637, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem aux_eq_lem_587 {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (i : ι) :
    aux_sym_6637 y u (C 1 + X i) = u i := by
  rw [← aux_eq_lem_2450 y u i]
  simp only [aux_sym_6637, map_add, pderiv_C, zero_add]

theorem aux_sym_6714 (aux_sym_8186 : AuxNs3435) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_sym_8186 σ σ g g' P P).1 h hP

theorem mvpoly_lem_226 (aux_sym_8186 : AuxNs3435) {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_sym_8186 σ σ 0 0 0 0).2.2.1 i

theorem mvpoly_lem_105 (aux_sym_8186 : AuxNs3435) {σ : Type} (i j : σ) : aux_sym_388 2
    (X i - X j : MvPolynomial σ ℤ) := by
  rw [sub_eq_add_neg]
  exact (aux_sym_8186 σ σ 1 1 (X i) (-X j)).2.2.2.2.2.1 (mvpoly_lem_226 aux_sym_8186 i)
      ((aux_sym_8186 σ σ 1 1 (X j) 0).2.2.2.2.1 (mvpoly_lem_226 aux_sym_8186 j))

theorem mvpoly_lem_160 (aux_sym_8186 : AuxNs3435) {σ : Type} (i : σ) : aux_sym_388 2
    (C 1 + X i : MvPolynomial σ ℤ) :=
  (aux_sym_8186 σ σ 1 1 (C 1) (X i)).2.2.2.2.2.1 ((aux_sym_8186 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num))
      (mvpoly_lem_226 aux_sym_8186 i)

theorem aux_decl_373 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : G (g + 2) ≤ G' g ∧ G (g + 2) * G
    (g + 2) ≤ G' g := by
  have h1 : g + 2 ≤ G^[1] g := by simpa using h.1.aux_le_lem_2123 g
  have h2 : G (g + 2) ≤ G^[2] g := h.1.aux_le_lem_6 h1
  exact ⟨h.le h2 (by norm_num), h.le (h.1.aux_sym_351 h2 h2) (by norm_num)⟩

theorem aux_lem_20107 (B : ℕ) : ∀ k : ℕ, B.factorial ^ k ∣ (k * B).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, add_one_mul]
    exact (mul_dvd_mul_right (aux_lem_20107 B k) _).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem aux_lem_12513 {F : Type} [Field F] {d : ℕ} (z : Fin d → F)
    (hz : ∀ b, IsIntegral ℤ (z b)) (i : Fin d) :
    IsIntegral ℤ (AuxNs609.aux_decl_325 z i) := by
  have h : (∏ a, (Polynomial.X - Polynomial.C (z a))) =
      (∏ a, (Polynomial.X - Polynomial.C (⟨z a, hz a⟩ : integralClosure ℤ F))).map
        (algebraMap (integralClosure ℤ F) F) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] <;> rfl
  rw [AuxNs609.aux_decl_325, h, Polynomial.coeff_map]
  exact (Polynomial.coeff _ _ : integralClosure ℤ F).2

end aux_sym_4781.aux_sym_2335.AuxNs609.AuxNs879

namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs609
open aux_sym_5167.V.AuxNs5038.AuxNs609
open _root_.NumberField MvPolynomial aux_sym_5167.V.aux_sym_7037
    aux_sym_4781.aux_sym_2335.AuxNs609.AuxNs879

theorem aux_lem_14850 : AuxNs609.AuxNs879 := by
  intro aux_sym_8186 aux_sym_7738 radical aux_sym_939 strict G G' hG speed g d m F _ _ τ z R e v a aux_sym_4448 hinj hint
      h_step_3470 he aux_sym_6589 h_step_9325
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at aux_sym_6589
  have h_step_29591 : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← h_step_29591]
  obtain ⟨h_step_50523, h_step_45557⟩ := aux_decl_373 hG g
  have aux_sym_5852 : g + 2 + 2 ≤ G (g + 2) := hG.1.aux_le_lem_2123 _
  have hB0 : 0 < G (g + 2) := by omega
  obtain ⟨h_step_31521, aux_sym_9502, hw, -⟩ := aux_sym_7738 F
  apply AuxNs2405.AuxNs330.of_place_lem_11
  intro w
  obtain ⟨hn, aux_sym_1515, -, -⟩ := hw w
  obtain ⟨p, h_step_38512⟩ : ∃ p, h_step_31521 w = p := ⟨_, rfl⟩
  rw [h_step_38512] at aux_sym_1515
  have := Fact.mk p.2
  have h_step_41110 : ∀ k : ℕ, w (k : F) ≤ 1 := fun k => by
    simpa using AuxNs2405.AuxNs330.aux_le_lem_3261 (F := F) aux_sym_1515 (padicNorm.of_nat (p := (p
        : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (G' g).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (aux_sym_939 _ hB0).2 F w.1 hw1
    have h_step_32359 : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ aux_sym_9502 w := aux_sym_1515
    have hΛ : ∀ f, aux_sym_388 (G (g + 2)) f →
        w.1 (aux_sym_6637 (AuxNs609.aux_decl_325 z) (AuxNs609.aux_sym_1606 z β) f) ≤ ((1 : ℚ) : ℝ) ^ aux_sym_9502 w * w.1
            (aeval (AuxNs609.aux_decl_325 z) f) := by
      intro f hf
      rw [he, aux_sym_6589]
      have h := h_step_9325 f (aux_sym_6714 aux_sym_8186 h_step_50523 hf) p p.2
      rw [if_pos (Or.inl hA)] at h
      exact aeval_le_of_mvpoly_lem_18 w.1 h_step_32359 e v f zero_le_one h
    have hs := speed (g + 2) d F w.1 _ _ z β (X a) 1 (by omega)
        (aux_sym_6714 aux_sym_8186 (by omega) (mvpoly_lem_226 aux_sym_8186 a)) hT
      hinj (by positivity) hΛ (by rw [one_mul, aeval_X]; exact
                                    AuxNs2405.AuxNs330.aux_le_lem_8623 (hint a) w)
    rw [one_mul, aux_eq_lem_2450, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := (aux_lem_20107 (G (g + 2)) (G (g + 2))).trans
        (Nat.factorial_dvd_factorial h_step_45557)
    have heq : ((G' g).factorial : F) * β a =
        (c : F) * (((G (g + 2)).factorial : F) ^ G (g + 2) * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (h_step_41110 c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have aux_sym_6094 : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have h_step_13302 : ¬ (p : ℕ) ∣ (G' g).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using AuxNs2405.AuxNs330.aux_lt_lem_998 (F := F) aux_sym_1515 hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have aux_sym_3246 : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 → w'
      ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
    intro w' hw'
    rw [← h_step_29591]
    obtain ⟨hn', h_step_34727, -, -⟩ := hw w'
    have hq' : h_step_31521 w' = p := by
      by_contra aux_sym_8036
      have := Fact.mk (h_step_31521 w').2
      have h1 := h_step_34727 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_of_prime_of_ne (fun h => aux_sym_8036 (Subtype.ext h))] at h1
      simp only [Rat.cast_natCast, Rat.cast_one, one_pow] at h1
      rw [h1] at hw'
      exact lt_irrefl _ hw'
    rw [hq'] at h_step_34727
    have aux_sym_1930 : aux_sym_9502 w' ≠ 0 := hn'.ne'
    have hv' : ∀ t : ℚ, w'.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ aux_sym_9502 w' := h_step_34727
    have hw1 : IsNonarchimedean w'.1 := fun x y => FinitePlace.add_le w' x y
    have h_step_25630 : ∀ k : ℕ, k ∣ (G' g).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => h_step_13302 (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ G' g → w'.1 (k : F) = 1 := fun k hk h_step_47642 =>
      h_step_25630 k (Nat.dvd_factorial hk h_step_47642)
    have aux_sym_9572 : AuxNs609.AuxNs5212 w'.1 (G (g + 2)) 1 := by
      have hT := (aux_sym_939 _ hB0).2 F w'.1 hw1
      rwa [h_step_25630 _ (Nat.factorial_dvd_factorial h_step_50523)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ aux_sym_9502 w' with h_step_35466
    have h_step_24673 : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ f, aux_sym_388 (G (g + 2)) f →
        w'.1 (aux_sym_6637 (AuxNs609.aux_decl_325 z) (AuxNs609.aux_sym_1606 z β) f) ≤ Λ * w'.1 (aeval (AuxNs609.aux_decl_325 z) f) := by
      intro f hf
      rw [he, aux_sym_6589]
      have h := h_step_9325 f (aux_sym_6714 aux_sym_8186 h_step_50523 hf) p p.2
      refine aeval_le_of_mvpoly_lem_18 w'.1 hv' e v f (by positivity) (h.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (padicNorm.nonneg _)
      split_ifs
      · exact_mod_cast p.2.one_lt.le
      · exact le_rfl
    have hdiff : ∀ a₁ b₁, w'.1 (β a₁ - β b₁) ≤ Λ * w'.1 (z a₁ - z b₁) := by
      intro a₁ b₁
      by_cases hab : a₁ = b₁
      · subst hab
        simp
      have hz : z a₁ - z b₁ ≠ 0 := sub_ne_zero.2 (hinj.ne hab)
      have hs := speed (g + 2) d F w'.1 1 Λ z β (X a₁ - X b₁) (z a₁ - z b₁)⁻¹ (by omega)
        (aux_sym_6714 aux_sym_8186 (by omega) (mvpoly_lem_105 aux_sym_8186 a₁ b₁)) aux_sym_9572 hinj h_step_24673.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, aux_eq_lem_7076, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := aux_lem_12513 z hint i
        rwa [he] at h
      have h := AuxNs2405.AuxNs330.aux_le_lem_8623 hc w'
      rw [h_step_34727] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) aux_sym_1930).1 h
    have h_step_48648 : ∀ i, w'.1 (AuxNs609.aux_sym_1606 z β i) ≤ 1 := by
      intro i
      rw [aux_sym_6589]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have h_step_41242 : padicNorm (p : ℕ) (v i) ≤ 1 := by
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · have h := h_step_9325 (X i) (aux_sym_6714 aux_sym_8186 (by omega) (mvpoly_lem_226 aux_sym_8186 i)) p p.2
          rw [if_pos (Or.inr (by simpa using h1))] at h
          simpa [aux_eq_lem_2450, h1] using h
        · have hlt : padicNorm (p : ℕ) (e i) < 1 := lt_of_le_of_ne (he1 i) h1
          have h_step_17385 : padicNorm (p : ℕ) (1 + e i) = 1 := by
            rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact (ne_of_lt hlt).symm),
                padicNorm.one]
            exact max_eq_left hlt.le
          have h := h_step_9325 (C 1 + X i)
              (aux_sym_6714 aux_sym_8186 (by omega) (mvpoly_lem_160 aux_sym_8186 i)) p p.2
          have aux_sym_398 : aeval e (C 1 + X i : MvPolynomial (Fin d) ℤ) = 1 + e i := by simp
          rw [aux_sym_398, if_pos (Or.inr h_step_17385), h_step_17385, aux_eq_lem_587] at h
          simpa using h
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h_step_41242)
    have aux_sym_1386 : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) aux_sym_1930
    have hlt := strict F w'.1 d Λ z β hw1 aux_sym_1386 (fun k hk aux_sym_5302 => hunit k hk (by omega))
      (fun b => AuxNs2405.AuxNs330.aux_le_lem_8623 (hint b) w') h_step_48648 hdiff a
    have h_step_21730 : w' ((p : ℕ) : F) = Λ⁻¹ := by
      have h := h_step_34727 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_p_of_prime] at h
      rw [h_step_35466]
      simpa using h
    rw [map_mul, h_step_21730]
    exact (inv_mul_lt_iff₀ h_step_24673).2 (by rw [mul_one]; exact hlt)
  have hle := radical F τ m p (z a) R h_step_3470 p.2 aux_sym_6094 aux_sym_3246 w hwp
  rw [← h_step_29591] at hle
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg w _) (h_step_41110 _)).trans hle

end aux_sym_4781.aux_sym_2335.AuxNs609
