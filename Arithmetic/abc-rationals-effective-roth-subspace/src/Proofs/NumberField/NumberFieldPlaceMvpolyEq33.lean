import Proofs.NumberField.NumberFieldMvpolyPoly113
import Proofs.NumberField.NumberFieldPlacePolyLe26
import Proofs.NumberField.NumberFieldPlaceMvpolyEq35

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxStruct14.AuxNs5520
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 MvPolynomial aux_sym_5167.V.AuxNs5038.AuxNs609

theorem aux_eq_lem_200 {d : ℕ} (a : Fin d) :
    (∑ b, C ((Pi.single a (1 : ℤ) : Fin d → ℤ) b) * X b : MvPolynomial (Fin d) ℤ) = X a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, map_one, one_mul]

theorem of_mvpoly_lem_259 {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ} (h : mvpolySumDef_33 B 1 ξ)
    (a : Fin d) :
    auxDef_11063 B ξ (X a) := by
  have hd := h.2 (Pi.single a 1) fun b => by
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [Pi.single_eq_of_ne hb]
  rwa [aux_eq_lem_200] at hd

theorem of_mvpoly_lem_311 {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ}
    (h : mvpolySumDef_33 B 1 ξ)
    {a b : Fin d} (hab : a ≠ b) : auxDef_11063 B ξ (X a - X b) := by
  have hd := h.2 (Pi.single a 1 - Pi.single b 1) fun c => by
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hab
    · norm_num
    · norm_num
    · norm_num
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, aux_eq_lem_200] at hd
  exact hd

theorem le_of_prime_lem_51 {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (h : padicNorm p x < 1) :
    padicNorm p x * p ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h ⊢
  have aux_sym_6589 : -padicValRat p x < 0 := (zpow_lt_one_iff_right₀ hp1).1 h
  calc (p : ℚ) ^ (-padicValRat p x) * p = (p : ℚ) ^ (-padicValRat p x + 1) :=
        (zpow_add_one₀ (by positivity) _).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)

end aux_sym_4781.aux_sym_2335.AuxStruct14.AuxNs5520

namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 _root_.NumberField MvPolynomial aux_sym_5167.V.AuxNs5038.AuxNs609
  aux_sym_2335.AuxStruct14.AuxNs5520

theorem aux_lem_25471 : AuxNs5520 := by
  intro aux_sym_7738 radical aux_sym_939 strict B d m F Φ _ _ τ z R e v a ξ h_step_33835 hDL hinj hint h_step_3470 he aux_sym_6589 h_step_9325
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at aux_sym_6589
  have h_step_29591 : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← h_step_29591]
  have hB0 : 0 < B := lt_of_lt_of_le a.pos h_step_33835
  have h_step_45557 : B ≤ B * B := Nat.le_mul_self B
  obtain ⟨h_step_31521, aux_sym_9502, hw, -⟩ := aux_sym_7738 F
  apply AuxNs2405.AuxNs330.of_place_lem_11
  intro w
  obtain ⟨hn, aux_sym_1515, -, -⟩ := hw w
  obtain ⟨p, h_step_38512⟩ : ∃ p, h_step_31521 w = p := ⟨_, rfl⟩
  rw [h_step_38512] at aux_sym_1515
  have := Fact.mk p.2
  have h_step_41110 : ∀ k : ℕ, w (k : F) ≤ 1 := fun k =>
    by simpa using AuxNs2405.AuxNs330.aux_le_lem_3261 (F := F) aux_sym_1515
         (padicNorm.of_nat (p := (p : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (B * B).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (aux_sym_939 B hB0).2 F w.1 hw1
    have h_step_32359 : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ aux_sym_9502 w := aux_sym_1515
    have hΛ : ∀ i, w.1 (aux_sym_6637 (aux_decl_325 z) (aux_sym_1606 z β) (ξ i)) ≤
        ((1 : ℚ) : ℝ) ^ aux_sym_9502 w * w.1 (aeval (aux_decl_325 z) (ξ i)) := by
      intro i
      rw [he, aux_sym_6589]
      have h := h_step_9325 i p p.2
      rw [if_pos (Or.inl hA)] at h
      exact aux_sym_2335.AuxNs609.AuxNs879.aeval_le_of_mvpoly_lem_18 w.1 h_step_32359 e v (ξ i) zero_le_one h
    have hs := AuxNs5520.of_mvpoly_lem_259 hDL a F w.1 _ _ z β 1 hT hinj (by positivity) hΛ
      (by rw [one_mul, aeval_X]; exact AuxNs2405.AuxNs330.aux_le_lem_8623 (hint a) w)
    rw [one_mul, aux_sym_2335.AuxNs609.AuxNs879.aux_eq_lem_2450, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := aux_sym_2335.AuxNs609.AuxNs879.aux_lem_20107 B B
    have heq : ((B * B).factorial : F) * β a = (c : F) * ((B.factorial : F) ^ B * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (h_step_41110 c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have aux_sym_6094 : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have h_step_13302 : ¬ (p : ℕ) ∣ (B * B).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using AuxNs2405.AuxNs330.aux_lt_lem_998 (F := F) aux_sym_1515 hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have aux_sym_3246 : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 →
      w' ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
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
    have h_step_25630 : ∀ k : ℕ, k ∣ (B * B).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => h_step_13302 (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ B * B → w'.1 (k : F) = 1 := fun k hk h_step_47642 =>
      h_step_25630 k (Nat.dvd_factorial hk h_step_47642)
    have aux_sym_9572 : AuxNs5212 w'.1 B 1 := by
      have hT := (aux_sym_939 B hB0).2 F w'.1 hw1
      rwa [h_step_25630 _ (Nat.factorial_dvd_factorial h_step_45557)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ aux_sym_9502 w' with h_step_35466
    have h_step_24673 : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ i, w'.1 (aux_sym_6637 (aux_decl_325 z) (aux_sym_1606 z β) (ξ i)) ≤
        Λ * w'.1 (aeval (aux_decl_325 z) (ξ i)) := by
      intro i
      rw [he, aux_sym_6589]
      have h := h_step_9325 i p p.2
      refine aux_sym_2335.AuxNs609.AuxNs879.aeval_le_of_mvpoly_lem_18 w'.1 hv' e v (ξ i)
          (by positivity) (h.trans ?_)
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
      have hs := AuxNs5520.of_mvpoly_lem_311 hDL hab F w'.1 1 Λ z β (z a₁ - z b₁)⁻¹ aux_sym_9572 hinj
          h_step_24673.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, aux_sym_2335.AuxNs609.AuxNs879.aux_eq_lem_7076, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := aux_sym_2335.AuxNs609.AuxNs879.aux_lem_12513 z hint i
        rwa [he] at h
      have h := AuxNs2405.AuxNs330.aux_le_lem_8623 hc w'
      rw [h_step_34727] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) aux_sym_1930).1 h
    have h_step_48648 : ∀ i, w'.1 (aux_sym_1606 z β i) ≤ 1 := by
      intro i
      rw [aux_sym_6589]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have h_step_41242 : padicNorm (p : ℕ) (v i) ≤ 1 := by
        obtain ⟨j, hj⟩ := hDL.1 i
        have h := h_step_9325 j p p.2
        rw [hj, aux_sym_2335.AuxNs609.AuxNs879.aux_eq_lem_2450, aeval_X] at h
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · rw [if_pos (Or.inr h1), h1] at h
          simpa using h
        · rw [if_neg (fun h2 => h2.elim hA h1)] at h
          exact h.trans (AuxNs5520.le_of_prime_lem_51 (lt_of_le_of_ne (he1 i) h1))
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h_step_41242)
    have aux_sym_1386 : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) aux_sym_1930
    have hlt := strict F w'.1 d Λ z β hw1 aux_sym_1386
        (fun k hk aux_sym_5302 => hunit k hk ((aux_sym_5302.trans h_step_33835).trans h_step_45557))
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

end aux_sym_4781.aux_sym_2335.AuxStruct14
