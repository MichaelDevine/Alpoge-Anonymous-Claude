module
public import Proofs.MvPolynomial.MvpolyPrimeLog6
public import Proofs.MvPolynomial.MvpolyLogSqrtLe
public import Proofs.MvPolynomial.MvpolyComputableCard

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191

theorem aux_le_lem_3318 (n d t : ℕ) :
    n ≤ auxDef_1964 n d t ∧ 3 ≤ auxDef_1964 n d t ∧ 2 * auxDef_4531 n d t ^ 2 + 7 ≤ auxDef_1964 n d t := by
  have h : n ≤ auxDef_8466 n d t := by
    unfold auxDef_8466 aux_sym_2643
    generalize aux_decl_936 (2 * (n - 1)) (auxDef_12719 n d t) = a
    generalize auxDef_5366 n d t = b
    generalize auxDef_12719 n d t = c
    omega
  unfold auxDef_1964
  generalize auxDef_4531 n d t ^ 2 = a
  generalize auxDef_8466 n d t = b at h ⊢
  generalize (d + 2 * auxDef_11119 d t + 2) ^ 8 = c
  refine ⟨?_, by omega, by omega⟩
  nlinarith

theorem card_le_lem_228 (n d t : ℕ) :
    Fintype.card (auxDef_7383 (auxDef_4531 n d t ^ 2 + 1)) ≤ auxDef_1964 n d t ∧
      Fintype.card (auxDef_9981 (auxDef_4531 n d t ^ 2 + 1)) ≤ auxDef_1964 n d t ∧
      Fintype.card (auxDef_9974 (auxDef_4531 n d t ^ 2 + 1)) ≤ auxDef_1964 n d t := by
  have hk := (aux_le_lem_3318 n d t).2.2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  generalize auxDef_4531 n d t ^ 2 = a at hk ⊢
  omega

theorem of_mvpoly_lem_301 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : mvpolyLogDef n d κ β' C F) : mvpolyLogDef n d κ β C F := by
  intro x y hxy hm hH
  have hL := log_le_of_mvpoly_lem F
  have h0 : 0 ≤ Real.log (auxDef_10087 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem of_mvpoly_lem_231 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : mvpolyPrimeLogDef_4 n d κ β' C F) : mvpolyPrimeLogDef_4 n d κ β C F := by
  intro S hS x y hxy hm hH
  have hL := log_le_of_mvpoly_lem F
  have h0 : 0 ≤ Real.log (auxDef_10087 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h S hS x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem of_mvpoly_lem_26 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : mvpolyPrimeLogDef_7 n d κ β' C F) : mvpolyPrimeLogDef_7 n d κ β C F := by
  intro S hS x y hxy hm h_step_50624
  rcases h S hS x y hxy hm h_step_50624 with h1 | h1
  · exact Or.inl h1
  · by_cases hH : C * (1 + Real.log (aux_sym_9593 F)) ≤ Real.log (auxDef_10087 x y)
    · have hL := log_le_of_mvpoly_lem F
      have h0 : 0 ≤ Real.log (auxDef_10087 x y) := le_trans (mul_nonneg hC (by linarith)) hH
      exact Or.inr (by nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0])
    · exact Or.inl (not_le.mp hH)

theorem of_mvpoly_lem_466 {n d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 1 ≤ C)
    (hneg : (d : ℝ) - κ - 2 * β < 0) : mvpolyLogDef n d κ β C F := by
  intro x y _ _ hH
  have hL := log_le_of_mvpoly_lem F
  have h0 : 0 < Real.log (auxDef_10087 x y) := by nlinarith
  have hN : 0 ≤ logSumDef_13 (n - 1) (aux_sym_2598 F x y) := Finset.sum_nonneg fun l hl =>
    mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le))
  nlinarith [mul_neg_of_neg_of_pos hneg h0]

theorem aux_lem_12280 {C : ℕ → ℕ → ℕ → ℕ} (h : mvpolyDef_86 C) : mvpolyDef_40 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => of_mvpoly_lem_301 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem aux_lem_28448 {C : ℕ → ℕ → ℕ → ℕ} (h : mvpolyDef_65 C) : mvpolyDef_346 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => of_mvpoly_lem_231 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem aux_lem_9293 {C : ℕ → ℕ → ℕ → ℕ} (h : mvpolyDef_38 C) : mvpolyDef_353 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => of_mvpoly_lem_26 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem aux_lem_22385 {C : ℕ → ℕ → ℕ} (h : RidoutWithInternal C) : auxDef_10240 := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα S hS x y hx hy hxy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (h d t hd f hf hirr α hα S hS x y hx hy hxy hY)

theorem aux_lem_12426 {C : ℕ → ℕ} (h : auxDef_11247 C) : auxDef_630 := by
  intro ε hε
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C t, fun a b c ha hb hab hc hC => ?_⟩
  have hr : (1 : ℝ) ≤ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  exact lt_of_lt_of_le (h t a b c ha hb hab hc hC) (Real.rpow_le_rpow_of_exponent_le hr (by linarith))

theorem aux_lem_28585 {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      AuxStruct12 (auxDef_7383 (auxDef_4531 n d t ^ 2 + 1)) (auxDef_9981 (auxDef_4531 n d t ^ 2 + 1)) (auxDef_9974 (auxDef_4531 n d t ^ 2 + 1))
        n 2 (auxDef_1964 n d t) (J₀ n d t) (Q n d t))
    (hP : auxDef_11936 adm) (hL : mvpolyDef_110) (hS : mvpolyDef_211) :
    mvpolyDef_354 adm fun n d t => auxDef_12041 (auxDef_4321 (J₀ n d t) (Q n d t) (auxDef_1964 n d t)) d := by
  intro n d t hn hd κ hκ F hF
  by_cases hβ : 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ
  swap
  · exact of_mvpoly_lem_466 (by unfold auxDef_12041; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
      (by linarith)
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact hS n d _ κ _ hd
    (fun F' hF' ha => hL n d _ _ K h e t₀ _ _ κ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF

theorem aux_exists_lem_311 {aux_sym_5464 : ℕ → ℕ} (hM : auxDef_195) (hC : cardListDef aux_sym_5464) (n d t : ℕ) (hn : 0 < n) :
    ∃ J₀ Q : ℕ, AuxStruct12 (auxDef_7383 (auxDef_4531 n d t ^ 2 + 1)) (auxDef_9981 (auxDef_4531 n d t ^ 2 + 1))
      (auxDef_9974 (auxDef_4531 n d t ^ 2 + 1)) n 2 (auxDef_1964 n d t) J₀ Q := by
  have hk := aux_le_lem_3318 n d t
  have hc := card_le_lem_228 n d t
  obtain ⟨𝒯, hT, h⟩ := hC (auxDef_7383 _) (auxDef_9981 _) (auxDef_9974 _) n 2 (auxDef_1964 n d t) hc.1 hc.2.1 hc.2.2 hn
    hk.1 (by omega)
  obtain ⟨J₀, Q, hH⟩ := mem_of_list_lem_4 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem aux_lem_21774 {adm h_step_264 : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, h_step_264 n d κ → adm n d κ)
    (h : mvpolyDef_354 adm C) : mvpolyDef_354 h_step_264 C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem aux_lem_13963 {adm h_step_264 : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, h_step_264 n d κ → adm n d κ)
    (h : mvpolyDef_10 adm C) : mvpolyDef_10 h_step_264 C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem aux_lem_11079 {aux_sym_5464 : ℕ → ℕ} (hM : auxDef_195) (hC : cardListDef aux_sym_5464) (hP : auxDef_5291) (hL : mvpolyDef_110)
    (hS : mvpolyDef_211) (hCS : auxDef_13812) (h_step_9608 : auxDef_11400) (hR : auxDef_10572) (hA : auxDef_7187) (hK : auxDef_11228) :
    mvpolyDef_40 ∧ mvpolyDef_346 ∧ mvpolyDef_353 ∧ auxDef_10240 ∧ auxDef_630 := by
  choose! J₀ Q h_step_23533 using aux_exists_lem_311 hM hC
  have h := aux_lem_28585 (J₀ := J₀) (Q := Q) (fun n d t hn _ => h_step_23533 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨aux_lem_12280 h, aux_lem_28448 hs, aux_lem_9293 (h_step_9608 _ _ hs), aux_lem_22385 (hR _ (aux_lem_13963 hK hs)),
    aux_lem_12426 (hA _ (aux_lem_21774 hK h))⟩

theorem aux_exists_lem_464 {aux_sym_5464 : ℕ → ℕ} (hM : auxDef_195) (hC : cardListDef aux_sym_5464) (hP : auxDef_11936 sqrtDef_29)
    (hL : mvpolyDef_110) (hS : mvpolyDef_211) (hCS : auxDef_13812) (h_step_9608 : auxDef_11400) (hR : auxDef_10572) (hA : auxDef_7187) :
    (∃ C : ℕ → ℕ → ℕ → ℕ, mvpolyDef_354 sqrtDef_29 C ∧ mvpolyDef_10 sqrtDef_29 C ∧ mvpolyDef_83 sqrtDef_29 C) ∧
      auxDef_10240 ∧ auxDef_630 := by
  choose! J₀ Q h_step_23533 using aux_exists_lem_311 hM hC
  have h := aux_lem_28585 (J₀ := J₀) (Q := Q) (fun n d t hn _ => h_step_23533 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨⟨_, h, hs, h_step_9608 _ _ hs⟩, aux_lem_22385 (hR _ hs), aux_lem_12426 (hA _ h)⟩

theorem aux_lem_4812 {B : ℕ → ℕ} (hB : cardDef_25 B) (hP : auxDef_5291) (hL : mvpolyDef_110)
    (hS : mvpolyDef_211) (hCS : auxDef_13812) (h_step_9608 : auxDef_11400) (hR : auxDef_10572) (hA : auxDef_7187) (hK : auxDef_11228) :
    mvpolyDef_86 (auxDef_8970 B) ∧ mvpolyDef_65 (auxDef_8970 B) ∧ mvpolyDef_38 (auxDef_8970 B) ∧ RidoutWithInternal (auxDef_8614 (auxDef_8970 B)) ∧
      auxDef_11247 (auxDef_11950 (auxDef_8970 B)) := by
  have h : mvpolyDef_86 (auxDef_8970 B) := aux_lem_28585 (J₀ := fun n d t => B (auxDef_1964 n d t))
    (Q := fun n d t => B (auxDef_1964 n d t))
    (fun n d t hn _ => hB _ _ _ n 2 (auxDef_1964 n d t) (card_le_lem_228 n d t).1 (card_le_lem_228 n d t).2.1
      (card_le_lem_228 n d t).2.2 (by omega) (aux_le_lem_3318 n d t).1 (by have := (aux_le_lem_3318 n d t).2.1; omega))
    hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, h_step_9608 _ _ hs, hR _ (aux_lem_13963 hK hs), hA _ (aux_lem_21774 hK h)⟩

theorem aux_lem_16276 {B : ℕ → ℕ} (hB : cardDef_25 B) (n d t : ℕ) (hn : 2 ≤ n) :
    AuxStruct12 (auxDef_7383 (auxDef_4531 n d t ^ 2 + 1)) (auxDef_9981 (auxDef_4531 n d t ^ 2 + 1)) (auxDef_9974 (auxDef_4531 n d t ^ 2 + 1))
      n 2 (auxDef_1964 n d t) (B (auxDef_1964 n d t)) (B (auxDef_1964 n d t)) :=
  hB _ _ _ n 2 (auxDef_1964 n d t) (card_le_lem_228 n d t).1 (card_le_lem_228 n d t).2.1 (card_le_lem_228 n d t).2.2
    (by omega) (aux_le_lem_3318 n d t).1 (by have := (aux_le_lem_3318 n d t).2.1; omega)

theorem aux_lem_12202 {B : ℕ → ℕ} (hB : cardDef_25 B) (hP : auxDef_11936 sqrtDef_29) (hL : mvpolyDef_110)
    (hS : mvpolyDef_211) (hCS : auxDef_13812) (h_step_9608 : auxDef_11400) (hR : auxDef_10572) (hA : auxDef_7187) :
    mvpolyDef_354 sqrtDef_29 (auxDef_8970 B) ∧ mvpolyDef_10 sqrtDef_29 (auxDef_8970 B) ∧ mvpolyDef_83 sqrtDef_29 (auxDef_8970 B) ∧
      RidoutWithInternal (auxDef_8614 (auxDef_8970 B)) ∧ auxDef_11247 (auxDef_11950 (auxDef_8970 B)) := by
  have h : mvpolyDef_354 sqrtDef_29 (auxDef_8970 B) := aux_lem_28585 (J₀ := fun n d t => B (auxDef_1964 n d t))
    (Q := fun n d t => B (auxDef_1964 n d t)) (fun n d t hn _ => aux_lem_16276 hB n d t hn) hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, h_step_9608 _ _ hs, hR _ hs, hA _ h⟩

def computableDef_178 : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => auxDef_8970 B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => auxDef_8614 (auxDef_8970 B) a.1 a.2)

theorem of_computable_lem_55 {B : ℕ → ℕ} (hB : cardDef_25 B) (aux_sym_519 : Computable B) (hc : computableDef_178)
    (hP : auxDef_5291) (hL : mvpolyDef_110) (hS : mvpolyDef_211) (hCS : auxDef_13812) (h_step_9608 : auxDef_11400)
    (hR : auxDef_10572) (hA : auxDef_7187) (hK : auxDef_11228) : computableDef_174 ∧ computableDef_94 ∧ computableDef_137 := by
  obtain ⟨h1, -, h3, h4, -⟩ := aux_lem_4812 hB hP hL hS hCS h_step_9608 hR hA hK
  exact ⟨⟨_, (hc B aux_sym_519).1, h1⟩, ⟨_, (hc B aux_sym_519).1, h3⟩, ⟨_, (hc B aux_sym_519).2, h4⟩⟩

theorem aux_lem_1391 {B : ℕ → ℕ} (hB : cardDef_25 B) (hP : auxDef_11936 sqrtDef_29) (hL : mvpolyDef_110)
    (hS : mvpolyDef_211) (hCS : auxDef_13812) (h_step_9608 : auxDef_11400) (hR : auxDef_10572) (hA : auxDef_7187) (h_step_39657 : auxDef_7740) :
    mvpolyDef_351 logDef_85 (fun d t => auxDef_8970 B (logDef_85 d t) d (auxDef_2416 t)) ∧
      mvpolyDef_70 logDef_85 (fun d t => auxDef_8970 B (logDef_85 d t) d (auxDef_2416 t)) := by
  obtain ⟨h1, h2, -⟩ := aux_lem_12202 hB hP hL hS hCS h_step_9608 hR hA
  exact h_step_39657 _ h1 h2

theorem of_computable_lem_6 {B : ℕ → ℕ} (hB : cardDef_25 B) (aux_sym_519 : Computable B) (hc : computableDef_178)
    (hP : auxDef_11936 sqrtDef_29) (hL : mvpolyDef_110) (hS : mvpolyDef_211) (hCS : auxDef_13812) (h_step_9608 : auxDef_11400)
    (hR : auxDef_10572) (hA : auxDef_7187) : computableDef_59 ∧ computableDef_137 := by
  obtain ⟨h1, -, -, h4, -⟩ := aux_lem_12202 hB hP hL hS hCS h_step_9608 hR hA
  exact ⟨⟨_, (hc B aux_sym_519).1, h1⟩, ⟨_, (hc B aux_sym_519).2, h4⟩⟩

end aux_sym_5167.AuxNs191
