import Proofs.MvPolynomial.MvpolyPrimeLog8
import Proofs.Computability.LogComputable4
import Proofs.MvPolynomial.MvpolyCard4
import Proofs.MvPolynomial.MvpolyLogSqrtLe2

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191

theorem aux_le_lem_3241 (n d t : ℕ) : n ≤ auxDef_325 n d t ∧ 3 ≤ auxDef_325 n d t ∧ 4 * (d + 2) ≤ auxDef_325 n d
    t := by
  unfold auxDef_325 auxDef_12712
  generalize auxDef_13050 (2 * (n - 1)) (auxDef_12719 n d t) = a
  generalize auxDef_5366 n d t = b
  generalize auxDef_12719 n d t = c
  omega

theorem of_mvpoly_lem_308 {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    (h : auxDef_2045 d (κ + β) 0 C F) :
    auxDef_2045 d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem of_mvpoly_lem_67 {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C)
    (hβ : β' ≤ β)
    (h : auxDef_2045 d κ β' C F) : auxDef_2045 d κ β C F := by
  intro x y hxy hm hH
  have hL := AuxNs6682.log_le_of_mvpoly_lem F
  have h0 : 0 ≤ Real.log (auxDef_10087 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem aux_lem_5818 {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      AuxStruct12 (Fin 3) Unit (Fin 2) n 2 (auxDef_325 n d t) (J₀ n (auxDef_325 n d t)) (Q n (auxDef_325 n d t)))
    (hP : auxDef_11508 auxDef_325 adm) (hL : mvpolyDef_60) (hS : mvpolyDef_91) :
    mvpolyDef_46 adm fun n d t => auxDef_12041
        (auxDef_4321 (J₀ n (auxDef_325 n d t)) (Q n (auxDef_325 n d t)) (auxDef_325 n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact of_mvpoly_lem_308 (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem aux_lem_1825 {B : ℕ → ℕ} (hB : cardDef_25 B) (n d t : ℕ) (hn : 2 ≤ n) :
    AuxStruct12 (Fin 3) Unit (Fin 2) n 2 (auxDef_325 n d t) (B (auxDef_325 n d t)) (B (auxDef_325 n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (auxDef_325 n d t)
    (by rw [Fintype.card_fin]; exact (aux_le_lem_3241 n d t).2.1)
    (by rw [Fintype.card_unit]; have := (aux_le_lem_3241 n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (aux_le_lem_3241 n d t).2.1; omega)
    (by omega) (aux_le_lem_3241 n d t).1 (by have := (aux_le_lem_3241 n d t).2.1; omega)

theorem aux_lem_28749 {C : ℕ → ℕ → ℕ → ℕ} (h : mvpolyDef_66 C) : mvpolyDef_44 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ h_step_25098 F hF =>
    of_mvpoly_lem_67 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem aux_lem_5596 {C : ℕ → ℕ → ℕ} (h : auxDef_372 C) : auxDef_7116 := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
      (h d t hd f hf hirr α hα x y hy hY)

theorem aux_lem_18591 {B : ℕ → ℕ} (hB : cardDef_25 B) (hP : auxDef_11508 auxDef_325 auxDef_6605) (hL
    : mvpolyDef_60)
    (hS : mvpolyDef_91) :
    mvpolyDef_66 (auxDef_10364 B) :=
  aux_lem_5818 (J₀ := fun _ k => B k) (Q := fun _ k => B k)
      (fun n d t hn _ => aux_lem_1825 hB n d t hn)
    hP hL hS

theorem aux_lem_13703 {B : ℕ → ℕ} (hB : cardDef_25 B) (h_step_29835 : auxDef_11508 auxDef_325 auxDef_6390)
    (hL : mvpolyDef_60)
    (hS : mvpolyDef_91) (hR : auxDef_11940) : auxDef_372 (auxDef_3812 (auxDef_10364 B)) :=
  hR _ (aux_lem_5818 (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => aux_lem_1825 hB n d t hn) h_step_29835 hL hS)

theorem of_computable_lem_50 {B : ℕ → ℕ} (hB : cardDef_25 B) (aux_sym_519 : Computable B)
    (hc : computableDef_111)
    (h_step_29835 : auxDef_11508 auxDef_325 auxDef_6390) (hL : mvpolyDef_60) (hS : mvpolyDef_91)
        (hR : auxDef_11940) : computableDef_11 :=
  ⟨_, (hc B aux_sym_519).2, aux_lem_13703 hB h_step_29835 hL hS hR⟩

theorem of_computable_lem_40 {B : ℕ → ℕ} (hB : cardDef_25 B) (aux_sym_519 : Computable B)
    (hc : computableDef_111) (hP : auxDef_11508 auxDef_325 auxDef_6605)
    (hL : mvpolyDef_60) (hS : mvpolyDef_91) : computableDef_21 :=
  ⟨_, (hc B aux_sym_519).1, aux_lem_18591 hB hP hL hS⟩

end aux_sym_4781.AuxNs6450
