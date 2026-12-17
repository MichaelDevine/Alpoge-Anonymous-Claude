import Proofs.General.AuxLemmas744
import Proofs.MvPolynomial.MvpolyLaurentMatrixLe
import Proofs.General.AuxLeLemmas59
import Proofs.MvPolynomial.MvpolyLaurentFinsetEq
import Proofs.MvPolynomial.MvpolyLocalizationAlgHomEq
import Proofs.MvPolynomial.MvpolyLaurentRingHomEqZero
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open AuxNs3968 AuxNs3968.AuxNs204 AuxNs3968.AuxNs93
open HahnSeries (single)

variable {g : ℕ}

section Maps

variable {A A' : Type} [CommRing A] [CommRing A']

private theorem eq_of_ring_hom_lem_402 (C : AuxStruct209 A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).aux_sym_262 (ρ ∘ b) = (C.aux_sym_262 b).map ρ := by
  ext n
  simp [AuxStruct209.aux_sym_262, AuxStruct209.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem aux_lem_12710 (aux_sym_10313 : AuxNs347) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : AuxNs2916 a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : auxDef_8378 1 Φ)
    (h_step_23270 : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : auxDef_8378 1 Ψ)
    (h_step_6933 : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', h_step_43071, hcomm⟩ := (((aux_sym_10313.aux_sym_7914 A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at h_step_43071
  have h_step_16576 : AuxNs2916 a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, h_step_23270, BaseChange.eq_of_ring_hom_lem_282, map_one]
  have := (aux_sym_10313.root A' a (y.map ρ) ha hu' h_step_16576).unique ⟨hΨ, h_step_6933⟩ ⟨h_step_43071, h1⟩
  intro z
  rw [this, hcomm]

private theorem aux_lem_21159 (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem aeval_eq_of_mvpoly_ring_hom_lem_29 {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

end Maps

private theorem aux_le_lem_7309 (g : ℕ) :
    small g ^ (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) ≤ 2 ^ aux_decl_751 g ∧
      (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) * (small g + 1) ≤ aux_decl_751 g := by
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set A := ex s with hA
  have sq : ∀ n : ℕ, (n + 2) ^ 2 ≤ ex n := fun n => by
    unfold ex
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hB : s * (s + 1) + 1 ≤ A := by
    have := sq s
    nlinarith
  have aux_sym_4595 : small g ≤ A := by
    refine (MvpolyLaurentNs10.aux_le_lem_3815 g).trans ?_
    have : ex^[3] g ≤ ex^[20 * (5 * g + 2) + 9] g := MvpolyLaurentNs10.aux_le_lem_261 (by omega) g
    rwa [show 20 * (5 * g + 2) + 9 = 1 + (20 * (5 * g + 2) + 8) by omega, Function.iterate_add_apply] at this
  have h_step_41257 : ex A < aux_decl_751 g := by
    have e : ex A = ex^[20 * (5 * g + 2) + 10] g := by
      rw [hA, hs, show 20 * (5 * g + 2) + 10 = 20 * (5 * g + 2) + 8 + 1 + 1 by omega,
        Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8 + 1) g, Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8) g]
    rw [e]
    exact AuxNs5327.aux_lt_lem_512 (by omega)
  constructor
  · calc small g ^ (s * (s + 1) + 1) ≤ A ^ A :=
          (Nat.pow_le_pow_left aux_sym_4595 _).trans (Nat.pow_le_pow_right (by have := sq s; nlinarith) hB)
      _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ = ex A := rfl
      _ ≤ aux_decl_751 g := h_step_41257.le
      _ ≤ 2 ^ aux_decl_751 g := Nat.lt_two_pow_self.le
  · calc (s * (s + 1) + 1) * (small g + 1) ≤ A * (A + 1) := Nat.mul_le_mul hB (by omega)
      _ ≤ (A + 2) ^ 2 := by nlinarith
      _ ≤ ex A := sq A
      _ ≤ aux_decl_751 g := h_step_41257.le

theorem aux_lem_28876 : auxDef_4231 := by
  intro aux_sym_5141 g N S co hg hS aux_sym_8282 hrange
  obtain ⟨U, _, t, aux_sym_9538, ht, h_step_44638, h_step_39606, hsurj, huniv, aux_sym_7917⟩ := aux_sym_5141.aux_sym_5632 g N S co hg hS hrange
  have aux_sym_10313 := aux_sym_5141.cells.aux_sym_10313
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let aux_sym_5273 := aux_sym_9538.map ιB
  have hCB : aux_sym_5273.AuxNs91 := BaseChange.of_ring_hom_lem_37 ιB h_step_44638
  have h_step_20935 : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have h_step_6694 : AuxNs2916 (2 * g) (aux_sym_5273.aux_sym_262 (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    MvpolyLaurentNs16.aux_lem_18870 hCB le_rfl _
  obtain ⟨h_step_47630, ⟨h_step_6921, h_step_7588⟩, -⟩ := aux_sym_10313.root _ (2 * g) (aux_sym_5273.aux_sym_262 X) (by omega) (aux_lem_21159 hg h_step_20935) h_step_6694
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (aux_sym_9538.aux_sym_313 co p)) (Sum.elim X fun _ => ιB t)
  have h_step_52948 : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine MvpolyLocalizationNs.mvpoly_alg_hom_surjective_lem γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (MvpolyLocalizationNs.mvpoly_alg_hom_surjective_lem_2 (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  obtain ⟨h_step_20693, h_step_24295, h_step_41139, h_step_52078⟩ := aux_sym_5141.norm.1 _ _ γ₀ h_step_52948
  have aux_sym_5102 := (MvpolyLaurentNs10.le_of_laurent_ring_hom_lem_2 aux_sym_5141.aux_sym_2926 aux_sym_5141.root aux_sym_9538 hg h_step_44638 t ht co aux_sym_7917 ιB X h_step_20693 h_step_47630 h_step_24295
    (h_step_41139 (Sum.inr (Sum.inr 0))) (fun p => h_step_41139 (Sum.inl p)) (fun h => h_step_41139 (Sum.inr (Sum.inl h))) h_step_6921 h_step_7588 S).1
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set B := s * (s + 1) + 1 with h_step_18648
  have hP : ∀ l j : ℕ, ∃ P : MvPolynomial (Fin N ⊕ Fin (2 * g) ⊕ Fin 1) ℤ, aux_sym_388 B P ∧
      (l ≤ 4 * g + 1 → aeval γ₀ P = (h_step_47630 (aux_sym_5273.f l)).coeff (-(j : ℤ))) := by
    intro l j
    by_cases hl : l ≤ 4 * g + 1
    · have hB := aux_sym_5102 l hl
      by_cases hj : j ≤ s
      · obtain ⟨P, hPb, hPe⟩ := h_step_52078 ((h_step_47630 (aux_sym_5273.f l)).coeff (-(j : ℤ))) (s * (s + 1)) (by
          have h2 := hB.2 (s - j)
          rw [show ((s - j : ℕ) : ℤ) - s = -(j : ℤ) by omega] at h2
          exact h2.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))))
        exact ⟨P, hPb, fun _ => hPe⟩
      · refine ⟨0, MvpolyLaurentNs5.mvpoly_lem_83 _, fun _ => ?_⟩
        rw [map_zero, hB.1 _ (by omega)]
    · exact ⟨0, MvpolyLaurentNs5.mvpoly_lem_83 _, fun h => absurd h hl⟩
  choose P hPb hPe using hP
  let e : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Option (Fin N ⊕ Fin (2 * g)) :=
    Sum.elim (fun p => some (Sum.inl p)) (Sum.elim (fun h => some (Sum.inr h)) fun _ => none)
  have he : Function.Injective e := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e] at hh ⊢
    · exact hh
    · exact hh
    · exact Subsingleton.elim i i'
  choose T h_step_44532 hT using fun l j =>
    aux_sym_5141.norm.2 (Fin N ⊕ Fin (2 * g)) (small g) B (rename e (P l j)) (MvpolyLaurentNs5.aux_sym_10023 he (hPb l j))
  obtain ⟨aux_sym_5406, hsize⟩ := aux_le_lem_7309 g
  refine ⟨B, T, aux_sym_5406, fun l j => MvpolyLaurentNs5.aux_sym_6714 hsize (h_step_44532 l j), ?_⟩
  intro L R _ _ _ ρ C b Φ hC hΦ h_step_23270 l hl j
  obtain ⟨h_step_31245, -, h_step_9951, h_step_21196⟩ := hC
  have aux_sym_4595 : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  obtain ⟨ρ₀, rfl⟩ := huniv L C aux_sym_4595 h_step_31245 h_step_9951 h_step_21196
  let κ : MvPolynomial (Fin (2 * g)) U →+* R := eval₂Hom (ρ.comp ρ₀) b
  have h_step_23162 : κ ∘ X = b := funext fun h => eval₂Hom_X' _ _ h
  have h_step_7316 : ∀ x, κ (ιB x) = ρ (ρ₀ x) := fun x => eval₂Hom_C _ _ x
  have h_step_20136 : aux_sym_5273.map κ = (aux_sym_9538.map ρ₀).map ρ := by
    show AuxStruct209.mk _ _ = AuxStruct209.mk _ _
    congr 1
    funext i
    ext n
    simp [aux_sym_5273, AuxStruct209.map, HahnSeries.map_coeff, h_step_7316]
  have aux_sym_875 : (aux_sym_5273.aux_sym_262 X).map κ = ((aux_sym_9538.map ρ₀).map ρ).aux_sym_262 b := by
    rw [← eq_of_ring_hom_lem_402 aux_sym_5273 κ X, h_step_23162, h_step_20136]
  have hcomm := aux_lem_12710 aux_sym_10313 κ (by omega) (aux_lem_21159 hg h_step_20935) h_step_6694 h_step_6921 h_step_7588 hΦ (by rw [aux_sym_875]; exact h_step_23270)
  have hf : ((aux_sym_9538.map ρ₀).map ρ).f l = (aux_sym_5273.f l).map κ := by rw [← h_step_20136]; rfl
  have h_step_41314 : (small g : R) * ρ (ρ₀ t) = 1 := by
    rw [← map_natCast ρ, ← map_natCast ρ₀, ← map_mul, ← map_mul, ht, map_one, map_one]
  rw [hT l j R _ _ h_step_41314, hf, hcomm, HahnSeries.map_coeff, ← hPe l j hl]
  congr 1
  refine aeval_eq_of_mvpoly_ring_hom_lem_29 γ₀ e _ κ ?_ (P l j)
  rintro (p | h | i)
  · exact h_step_7316 _
  · exact eval₂Hom_X' _ _ h
  · exact h_step_7316 _

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
