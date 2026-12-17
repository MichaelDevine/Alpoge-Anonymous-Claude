import Proofs.General.AuxLemmas707
import Proofs.General.AuxLeLemmas59
import Proofs.MvPolynomial.MvpolyLaurentRingHomEqZero
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.MvpolyLaurentNs4
open AuxNs204
open HahnSeries (single)

variable {g : ℕ}

section Norms

variable {A : Type} [CommRing A]

private theorem aux_eq_lem_4680 (k m : ℕ) : ex^[k] (ex^[m] g) = ex^[k + m] g :=
  (Function.iterate_add_apply ex k m g).symm

private theorem aux_le_lem_6444 {k k' : ℕ} (h : k ≤ k') : ex^[k] g ≤ ex^[k'] g :=
  AuxNs5327.aux_mono_lem_151 g h

private theorem aux_le_lem_6661 {k : ℕ} (hk : 2 ≤ k) : 4 * g + 2 ≤ ex^[k] g ∧ (4 * g + 2) ^ 2 ≤ ex^[k] g ∧
    6 ≤ ex^[k] g := by
  have h_step_21241 := AuxNs5327.aux_le_lem_7877 g hk
  have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h2 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 ≤ (4 * g + 2) ^ 2 := by nlinarith
  omega

private theorem aux_le_lem_8369 {c x : ℕ} (hc : c ≤ x + 2) : c * x ≤ ex x := by
  unfold ex
  calc c * x ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hc (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_1714 (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (k : ℕ) : ν (k : A) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc ν ((k : A) + 1) ≤ ν (k : A) + ν 1 := map_add_le_add ν _ _
      _ ≤ k + 1 := by linarith

private theorem aux_lt_lem_424 {C : AuxStruct209 A g} (hC : C.AuxNs91) {a : ℕ} (ha : a < g) :
    Nat.nth (· ∉ C.aux_sym_7455) a < 2 * g := by
  apply Nat.nth_lt_of_lt_count
  rw [Nat.count_eq_card_filter_range]
  have hsub : C.aux_sym_7455 ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (hC.range i hi).2
  have hf : (Finset.range (2 * g)).filter (· ∉ C.aux_sym_7455) = Finset.range (2 * g) \ C.aux_sym_7455 := by
    ext i; simp
  rw [hf, Finset.card_sdiff_of_subset hsub, Finset.card_range, hC.card]
  omega

private theorem le_of_laurent_alg_hom_lem_3 (aux_sym_9467 : auxDef_12900) (aux_sym_8285 : laurentAlgHomDef_14) (ν : RingSeminorm A) (hν : ν 1 ≤ 1)
    (hg : 0 < g) {C : AuxStruct209 A g} {t : A} (ht : (small g : A) * t = 1) (h_step_16890 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, aux_sym_5701 ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : auxDef_8378 1 Φ) (h_step_23270 : Φ (C.aux_sym_262 b) = single (-(2 * g : ℕ) : ℤ) 1) :
    ∀ j ≤ 4 * g + 1, aux_sym_5701 ν (ex^[100 * g + 47] g) (Φ (C.f j)) := by
  have aux_sym_8186 := aux_sym_9467 A ν hν
  obtain ⟨s, hs⟩ : ∃ s, s = ex^[100 * g + 40] g := ⟨_, rfl⟩
  have h_step_52984 : 6 ≤ s := hs ▸ (aux_le_lem_6661 (by omega)).2.2
  have h_step_23953 : 4 * g + 2 ≤ s := hs ▸ (aux_le_lem_6661 (by omega)).1
  have hmono : ∀ y : A⸨X⸩, ∀ k k' : ℕ, aux_sym_5701 ν k y → k ≤ k' → aux_sym_5701 ν k' y := fun y k k' h hk =>
    (aux_sym_8186.2.1 k y h).1 k' hk
  have hf' : ∀ j ≤ 4 * g + 1, aux_sym_5701 ν s (C.f j) := fun j hj =>
    hmono _ _ _ (hf j) (by rw [hs]; exact aux_le_lem_6444 (k := 20 * (g + j + 1)) (k' := 100 * g + 40) (by omega))
  have two_le : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ 2 ^ k := fun k hk => by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have h_step_12338 : ∀ h ∈ (Finset.univ : Finset (Fin (2 * g))), aux_sym_5701 ν (2 * s) (b h • C.f h) := fun h _ =>
    (aux_sym_8186.2.1 s _ (hf' h (by omega))).2.2.2.1 _ ((hb h).trans (two_le s (by omega)))
  have hsum := aux_sym_8186.2.2.1 (Fin (2 * g)) Finset.univ (fun h => b h • C.f h) (2 * s)
    (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (show 2 * g ≤ s by omega).trans ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))))
    h_step_12338
  have aux_sym_875 : aux_sym_5701 ν (ex^[100 * g + 41] g) (C.aux_sym_262 b) := by
    have h2 := aux_sym_8186.2.2.1 (Fin 2) Finset.univ ![C.f (2 * g), ∑ h, b h • C.f h] (2 * (2 * s))
      (by simp; exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (fun i _ => by
        fin_cases i
        · exact hmono _ _ _ (hf' (2 * g) (by omega)) (by omega)
        · exact hsum)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    refine hmono _ _ _ h2 ?_
    rw [Function.iterate_succ_apply', ← hs]
    calc 2 * (2 * (2 * s)) = 8 * s := by ring
      _ ≤ ex s := aux_le_lem_8369 (by omega)
  have hdvd : 2 * g ∣ small g := by
    have aux_sym_4595 : small g = ((4 * g + 2) ^ 4).factorial := rfl
    rw [aux_sym_4595]
    exact Nat.dvd_factorial (by omega) ((show 2 * g ≤ 4 * g + 2 by omega).trans (Nat.le_self_pow (by norm_num) _))
  obtain ⟨k, hk⟩ : ∃ k, k = small g / (2 * g) := ⟨_, rfl⟩
  have aux_sym_7550 : ((2 * g : ℕ) : A) * ((k : A) * t) = 1 := by
    rw [← mul_assoc, ← Nat.cast_mul, hk, Nat.mul_div_cancel' hdvd, ht]
  have aux_sym_4074 := aux_le_lem_6661 (g := g) (k := 100 * g + 41) (by omega)
  have h_step_43334 : ν ((k : A) * t) ≤ 2 ^ ex^[100 * g + 41] g := by
    have h_step_41736 := AuxNs5327.aux_le_lem_6476 g (k := 2) le_rfl
    have hkle : k ≤ small g := hk ▸ Nat.div_le_self _ _
    calc ν ((k : A) * t) ≤ ν (k : A) * ν t := map_mul_le_mul ν _ _
      _ ≤ (k : ℝ) * 2 := mul_le_mul (aux_le_lem_1714 ν hν k) h_step_16890 (apply_nonneg ν t) (by positivity)
      _ ≤ (2 ^ ex^[2] g : ℕ) := by
        have : k * 2 ≤ 2 ^ ex^[2] g := by omega
        exact_mod_cast this
      _ ≤ 2 ^ ex^[100 * g + 41] g := by
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (aux_le_lem_6444 (by omega))
  intro j hj
  have aux_sym_8119 : s ≤ ex^[100 * g + 41] g := by
    rw [hs]; exact aux_le_lem_6444 (k := 100 * g + 40) (k' := 100 * g + 41) (by omega)
  have hz : aux_sym_5701 ν (ex^[100 * g + 41] g) (C.f j) := hmono _ _ _ (hf' j hj) aux_sym_8119
  have := aux_sym_8285 A ν (2 * g) (ex^[100 * g + 41] g) ((k : A) * t) (C.aux_sym_262 b) (C.f j) Φ (by omega) (by omega)
    aux_sym_7550 hν h_step_43334 hΦ h_step_23270 aux_sym_875 hz
  rwa [aux_eq_lem_4680, show 6 + (100 * g + 41) = 100 * g + 47 by ring] at this

theorem coeff_le_of_laurent_alg_hom_lem_2 (aux_sym_9467 : auxDef_12900) (aux_sym_8285 : laurentAlgHomDef_14)
    (aux_sym_6840 : laurentAlgHomDef_16) (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C C' : AuxStruct209 A g}
    (hC : C.AuxNs91) (hC' : C'.AuxNs91) {t : A} (ht : (small g : A) * t = 1) (h_step_16890 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, aux_sym_5701 ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : auxDef_8378 1 Φ) (h_step_23270 : Φ (C.aux_sym_262 b) = single (-(2 * g : ℕ) : ℤ) 1)
    (hiso : C.AuxNs199 C' 1 Φ) {w : A} (hw : C.laurentMatrixDetDef Φ C'.aux_sym_7455 * w = 1) (h_step_22486 : ν w ≤ 2) :
    ν C'.aux_sym_211 ≤ 2 ^ ex^[109 * g + 68] g ∧
      ∀ j ≤ 4 * g + 1, ∀ n ≤ ((4 * g + 2) ^ 2 : ℤ), ν ((C'.f j).coeff n) ≤ 2 ^ ex^[109 * g + 68] g := by
  have aux_sym_8186 := aux_sym_9467 A ν hν
  have h_step_15663 := le_of_laurent_alg_hom_lem_3 aux_sym_9467 aux_sym_8285 ν hν hg ht h_step_16890 b hb hf hΦ h_step_23270
  have hs := aux_le_lem_6661 (g := g) (k := 100 * g + 47) (by omega)
  have h_step_38717 : ν w ≤ 2 ^ ex^[100 * g + 47] g :=
    h_step_22486.trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ ex^[100 * g + 47] g))
  obtain ⟨h_step_36601, h_step_4656⟩ := aux_sym_6840 A ν g (ex^[100 * g + 47] g) w C C' Φ hν (by omega) hC hC' hiso hw h_step_38717 h_step_15663
  rw [aux_eq_lem_4680] at h_step_36601 h_step_4656
  refine ⟨h_step_4656.trans (pow_le_pow_right₀ (by norm_num) (aux_le_lem_6444 (by omega))), fun j hj n hn => ?_⟩
  have h_step_21305 := aux_le_lem_6661 (g := g) (k := 9 * (g + 1) + (100 * g + 47)) (by omega)
  have hn' : n ≤ ((ex^[9 * (g + 1) + (100 * g + 47)] g : ℕ) : ℤ) :=
    hn.trans (by exact_mod_cast h_step_21305.2.1)
  have := (aux_sym_8186.2.1 _ _ (h_step_36601 j hj)).2.2.2.2.2 n hn'
  refine this.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact aux_le_lem_6444 (by omega)

theorem le_of_laurent_alg_hom_lem_5 (aux_sym_9467 : auxDef_12900) (aux_sym_8285 : laurentAlgHomDef_14)
    (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C : AuxStruct209 A g}
    (hC : C.AuxNs91) {t : A} (ht : (small g : A) * t = 1) (h_step_16890 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, aux_sym_5701 ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : auxDef_8378 1 Φ) (h_step_23270 : Φ (C.aux_sym_262 b) = single (-(2 * g : ℕ) : ℤ) 1)
    (S : Finset ℕ) : ν (C.laurentMatrixDetDef Φ S) ≤ 2 ^ ex^[109 * g + 68] g := by
  have aux_sym_8186 := aux_sym_9467 A ν hν
  have h_step_15663 := le_of_laurent_alg_hom_lem_3 aux_sym_9467 aux_sym_8285 ν hν hg ht h_step_16890 b hb hf hΦ h_step_23270
  have hs := aux_le_lem_6661 (g := g) (k := 100 * g + 48) (by omega)
  have hentry : ∀ a c : Fin g, ν ((Φ (C.f (Nat.nth (· ∉ C.aux_sym_7455) a))).coeff (-(Nat.nth (· ∉ S) c : ℤ))) ≤
      2 ^ ex^[100 * g + 48] g := by
    intro a c
    have hlt := aux_lt_lem_424 hC a.2
    have := (aux_sym_8186.2.1 (ex^[100 * g + 47] g) _ (h_step_15663 (Nat.nth (· ∉ C.aux_sym_7455) a) (by omega))).2.2.2.2.2 (-(Nat.nth (· ∉ S) c : ℤ))
      (by omega)
    rwa [← Function.iterate_succ_apply' ex] at this
  have aux_sym_6395 := (aux_sym_8186.2.2.2.2 (Fin g) _ (ex^[100 * g + 48] g) (by rw [Fintype.card_fin]; omega) hentry).1
  unfold AuxStruct209.laurentMatrixDetDef
  refine aux_sym_6395.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact aux_le_lem_6444 (by omega)

end Norms

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.MvpolyLaurentNs4
