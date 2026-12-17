import Proofs.General.AuxLemmas707

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.MvpolyLaurentNs10
open AuxNs204
open HahnSeries (single)

variable {h_step_15821 : Type} [CommRing h_step_15821] {g : ℕ}

theorem aux_le_lem_718 (n : ℕ) : 8 * n + 2 ≤ ex n := by
  unfold ex
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h3 : (n + 2) ^ 3 ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by ring
    have h5 : 8 * n + 2 ≤ (n + 2) * (n + 2) * (n + 2) := by nlinarith
    omega

theorem aux_le_lem_3113 : id ≤ ex := fun n => by
  have := aux_le_lem_718 n
  simp only [id]
  omega

theorem aux_le_lem_261 {a b : ℕ} (h : a ≤ b) (n : ℕ) : ex^[a] n ≤ ex^[b] n :=
  Function.monotone_iterate_of_id_le aux_le_lem_3113 h n

theorem aux_mono_lem_28 : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_3815 (g : ℕ) : small g ≤ ex^[3] g := by
  have hX := aux_le_lem_718 g
  have hm : (4 * g + 2) ^ 4 ≤ ex (ex g) := by
    unfold ex at *
    calc (4 * g + 2) ^ 4 ≤ ((g + 2) ^ (g + 2) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((g + 2) ^ (g + 2) + 2) ^ ((g + 2) ^ (g + 2) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : small g ≤ ex ((4 * g + 2) ^ 4) := by
    unfold small ex
    calc ((4 * g + 2) ^ 4).factorial ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ((4 * g + 2) ^ 4 + 2) ^ ((4 * g + 2) ^ 4) := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((4 * g + 2) ^ 4 + 2) ^ ((4 * g + 2) ^ 4 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc small g ≤ ex ((4 * g + 2) ^ 4) := h1
    _ ≤ ex (ex (ex g)) := aux_mono_lem_28 hm
    _ = ex^[3] g := rfl

theorem aux_le_lem_10109 {T : Type} [CommRing T] (ν : RingSeminorm T) (h1 : ν 1 ≤ 1) (n : ℕ) :
    ν (n : T) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc ν ((n : T) + 1) ≤ ν n + ν 1 := map_add_le_add ν _ _
      _ ≤ n + 1 := add_le_add ih h1

theorem eq_of_finset_lem_360 {G : Finset ℕ} (hG : auxDef_2399 g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

theorem lt_of_finset_lem_4 {G : Finset ℕ} (hG : auxDef_2399 g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [eq_of_finset_lem_360 hG]; exact a.2)

theorem le_of_laurent_ring_hom_lem_2 (aux_sym_7917 : auxDef_12900) (aux_sym_5102 : laurentAlgHomDef_14) (C : AuxStruct209 h_step_15821 g) (hg : 0 < g)
    (hC : C.AuxNs91) (aux_sym_8463 : h_step_15821) (ht : (small g : h_step_15821) * aux_sym_8463 = 1) {N : ℕ} (co : Fin N → ℕ × ℤ)
    (hbound : ∀ (R' : Type) [CommRing R'] (ρ : h_step_15821 →+* R') (ν : RingSeminorm R'), ν 1 ≤ 1 → ν (ρ aux_sym_8463) ≤ 2 →
      (∀ p, ν (ρ (C.aux_sym_313 co p)) ≤ 2) → ∀ j, aux_sym_5701 ν (ex^[20 * (g + j + 1)] g) ((C.map ρ).f j))
    {T : Type} [CommRing T] (κ : h_step_15821 →+* T) (b : Fin (2 * g) → T) (ν : RingSeminorm T)
    (Φ : T⸨X⸩ ≃ₐ[T] T⸨X⸩) (h1 : ν 1 ≤ 1) (aux_sym_8993 : ν (κ aux_sym_8463) ≤ 2) (hcb : ∀ p, ν (κ (C.aux_sym_313 co p)) ≤ 2)
    (h_step_51704 : ∀ h, ν (b h) ≤ 2) (hΦ : auxDef_8378 1 Φ)
    (h_step_23270 : Φ ((C.map κ).aux_sym_262 b) = single (-(2 * g : ℕ) : ℤ) 1) (S : Finset ℕ) :
    (∀ j ≤ 4 * g + 1, aux_sym_5701 ν (ex^[20 * (5 * g + 2) + 8] g) (Φ ((C.map κ).f j))) ∧
      ν ((C.map κ).laurentMatrixDetDef Φ S) ≤ 2 ^ ex^[20 * (5 * g + 2) + 10] g := by
  classical
  have L := aux_sym_7917 T ν h1
  have mono : ∀ {s s' : ℕ} {y : T⸨X⸩}, aux_sym_5701 ν s y → s ≤ s' → aux_sym_5701 ν s' y := fun hy hss => (L.2.1 _ _ hy).1 _ hss
  set k₀ := 20 * (5 * g + 2) with hk₀
  set s₀ := ex^[k₀] g with hs₀
  have h_step_2553 : g ≤ s₀ := by
    have := aux_le_lem_261 (show 0 ≤ k₀ by omega) g
    simpa using this
  have h_step_43443 : small g ≤ s₀ := (aux_le_lem_3815 g).trans (aux_le_lem_261 (by omega) g)
  have hf : ∀ j ≤ 4 * g + 1, aux_sym_5701 ν s₀ ((C.map κ).f j) := fun j hj =>
    mono (hbound T κ ν h1 aux_sym_8993 hcb j) (aux_le_lem_261 (by omega) g)
  have two_le : ∀ {s : ℕ}, 1 ≤ s → (2 : ℝ) ≤ 2 ^ s := fun hs => by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ _ := pow_le_pow_right₀ (by norm_num) hs
  have h_step_20375 : 1 ≤ s₀ := by omega
  have aux_sym_4595 : ∀ h : Fin (2 * g), aux_sym_5701 ν (2 * s₀) (b h • (C.map κ).f h) := fun h =>
    (L.2.1 _ _ (hf h (by omega))).2.2.2.1 _ ((h_step_51704 h).trans (two_le h_step_20375))
  have hsum : aux_sym_5701 ν (2 * (2 * s₀)) (∑ h, b h • (C.map κ).f h) := by
    refine L.2.2.1 (Fin (2 * g)) Finset.univ _ (2 * s₀) ?_ fun h _ => aux_sym_4595 h
    rw [Finset.card_univ, Fintype.card_fin]
    calc 2 * g ≤ 2 * s₀ := by omega
      _ ≤ 2 ^ (2 * s₀) := (Nat.lt_two_pow_self).le
  have aux_sym_875 : aux_sym_5701 ν (2 * (2 * (2 * s₀))) ((C.map κ).aux_sym_262 b) := by
    have e : (C.map κ).aux_sym_262 b = ∑ i : Fin 2, ![(C.map κ).f (2 * g), ∑ h, b h • (C.map κ).f h] i := by
      simp [AuxStruct209.aux_sym_262, Fin.sum_univ_two]
    rw [e]
    refine L.2.2.1 (Fin 2) Finset.univ _ (2 * (2 * s₀)) ?_ fun i _ => ?_
    · rw [Finset.card_univ, Fintype.card_fin]
      calc 2 ≤ 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * (2 * s₀)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · fin_cases i
      · exact mono (hf _ (by omega)) (by omega)
      · exact hsum
  set s₁ := ex s₀ with hs₁
  have h_step_32813 := aux_le_lem_718 s₀
  have h_step_28391 : aux_sym_5701 ν s₁ ((C.map κ).aux_sym_262 b) := mono aux_sym_875 (by omega)
  have hf₁ : ∀ j ≤ 4 * g + 1, aux_sym_5701 ν s₁ ((C.map κ).f j) := fun j hj => mono (hf j hj) (by omega)
  have hdvd : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
    ((show 2 * g ≤ 4 * g + 2 by omega).trans (Nat.le_self_pow (by norm_num) _))
  set t : T := ((small g / (2 * g) : ℕ) : T) * κ aux_sym_8463 with h_step_26333
  have hat : ((2 * g : ℕ) : T) * t = 1 := by
    rw [h_step_26333, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    have := congrArg κ ht
    simpa using this
  have h_step_3842 : ν t ≤ 2 ^ s₁ := by
    have e1 : ν t ≤ ((small g / (2 * g) : ℕ) : ℝ) * 2 :=
      (map_mul_le_mul ν _ _).trans (mul_le_mul (aux_le_lem_10109 ν h1 _) aux_sym_8993 (by positivity) (by positivity))
    have e2 : ((small g / (2 * g) : ℕ) : ℝ) * 2 ≤ ((2 * s₀ : ℕ) : ℝ) := by
      have : small g / (2 * g) ≤ s₀ := (Nat.div_le_self _ _).trans h_step_43443
      have : ((small g / (2 * g) : ℕ) : ℝ) ≤ s₀ := by exact_mod_cast this
      push_cast
      linarith
    have aux_sym_7858 : ((2 * s₀ : ℕ) : ℝ) ≤ 2 ^ s₁ := by
      have : 2 * s₀ < 2 ^ s₁ := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
      exact_mod_cast this.le
    exact e1.trans (e2.trans aux_sym_7858)
  have h_step_15663 : ∀ j ≤ 4 * g + 1, aux_sym_5701 ν (ex^[k₀ + 8] g) (Φ ((C.map κ).f j)) := fun j hj => by
    have h := aux_sym_5102 T ν (2 * g) s₁ t ((C.map κ).aux_sym_262 b) ((C.map κ).f j) Φ (by omega) (by omega) hat h1 h_step_3842 hΦ
      h_step_23270 h_step_28391 (hf₁ j hj)
    refine mono h ?_
    have e : ex^[6] s₁ = ex^[k₀ + 7] g := by
      rw [show k₀ + 7 = 6 + (k₀ + 1) by omega, Function.iterate_add_apply, Function.iterate_succ_apply' ex k₀ g]
    rw [e]
    exact aux_le_lem_261 (by omega) g
  refine ⟨h_step_15663, ?_⟩
  set s₂ := ex^[k₀ + 8] g with hs₂
  have hcell : auxDef_2399 g C.aux_sym_7455 := ⟨hC.card, hC.range⟩
  have h_step_1308 : ∀ a c : Fin g, ν ((Matrix.of fun a b : Fin g => (Φ ((C.map κ).f (Nat.nth (· ∉ (C.map κ).aux_sym_7455) a))).coeff
      (-(Nat.nth (· ∉ S) b : ℤ))) a c) ≤ 2 ^ ex s₂ := fun a c => by
    have hlt : Nat.nth (· ∉ C.aux_sym_7455) a < 2 * g := lt_of_finset_lem_4 hcell a
    simp only [Matrix.of_apply]
    exact (L.2.1 _ _ (h_step_15663 _ (by change Nat.nth (· ∉ C.aux_sym_7455) a ≤ 4 * g + 1; omega))).2.2.2.2.2 _ (by omega)
  have hg₂ : Fintype.card (Fin g) ≤ ex s₂ := by
    rw [Fintype.card_fin]
    have := aux_le_lem_718 s₂
    have := aux_le_lem_261 (show 0 ≤ k₀ + 8 by omega) g
    simp only [Function.iterate_zero, id] at this
    omega
  have aux_sym_6395 := (L.2.2.2.2 (Fin g) _ (ex s₂) hg₂ h_step_1308).1
  have e : ex (ex s₂) = ex^[k₀ + 10] g := by
    rw [show k₀ + 10 = k₀ + 8 + 1 + 1 by omega, Function.iterate_succ_apply' ex (k₀ + 8 + 1) g,
      Function.iterate_succ_apply' ex (k₀ + 8) g]
  rw [← e]
  exact aux_sym_6395

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.MvpolyLaurentNs10
