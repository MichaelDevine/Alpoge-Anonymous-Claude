module
public import Proofs.ArtinGalois.PolynomialRingsNs832EmbeddingCardLe1008
public import Proofs.PolynomialRings.PolynomialRingsNs832PolynomialRingsNs1386

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1838
open MvPolynomial PolynomialRingsNs832

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  {c : MvpolyPolyStruct308 law V}

theorem polynomial_rings_eq_lem_6920 {α β : V → V} {D : ℕ} (hα : PolynomialRingsNs1386 c α D)
    (hβ : PolynomialRingsNs1386 c β D) : PolynomialRingsNs1386 c (fun v => α v - β v) ((abelianHeightsDef_752 law + 2) * D) := by
  simpa using hα.core_arithmetic_prop_lem_12 hβ

theorem polynomial_rings_eq_lem_914 {P : V → V} {d : ℕ} (hP : PolynomialRingsNs1386 c P d) :
    PolynomialRingsNs1386 c (fun _ => 0) ((abelianHeightsDef_752 law + 2) * d) := by
  simpa using polynomial_rings_eq_lem_6920 hP hP

theorem polynomial_rings_lt_lem_268 {P : V → V} {d : ℕ} (hP : PolynomialRingsNs1386 c P d) :
    ∀ t m : ℕ, m < 2 ^ t → PolynomialRingsNs1386 c (fun v => m • P v) ((abelianHeightsDef_752 law + 2) ^ (4 * t + 1) * d) := by
  set E := abelianHeightsDef_752 law + 2
  have val_fld_2826 : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using polynomial_rings_eq_lem_914 hP
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have h_sum_le_hyp_20 : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have h_step_hyp_8266 : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right val_fld_2826 (show 1 ≤ 4 * t + 1 by omega))
    have h_step_hyp_7626 : A ≤ E * A := Nat.le_mul_of_pos_left A val_fld_2826
    have deriv_coeff_nat_deg_le_lem_6 : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have IsConvexMeasureExistsPred82 := (polynomial_rings_eq_lem_914 hP).mono h_step_hyp_8266
    have hneg : PolynomialRingsNs1386 c (fun v => -(k • P v)) (E * A) := by simpa using polynomial_rings_eq_lem_6920 IsConvexMeasureExistsPred82 hK
    have heven : PolynomialRingsNs1386 c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := polynomial_rings_eq_lem_6920 (hK.mono h_step_hyp_7626) hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have h_le_hyp_12202 : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right val_fld_2826 (by norm_num))
    rcases hm' with rfl | rfl
    · rw [deriv_coeff_nat_deg_le_lem_6]; exact heven.mono h_le_hyp_12202
    · have h_step_hyp_5754 : PolynomialRingsNs1386 c (fun v => -P v) (E * A) := by
        simpa using polynomial_rings_eq_lem_6920 IsConvexMeasureExistsPred82 (hP.mono h_sum_le_hyp_20)
      have h := polynomial_rings_eq_lem_6920 heven (h_step_hyp_5754.mono (Nat.le_mul_of_pos_left _ val_fld_2826))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, deriv_coeff_nat_deg_le_lem_6]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right val_fld_2826 (by norm_num))

theorem polynomial_rings_eq_lem_348 {m : ℕ} (hm : m ≠ 0) :
    PolynomialRingsNs1386 c (fun v : V => m • v) ((abelianHeightsDef_752 law + 2) ^ 5 * m ^ (4 * (abelianHeightsDef_752 law + 2))) := by
  set E := abelianHeightsDef_752 law + 2
  have h := polynomial_rings_lt_lem_268 (polynomial_rings_eq_lem_5038 c) (Nat.log 2 m + 1) m
    (Nat.lt_pow_succ_log_self (by norm_num) m)
  refine h.mono ?_
  have hE : E ^ 4 ≤ 2 ^ (4 * E) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 4
  have diff_on_diff_exists_lem_8 : (E ^ 4) ^ Nat.log 2 m ≤ m ^ (4 * E) := by
    calc (E ^ 4) ^ Nat.log 2 m ≤ (2 ^ (4 * E)) ^ Nat.log 2 m := Nat.pow_le_pow_left hE _
      _ = (2 ^ Nat.log 2 m) ^ (4 * E) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ m ^ (4 * E) := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hm) _
  calc E ^ (4 * (Nat.log 2 m + 1) + 1) * 1 = E ^ 5 * (E ^ 4) ^ Nat.log 2 m := by
        rw [show 4 * (Nat.log 2 m + 1) + 1 = 5 + 4 * Nat.log 2 m by ring, pow_add, pow_mul, mul_one]
    _ ≤ E ^ 5 * m ^ (4 * E) := Nat.mul_le_mul_left _ diff_on_diff_exists_lem_8

theorem ncard_le_of_card_lem_6 {X : Type} {s : Set X} {B : ℕ}
    (h : ∀ Θ : Finset X, (Θ : Set X) ⊆ s → Θ.card ≤ B) : s.Finite ∧ s.ncard ≤ B := by
  have hfin : s.Finite := by
    by_contra hinf
    obtain ⟨t, primeSpectrumIdealPrimeDef, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have := h t primeSpectrumIdealPrimeDef
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card s hfin]
  exact h _ (by simp)

theorem ncard_abs_ne_zero_lem_4 (c : MvpolyPolyStruct308 law V) (IsPolyCoeffNatDegLePred6 : ArtinGaloisNs2028) (W : AddSubgroup V)
    (hW : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w) :
    ∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite ∧
      {w : W | m • w = 0}.ncard ≤ C * m ^ (4 * (abelianHeightsDef_752 law + 2) * (r + 1)) := by
  obtain ⟨C₁, hC₁⟩ := card_eq_zero_lem_34 c IsPolyCoeffNatDegLePred6 (W : Set V)
  set E := abelianHeightsDef_752 law + 2
  refine ⟨C₁ * (E ^ 5) ^ (r + 1), fun m hm => ncard_le_of_card_lem_6 fun Θ hΘ => ?_⟩
  let α : V →+ V := AddMonoidHom.mk' (fun v => m • v) fun a b => smul_add m a b
  have hα : PolynomialRingsNs1386 c α (E ^ 5 * m ^ (4 * E)) := polynomial_rings_eq_lem_348 hm
  have hD : 0 < E ^ 5 * m ^ (4 * E) := by positivity
  have h_step_hyp_6472 : α '' (W : Set V) = W := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact W.nsmul_mem hw m
    · intro core_arithmetic_eq_lem_15176
      obtain ⟨w', hw', hmw⟩ := hW m hm v core_arithmetic_eq_lem_15176
      exact ⟨w', hw', hmw⟩
  have hdim : dim c (W : Set V) ≤ dim c (α '' (W : Set V)) := by rw [h_step_hyp_6472]
  have hcard := hC₁ _ α hD hα hdim (Θ.map (Function.Embedding.subtype _))
    (fun t ht => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ht
      refine ⟨w.2, ?_⟩
      have h0 : m • w = 0 := hΘ hw
      exact congrArg Subtype.val h0)
    (fun a ha t ht => by
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 ht
      exact W.add_mem ha w.2)
  rw [Finset.card_map] at hcard
  have hd : dim c (W : Set V) ≤ r + 1 := by
    classical
    exact Nat.findGreatest_le _
  refine hcard.trans ?_
  calc C₁ * (E ^ 5 * m ^ (4 * E)) ^ dim c (W : Set V) ≤ C₁ * (E ^ 5 * m ^ (4 * E)) ^ (r + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hd)
    _ = C₁ * (E ^ 5) ^ (r + 1) * m ^ (4 * E * (r + 1)) := by rw [mul_pow, ← pow_mul]; ring

end Corollaries.LogCotangent.PolynomialRingsNs1838
