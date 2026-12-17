module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly121
public import Proofs.Finset.FinsetSumProdIff2
public import Proofs.MvPolynomial.MvpolyZmodPrimeEq

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Finset

variable {n : ℕ}

private lemma aux_eq_lem_13808 (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma le_of_mvpoly_lem_172 (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    mvpolyEvalDef_3 F q ≤ q ^ n := by
  unfold mvpolyEvalDef_3
  rw [← aux_eq_lem_13808 q]
  exact card_filter_le _ _

private lemma le_of_mvpoly_prime_lem (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ mvpolyDef_12 F k p := by
  unfold mvpolyDef_12
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (mvpolyEvalDef_3 F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := le_of_mvpoly_lem_172 F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma aux_sym_2560 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ mvpolyPrimeProdDef F k z :=
  prod_nonneg fun _ hp => le_of_mvpoly_prime_lem F k (mem_filter.1 hp).2

private lemma mvpoly_eval_lem_21 (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x y : Fin n → ℤ) (h : ∀ i, q ∣ x i - y i) :
    q ∣ MvPolynomial.eval x F - MvPolynomial.eval y F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    have e : MvPolynomial.eval x p * x i - MvPolynomial.eval y p * y i =
        (MvPolynomial.eval x p - MvPolynomial.eval y p) * x i +
          MvPolynomial.eval y p * (x i - y i) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

private lemma mvpoly_eval_lem_3 (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply mvpoly_eval_lem_21
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private def primeProdDef_7 (k w : ℕ) : ℕ := ∏ p ∈ (range (w + 1)).filter Nat.Prime, p ^ k

private lemma aux_lt_lem_346 (k w : ℕ) : 0 < primeProdDef_7 k w :=
  prod_pos fun _ hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _

private def mvpolyPrimeEvalDef_6 (F : MvPolynomial (Fin n) ℤ) (k w : ℕ) (x : Fin n → ℤ) : Prop :=
  ∀ p ∈ (range (w + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F

open scoped Classical in
private lemma le_of_mvpoly_lem_137 (F : MvPolynomial (Fin n) ℤ) (k w : ℕ)
    (a b : Fin n → ℤ) (L : ℝ) (hL : 0 < L) (h_step_51285 : ∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) :
    |(#{x ∈ Icc a b | mvpolyPrimeEvalDef_6 F k w x} : ℝ) -
        mvpolyPrimeProdDef F k w * #(Icc a b)| ≤
      2 * n * primeProdDef_7 k w / L * #(Icc a b) := by
  have h_step_18664 := aux_lt_lem_346 k w
  have h_step_37738 : ∀ (x : Fin n → ℤ) (i : Fin n),
      mvpolyPrimeEvalDef_6 F k w (x + Pi.single i (primeProdDef_7 k w : ℤ)) ↔
        mvpolyPrimeEvalDef_6 F k w x := by
    intro x i
    refine forall₂_congr fun _ hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (mvpoly_eval_lem_3 F (primeProdDef_7 k w : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (primeProdDef_7 k w : ℤ) - 1) |
      mvpolyPrimeEvalDef_6 F k w x} : ℝ) =
      (primeProdDef_7 k w : ℝ) ^ n * mvpolyPrimeProdDef F k w := by
    unfold mvpolyPrimeEvalDef_6 primeProdDef_7
    convert aux_lem_8222 n F k w
  have h_step_22423 : (0 : ℝ) < (primeProdDef_7 k w : ℝ) ^ n := pow_pos (by exact_mod_cast h_step_18664) n
  have h_step_25942 := aux_lem_28919 n _ _ h_step_18664 h_step_37738 a b L hL h_step_51285
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ h_step_22423.ne', mul_comm (#(Icc a b) : ℝ)] at h_step_25942
  exact h_step_25942

open scoped Classical in
private lemma le_of_mvpoly_lem_158 (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ} (hk : 2 ≤ k)
    (a b : Fin n → ℤ) :
    #{x ∈ Icc a b | mvpolyPrimeEvalDef_6 F k z x} ≤
      #{x ∈ Icc a b | mvpolyPrimeEvalDef_6 F k w x} + aux_sym_4560 F z a b := by
  unfold aux_sym_4560
  refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
  simp only [mem_filter, mem_union] at hx ⊢
  obtain ⟨hxB, hxz⟩ := hx
  by_cases hxw : mvpolyPrimeEvalDef_6 F k w x
  · exact Or.inl ⟨hxB, hxw⟩
  · refine Or.inr ⟨hxB, ?_⟩
    unfold mvpolyPrimeEvalDef_6 at hxw hxz
    push Not at hxw
    obtain ⟨p, hp, hd⟩ := hxw
    obtain ⟨h_step_38512, hpp⟩ := mem_filter.1 hp
    refine ⟨p, hpp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
    by_contra hpz
    push Not at hpz
    exact hxz p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hpp⟩) hd

private lemma aux_lem_24717 {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : η ≤ 1) :
    auxDef_13122 (L : ℝ) η (0 : Fin n → ℤ) (fun _ => (L : ℤ)) := by
  intro i
  have aux_sym_9303 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨by simp, by simp, ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_le aux_sym_9303 hη
  rw [Real.rpow_one] at h
  simpa using h

private lemma le_of_mvpoly_lem_155 (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ}
    (hk : 2 ≤ k) {δ η X₁ : ℝ} (hη : η ≤ 1)
    (hT : ∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, auxDef_13122 X η lo hi →
      (aux_sym_4560 F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) :
    mvpolyPrimeProdDef F k z - mvpolyPrimeProdDef F k w ≤ δ := by
  classical
  by_contra hlt
  push Not at hlt
  set ε := mvpolyPrimeProdDef F k z - mvpolyPrimeProdDef F k w - δ with h_step_37050
  have hε : 0 < ε := by linarith
  set M : ℝ := 2 * n * primeProdDef_7 k z + 2 * n * primeProdDef_7 k w with hM
  obtain ⟨L, hL⟩ := exists_nat_gt (max (max X₁ 1) (M / ε))
  have aux_sym_9303 : (1 : ℝ) < L := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have h_step_50614 : X₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL.le
  have h_step_53199 : M / ε < L := lt_of_le_of_lt (le_max_right _ _) hL
  have h_step_25146 : (0 : ℝ) < L := by linarith
  have h_step_25519 : 1 ≤ L := by exact_mod_cast aux_sym_9303.le
  have h_step_51285 : ∀ i : Fin n, (L : ℝ) ≤ ((((fun _ => (L : ℤ)) : Fin n → ℤ) i -
      (0 : Fin n → ℤ) i : ℤ) : ℝ) := by
    intro i
    simp
  have h_step_15700 := abs_le.1 (le_of_mvpoly_lem_137 F k z 0 (fun _ => (L : ℤ)) L h_step_25146 h_step_51285)
  have h_step_4910 := abs_le.1 (le_of_mvpoly_lem_137 F k w 0 (fun _ => (L : ℤ)) L h_step_25146 h_step_51285)
  have h_step_43054 := hT L h_step_50614 0 (fun _ => (L : ℤ)) (aux_lem_24717 h_step_25519 hη)
  have hC : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | mvpolyPrimeEvalDef_6 F k z x} : ℝ) ≤
      #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | mvpolyPrimeEvalDef_6 F k w x} +
        aux_sym_4560 F z 0 (fun _ => (L : ℤ)) := by
    exact_mod_cast le_of_mvpoly_lem_158 F hk 0 (fun _ => (L : ℤ))
  have h_step_7190 : (0 : ℝ) < #(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) := by
    have : (Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))).Nonempty :=
      nonempty_Icc.2 fun i => by simp
    exact_mod_cast this.card_pos
  set N : ℝ := ((#(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) : ℕ) : ℝ)
  have h_step_2030 : ε * N ≤ M / L * N := by
    have e : M / L * N = 2 * n * primeProdDef_7 k z / L * N + 2 * n * primeProdDef_7 k w / L * N := by
      rw [hM]
      ring
    rw [e, h_step_37050]
    linarith
  have h1 : ε ≤ M / L := le_of_mul_le_mul_right h_step_2030 h_step_7190
  have h2 : M < L * ε := (div_lt_iff₀ hε).1 h_step_53199
  have h3 : M / L < ε := (div_lt_iff₀ h_step_25146).2 (by linarith)
  linarith

theorem aux_lem_9058 : mvpolyDef_201 := by
  intro n F k z δ η X₁ hk _ h_step_21851 hT
  have hbdd : BddBelow (Set.range fun w => mvpolyPrimeProdDef F k w) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact aux_sym_2560 F k w⟩
  have aux_sym_8976 : mvpolyPrimeProdDef F k z - δ ≤ mvpolyIInfDef F k := by
    unfold mvpolyIInfDef
    refine le_ciInf fun w => ?_
    have h := le_of_mvpoly_lem_155 F (w := w) hk h_step_21851 hT
    linarith
  have aux_sym_10764 : mvpolyIInfDef F k ≤ mvpolyPrimeProdDef F k z := ciInf_le hbdd z
  exact ⟨by linarith, by linarith⟩

end AuxNs3019.AuxNs5030
