module
public import Proofs.ArtinGalois.ArtinGaloisNs2296MvpolyPolyAbs
public import Proofs.CoreArithmetic.ArtinGaloisNs2296CoreArithmeticIff
public import Proofs.PolynomialRings.ArtinGaloisNs2296PolynomialRingsEqPart2

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Finset

variable {n : ℕ}

private lemma polynomial_rings_eq_lem_6190 (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma polynomial_rings_le_of_mvpoly_poly_lem_200 (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    mvpolyPolyAbsDef_4 F q ≤ q ^ n := by
  unfold mvpolyPolyAbsDef_4
  rw [← polynomial_rings_eq_lem_6190 q]
  exact card_filter_le _ _

private lemma polynomial_rings_le_of_mvpoly_poly_lem_134 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ mvpolyPolyMvpolyDef_12 F k p := by
  unfold mvpolyPolyMvpolyDef_12
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (mvpolyPolyAbsDef_4 F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := polynomial_rings_le_of_mvpoly_poly_lem_200 F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma polynomial_rings_le_of_mvpoly_poly_lem_30 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ mvpolyPolyPrimeDef_22 F k z :=
  prod_nonneg fun _ hp => polynomial_rings_le_of_mvpoly_poly_lem_134 F k (mem_filter.1 hp).2

private lemma mvpoly_poly_dvd_lem_34 (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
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

private lemma mvpoly_poly_dvd_lem (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply mvpoly_poly_dvd_lem_34
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private def IsPrimeProdLtPred (k w : ℕ) : ℕ := ∏ p ∈ (range (w + 1)).filter Nat.Prime, p ^ k

private lemma mvpoly_poly_prime_lt_lem_2 (k w : ℕ) : 0 < IsPrimeProdLtPred k w :=
  prod_pos fun _ hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _

private def IsMvpolyPolyPrimeLePred26 (F : MvPolynomial (Fin n) ℤ) (k w : ℕ) (x : Fin n → ℤ) : Prop :=
  ∀ p ∈ (range (w + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F

open scoped Classical in
private lemma abs_le_of_mvpoly_poly_lem_12 (F : MvPolynomial (Fin n) ℤ) (k w : ℕ)
    (a b : Fin n → ℤ) (L : ℝ) (hL : 0 < L) (h_step_hyp_57970 : ∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) :
    |(#{x ∈ Icc a b | IsMvpolyPolyPrimeLePred26 F k w x} : ℝ) -
        mvpolyPolyPrimeDef_22 F k w * #(Icc a b)| ≤
      2 * n * IsPrimeProdLtPred k w / L * #(Icc a b) := by
  have h_lt_hyp_742 := mvpoly_poly_prime_lt_lem_2 k w
  have h_step_hyp_42736 : ∀ (x : Fin n → ℤ) (i : Fin n),
      IsMvpolyPolyPrimeLePred26 F k w (x + Pi.single i (IsPrimeProdLtPred k w : ℤ)) ↔
        IsMvpolyPolyPrimeLePred26 F k w x := by
    intro x i
    refine forall₂_congr fun _ hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (mvpoly_poly_dvd_lem F (IsPrimeProdLtPred k w : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (IsPrimeProdLtPred k w : ℤ) - 1) |
      IsMvpolyPolyPrimeLePred26 F k w x} : ℝ) =
      (IsPrimeProdLtPred k w : ℝ) ^ n * mvpolyPolyPrimeDef_22 F k w := by
    unfold IsMvpolyPolyPrimeLePred26 IsPrimeProdLtPred
    convert prime_mem_lem_2 n F k w
  have h_nat_deg_hyp_20 : (0 : ℝ) < (IsPrimeProdLtPred k w : ℝ) ^ n := pow_pos (by exact_mod_cast h_lt_hyp_742) n
  have h_step_hyp_29370 := core_arithmetic_eq_lem_22366 n _ _ h_lt_hyp_742 h_step_hyp_42736 a b L hL h_step_hyp_57970
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ h_nat_deg_hyp_20.ne', mul_comm (#(Icc a b) : ℝ)] at h_step_hyp_29370
  exact h_step_hyp_29370

open scoped Classical in
private lemma abs_le_of_mvpoly_poly_lem_18 (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ} (hk : 2 ≤ k)
    (a b : Fin n → ℤ) :
    #{x ∈ Icc a b | IsMvpolyPolyPrimeLePred26 F k z x} ≤
      #{x ∈ Icc a b | IsMvpolyPolyPrimeLePred26 F k w x} + cardDef_46 F z a b := by
  unfold cardDef_46
  refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
  simp only [mem_filter, mem_union] at hx ⊢
  obtain ⟨hxB, hxz⟩ := hx
  by_cases hxw : IsMvpolyPolyPrimeLePred26 F k w x
  · exact Or.inl ⟨hxB, hxw⟩
  · refine Or.inr ⟨hxB, ?_⟩
    unfold IsMvpolyPolyPrimeLePred26 at hxw hxz
    push Not at hxw
    obtain ⟨p, hp, hd⟩ := hxw
    obtain ⟨h_eq_hyp_6708, hpp⟩ := mem_filter.1 hp
    refine ⟨p, hpp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
    by_contra hpz
    push Not at hpz
    exact hxz p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hpp⟩) hd

private lemma polynomial_rings_eq_lem_5518 {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : η ≤ 1) :
    IsPolynomialRingsLePred194 (L : ℝ) η (0 : Fin n → ℤ) (fun _ => (L : ℤ)) := by
  intro i
  have val_fld_5668 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨by simp, by simp, ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_le val_fld_5668 hη
  rw [Real.rpow_one] at h
  simpa using h

private lemma polynomial_rings_le_of_mvpoly_poly_lem_176 (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ}
    (hk : 2 ≤ k) {δ η X₁ : ℝ} (hη : η ≤ 1)
    (hT : ∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, IsPolynomialRingsLePred194 X η lo hi →
      (cardDef_46 F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) :
    mvpolyPolyPrimeDef_22 F k z - mvpolyPolyPrimeDef_22 F k w ≤ δ := by
  classical
  by_contra hlt
  push Not at hlt
  set ε := mvpolyPolyPrimeDef_22 F k z - mvpolyPolyPrimeDef_22 F k w - δ with h_step_hyp_42006
  have hε : 0 < ε := by linarith
  set M : ℝ := 2 * n * IsPrimeProdLtPred k z + 2 * n * IsPrimeProdLtPred k w with hM
  obtain ⟨L, hL⟩ := exists_nat_gt (max (max X₁ 1) (M / ε))
  have val_fld_5668 : (1 : ℝ) < L := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have h_le_hyp_13994 : X₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL.le
  have h_eq_hyp_9294 : M / ε < L := lt_of_le_of_lt (le_max_right _ _) hL
  have h_lt_hyp_998 : (0 : ℝ) < L := by linarith
  have h_le_hyp_7124 : 1 ≤ L := by exact_mod_cast val_fld_5668.le
  have h_step_hyp_57970 : ∀ i : Fin n, (L : ℝ) ≤ ((((fun _ => (L : ℤ)) : Fin n → ℤ) i -
      (0 : Fin n → ℤ) i : ℤ) : ℝ) := by
    intro i
    simp
  have h_step_hyp_17798 := abs_le.1 (abs_le_of_mvpoly_poly_lem_12 F k z 0 (fun _ => (L : ℤ)) L h_lt_hyp_998 h_step_hyp_57970)
  have h_eq_hyp_822 := abs_le.1 (abs_le_of_mvpoly_poly_lem_12 F k w 0 (fun _ => (L : ℤ)) L h_lt_hyp_998 h_step_hyp_57970)
  have h_mem_hyp_3310 := hT L h_le_hyp_13994 0 (fun _ => (L : ℤ)) (polynomial_rings_eq_lem_5518 h_le_hyp_7124 hη)
  have hC : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | IsMvpolyPolyPrimeLePred26 F k z x} : ℝ) ≤
      #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | IsMvpolyPolyPrimeLePred26 F k w x} +
        cardDef_46 F z 0 (fun _ => (L : ℤ)) := by
    exact_mod_cast abs_le_of_mvpoly_poly_lem_18 F hk 0 (fun _ => (L : ℤ))
  have h_le_hyp_1950 : (0 : ℝ) < #(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) := by
    have : (Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))).Nonempty :=
      nonempty_Icc.2 fun i => by simp
    exact_mod_cast this.card_pos
  set N : ℝ := ((#(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) : ℕ) : ℝ)
  have h_eq_hyp_322 : ε * N ≤ M / L * N := by
    have e : M / L * N = 2 * n * IsPrimeProdLtPred k z / L * N + 2 * n * IsPrimeProdLtPred k w / L * N := by
      rw [hM]
      ring
    rw [e, h_step_hyp_42006]
    linarith
  have h1 : ε ≤ M / L := le_of_mul_le_mul_right h_eq_hyp_322 h_le_hyp_1950
  have h2 : M < L * ε := (div_lt_iff₀ hε).1 h_eq_hyp_9294
  have h3 : M / L < ε := (div_lt_iff₀ h_lt_hyp_998).2 (by linarith)
  linarith

theorem polynomial_rings_eq_lem_1964 : IsMvpolyPolyLePred42 := by
  intro n F k z δ η X₁ hk _ h_le_hyp_6070 hT
  have hbdd : BddBelow (Set.range fun w => mvpolyPolyPrimeDef_22 F k w) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact polynomial_rings_le_of_mvpoly_poly_lem_30 F k w⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : mvpolyPolyPrimeDef_22 F k z - δ ≤ mvpolyPolyMvpolyDef_222 F k := by
    unfold mvpolyPolyMvpolyDef_222
    refine le_ciInf fun w => ?_
    have h := polynomial_rings_le_of_mvpoly_poly_lem_176 F (w := w) hk h_le_hyp_6070 hT
    linarith
  have mvpoly_poly_ideal_exists_lem_42 : mvpolyPolyMvpolyDef_222 F k ≤ mvpolyPolyPrimeDef_22 F k z := ciInf_le hbdd z
  exact ⟨by linarith, by linarith⟩

end Corollaries.ArtinGaloisNs2296
