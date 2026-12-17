module
public import Proofs.Derivation.DerivationMvpolyPoly35
public import Proofs.MvPolynomial.MvpolyPolyMatrix117

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
namespace AuxNs3497
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs3435

variable {n : ℕ}

private theorem aeval_eval_of_mvpoly_lem_13 {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    aeval (fun o => o.elim x y) H = (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

private theorem mvpoly_poly_eq_of_option_lem {σ : Type} (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none P) = Polynomial.derivative (optionEquivLeft ℤ σ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, Derivation.leibniz, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.derivative_mul, pderiv_X, Pi.single_apply] <;> ring

private theorem aux_sym_93 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (z : Fin n → K)
    (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0) (P : MvPolynomial (Option (Fin n)) ℤ) :
    D (aeval (fun o : Option (Fin n) => o.elim y z) P) =
      aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none P) * D y +
        aeval (fun o : Option (Fin n) => o.elim y z) (pderiv (some i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : D (a : K) = 0 := by
      have h' := D.map_algebraMap (a : ℚ)
      simpa only [eq_ratCast, Rat.cast_intCast] using h'
    simp [algebraMap_int_eq, eq_intCast, h]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p o hp =>
    cases o with
    | none =>
      have hx : aeval (fun o : Option (Fin n) => o.elim y z) (X none : MvPolynomial (Option (Fin n)) ℤ) = y := by simp
      rw [map_mul, hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, pderiv_X, Pi.single_apply]
      simp <;> ring
    | some j =>
      have hx : aeval (fun o : Option (Fin n) => o.elim y z) (X (some j) : MvPolynomial (Option (Fin n)) ℤ) = z j := by simp
      rw [map_mul, hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hz j]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, pderiv_X, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp <;> ring
      · simp [hij, Ne.symm hij] <;> ring

private def mvpolyOptionDef_27 (H : MvPolynomial (Option (Fin n)) ℤ) (i : Fin n)
    (P : MvPolynomial (Option (Fin n)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  pderiv (some i) P * pderiv none H - pderiv none P * pderiv (some i) H

private def aux_sym_4433 (H : MvPolynomial (Option (Fin n)) ℤ) (i : Fin n) :
    ℕ → MvPolynomial (Option (Fin n)) ℤ
  | 0 => X none
  | k + 1 => pderiv none H * mvpolyOptionDef_27 H i (aux_sym_4433 H i k) -
      C (2 * k : ℤ) * aux_sym_4433 H i k * mvpolyOptionDef_27 H i (pderiv none H)

private theorem mvpoly_option_of_derivation_lem_2 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (z : Fin n → K) (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : aeval (fun o : Option (Fin n) => o.elim y z) H = 0)
    (P : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) *
        D (aeval (fun o : Option (Fin n) => o.elim y z) P) =
      aeval (fun o : Option (Fin n) => o.elim y z) (mvpolyOptionDef_27 H i P) := by
  have h0 := aux_sym_93 D z y i hz H
  rw [hH, map_zero] at h0
  rw [aux_sym_93 D z y i hz P, mvpolyOptionDef_27, map_sub, map_mul, map_mul]
  linear_combination (-(aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none P))) * h0

private theorem eq_of_derivation_lem_695 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (q : K) (m : ℕ) :
    q * D (q ^ m) = m * q ^ m * D q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination q * ih

private theorem aux_lem_6055 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (z : Fin n → K) (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : aeval (fun o : Option (Fin n) => o.elim y z) H = 0)
    (k : ℕ) :
    aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k) * D^[k] y =
      aeval (fun o : Option (Fin n) => o.elim y z) (aux_sym_4433 H i k) := by
  induction k with
  | zero => simp [aux_sym_4433]
  | succ k ih =>
    have e1 := mvpoly_option_of_derivation_lem_2 D z y i hz hH (aux_sym_4433 H i k)
    have e2 := mvpoly_option_of_derivation_lem_2 D z y i hz hH (pderiv none H)
    have aux_sym_7858 := eq_of_derivation_lem_695 D (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) (2 * k)
    have aux_sym_755 : D (aeval (fun o : Option (Fin n) => o.elim y z) (aux_sym_4433 H i k)) =
        aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k) * D (D^[k] y) +
          D^[k] y * D (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k)) := by
      rw [← ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [Function.iterate_succ_apply', aux_sym_4433, map_sub, map_mul, map_mul, map_mul, ← e1, ← e2,
      aeval_C]
    simp only [algebraMap_int_eq, eq_intCast] at *
    push_cast at *
    rw [← ih] at aux_sym_755 ⊢
    linear_combination -(aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) ^ 2 * aux_sym_755 -
      (D^[k] y) * (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) * aux_sym_7858

private theorem mvpoly_le_of_option_lem_8 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : AuxNs4315 g (optionEquivLeft ℤ σ R)) : R.totalDegree ≤ 2 * g ∧ mvpolyCoeffSumDef_18 R ≤ 2 ^ (2 * g) := by
  set q := optionEquivLeft ℤ σ R
  rw [poly_finset_eq_of_mvpoly_lem_6 R]
  have h_step_12338 : ∀ k ∈ Finset.range (q.natDegree + 1),
      (rename some (q.coeff k) * X none ^ k).totalDegree ≤ 2 * g ∧
        mvpolyCoeffSumDef_18 (rename some (q.coeff k) * X none ^ k) ≤ 2 ^ g := fun k hk => by
    have hk' : k ≤ g := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR.1
    have hq := aux_sym_10023 (hR.2 k) (some : σ → Option σ)
    refine ⟨(totalDegree_mul _ _).trans ?_, (le_of_mvpoly_lem_131 _ _).trans ?_⟩
    · rw [totalDegree_X_pow]
      have := hq.1
      omega
    · rw [X_pow_eq_monomial, aux_lem_10125, Int.natAbs_one, mul_one]
      exact hq.2
  obtain ⟨h1, h2⟩ := aux_lem_504 _ _ h_step_12338
  refine ⟨h1, h2.trans ?_⟩
  rw [Finset.card_range]
  calc (q.natDegree + 1) * 2 ^ g ≤ 2 ^ g * 2 ^ g :=
        Nat.mul_le_mul_right _ ((Nat.succ_le_succ hR.1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem mvpoly_le_of_option_lem {H P : MvPolynomial (Option (Fin n)) ℤ} {g a M : ℕ} (i : Fin n)
    (aux_sym_2511 : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ mvpolyCoeffSumDef_18 (pderiv o H) ≤ 2 ^ (4 * g))
    (ha : P.totalDegree ≤ a) (hM : mvpolyCoeffSumDef_18 P ≤ M) :
    (mvpolyOptionDef_27 H i P).totalDegree ≤ a + 2 * g ∧
      mvpolyCoeffSumDef_18 (mvpolyOptionDef_27 H i P) ≤ 2 * (a * M * 2 ^ (4 * g)) := by
  have hp : ∀ o, (pderiv o P).totalDegree ≤ a ∧ mvpolyCoeffSumDef_18 (pderiv o P) ≤ a * M := fun o =>
    ⟨(aux_sym_6705 P o).trans ha, (mvpoly_le_lem_128 P o).trans (Nat.mul_le_mul ha hM)⟩
  have h_step_12338 : ∀ o o', (pderiv o P * pderiv o' H).totalDegree ≤ a + 2 * g ∧
      mvpolyCoeffSumDef_18 (pderiv o P * pderiv o' H) ≤ a * M * 2 ^ (4 * g) := fun o o' =>
    ⟨(totalDegree_mul _ _).trans (add_le_add (hp o).1 (aux_sym_2511 o').1),
      (le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul (hp o).2 (aux_sym_2511 o').2)⟩
  unfold mvpolyOptionDef_27
  rw [sub_eq_add_neg]
  refine ⟨(totalDegree_add _ _).trans (max_le (h_step_12338 _ _).1 ((totalDegree_neg _).le.trans (h_step_12338 _ _).1)),
    (le_of_mvpoly_lem_32 _ _).trans ?_⟩
  rw [eq_of_mvpoly_lem_133]
  have h1 := (h_step_12338 (some i) none).2
  have h2 := (h_step_12338 none (some i)).2
  omega

private theorem mvpoly_le_of_option_lem_2 {H : MvPolynomial (Option (Fin n)) ℤ} {g : ℕ} (i : Fin n)
    (aux_sym_2511 : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ mvpolyCoeffSumDef_18 (pderiv o H) ≤ 2 ^ (4 * g)) (k : ℕ) :
    (aux_sym_4433 H i k).totalDegree ≤ 1 + 4 * g * k ∧
      mvpolyCoeffSumDef_18 (aux_sym_4433 H i k) ≤ 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) := by
  induction k with
  | zero => simp [aux_sym_4433, X, aux_lem_10125]
  | succ k ih =>
    obtain ⟨ha, hM⟩ := ih
    obtain ⟨aux_sym_1538, hn1⟩ := mvpoly_le_of_option_lem i aux_sym_2511 ha hM
    obtain ⟨aux_sym_5488, hn2⟩ := mvpoly_le_of_option_lem i aux_sym_2511 (aux_sym_2511 none).1 (aux_sym_2511 none).2
    have h_step_41466 : 1 ≤ 2 ^ (4 * g) := Nat.one_le_two_pow
    have hC : mvpolyCoeffSumDef_18 (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ) = 2 * k := by
      rw [C_apply, aux_lem_10125]; omega
    have h_step_41877 : (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ).totalDegree = 0 := totalDegree_C _
    rw [aux_sym_4433, sub_eq_add_neg]
    constructor
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        have := (aux_sym_2511 none).1
        nlinarith
      · rw [totalDegree_neg]
        refine (totalDegree_mul _ _).trans ?_
        have h3 := (totalDegree_mul (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ) (aux_sym_4433 H i k))
        nlinarith
    · have hN := (le_of_mvpoly_lem_32 _ _).trans (add_le_add ((le_of_mvpoly_lem_131 _ _).trans
        (Nat.mul_le_mul (aux_sym_2511 none).2 hn1)) ((eq_of_mvpoly_lem_133 _).le.trans ((le_of_mvpoly_lem_131 _ _).trans
          (Nat.mul_le_mul ((le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul hC.le hM)) hn2))))
      refine hN.trans ?_
      have hE : 2 + 16 * g * k ≤ 2 ^ (2 + 16 * g * k) := Nat.lt_two_pow_self.le
      have aux_sym_9278 : 2 ^ (4 * g) * 2 ^ (4 * g) * 2 ^ (4 * g) = 2 ^ (12 * g) := by
        rw [← pow_add, ← pow_add]; ring_nf
      calc 2 ^ (4 * g) * (2 * ((1 + 4 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * 2 ^ (4 * g))) +
            2 * k * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * (2 * (2 * g * 2 ^ (4 * g) * 2 ^ (4 * g)))
          = (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * (2 ^ (4 * g) * 2 ^ (4 * g)) := by
            ring
        _ ≤ (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) *
            (2 ^ (4 * g) * 2 ^ (4 * g) * 2 ^ (4 * g)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h_step_41466)
        _ ≤ 2 ^ (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * 2 ^ (12 * g) := by
            rw [aux_sym_9278]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hE)
        _ = 2 ^ (2 + 16 * g * k + (k * (12 * g + 2) + 16 * g * k ^ 2) + 12 * g) := by
            rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ ((k + 1) * (12 * g + 2) + 16 * g * (k + 1) ^ 2) :=
            Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end AuxNs3497

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs3435 AuxNs3497 in
theorem aux_lem_30498 : AuxNs3497 := by
  intro K _ _ n g k z D i y W hD hgen hW
  have hz : ∀ j, D i (z j) = if i = j then 1 else 0 := hD i
  set H := (optionEquivLeft ℤ (Fin n)).symm W with h_step_41540
  have h_step_29359 : optionEquivLeft ℤ (Fin n) H = W := by simp [h_step_41540]
  have aux_sym_1515 : ∀ P, aeval (fun o : Option (Fin n) => o.elim y z) P =
      (optionEquivLeft ℤ (Fin n) P).eval₂ (aeval z).toRingHom y := aeval_eval_of_mvpoly_lem_13 z y
  have h_step_8519 : aeval (fun o : Option (Fin n) => o.elim y z) H = 0 := by
    rw [aux_sym_1515, h_step_29359]; exact hgen.2.1
  have hQ : aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) = auxDef_7241 z y W.derivative := by
    rw [aux_sym_1515, mvpoly_poly_eq_of_option_lem, h_step_29359]; rfl
  have h_step_17208 : aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ≠ 0 := hQ ▸ hgen.2.2.1
  have h_step_53716 := mvpoly_le_of_option_lem_8 (R := H) (h_step_29359 ▸ hW)
  have aux_sym_2511 : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ mvpolyCoeffSumDef_18 (pderiv o H) ≤ 2 ^ (4 * g) := fun o =>
    ⟨(aux_sym_6705 H o).trans h_step_53716.1, (mvpoly_le_lem_128 H o).trans (by
      calc H.totalDegree * mvpolyCoeffSumDef_18 H ≤ 2 ^ (2 * g) * 2 ^ (2 * g) :=
            Nat.mul_le_mul (h_step_53716.1.trans Nat.lt_two_pow_self.le) h_step_53716.2
        _ = 2 ^ (4 * g) := by rw [← pow_add]; ring_nf)⟩
  have hQb : aux_sym_388 (4 * g) (pderiv none H) := ⟨(aux_sym_2511 none).1.trans (by omega), (aux_sym_2511 none).2⟩
  have hB : 8 * g * k ≤ 30 * (g + k + 1) ^ 3 ∧ 1 + 4 * g * k ≤ 30 * (g + k + 1) ^ 3 ∧
      k * (12 * g + 2) + 16 * g * k ^ 2 ≤ 30 * (g + k + 1) ^ 3 := by
    obtain ⟨s, hs⟩ : ∃ s, s = g + k + 1 := ⟨_, rfl⟩
    rw [← hs]
    have hg : g ≤ s := by omega
    have hk : k ≤ s := by omega
    have h1 : 1 ≤ s := by omega
    have hgk : g * k ≤ s * s := Nat.mul_le_mul hg hk
    have h_step_6857 : g * k ^ 2 ≤ s * s * s := by
      rw [sq, ← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul hg hk) hk
    have hss : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ h1
    have hsq : s ≤ s * s := Nat.le_mul_of_pos_right _ h1
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hn1, hn2⟩ := mvpoly_le_of_option_lem_2 (n := n) i aux_sym_2511 k
  refine ⟨⟨aux_sym_4433 H i k, pderiv none H ^ (2 * k), ⟨hn1.trans hB.2.1,
    hn2.trans (Nat.pow_le_pow_right (by norm_num) hB.2.2)⟩, aux_sym_6714 (by nlinarith [hB.1]) (aux_lem_9332 hQb (2 * k)),
    by rw [map_pow]; exact pow_ne_zero _ h_step_17208, by rw [map_pow]; exact aux_lem_6055 (D i) z y i hz h_step_8519 k⟩,
    ⟨pderiv none H, 1, hQb, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp [hQ]⟩⟩

end aux_sym_5167.aux_sym_6159
