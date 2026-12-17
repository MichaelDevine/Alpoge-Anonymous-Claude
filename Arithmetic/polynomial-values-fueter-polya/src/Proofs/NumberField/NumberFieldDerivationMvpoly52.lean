module
public import Proofs.NumberField.NumberFieldPlacePoly27

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

def mvpolySumDef_35 (n : ℕ) : Fin 3 → MvPolynomial ((Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3) ℤ :=
  ![∑ i : Fin (n + 1), MvPolynomial.X (.inl (.inl i)) * MvPolynomial.X (.inr (.inl ())) ^ (i : ℕ) *
        MvPolynomial.X (.inr (.inr 0)) ^ (n - i) - MvPolynomial.X (.inl (.inr 0)),
    MvPolynomial.X (.inr (.inr 1)) - MvPolynomial.X (.inr (.inl ())) - 1,
    MvPolynomial.X (.inr (.inr 2)) - MvPolynomial.X (.inr (.inr 0)) - 1]

def polyCoeffDef_15 (n : ℕ) (φ : ℤ[X]) (m : ℤ) : Fin (n + 1) ⊕ Fin 2 → ℚ :=
  Sum.elim (fun i => (φ.coeff i : ℚ)) ![(m : ℚ), (n : ℚ)]

def auxDef_12191 (x y : ℤ) : Unit ⊕ Fin 3 → ℚ :=
  Sum.elim (fun _ => (x : ℚ)) ![(y : ℚ), (x : ℚ) + 1, (y : ℚ) + 1]

def polyDef_117 (n : ℕ) (φ : ℤ[X]) (x y : ℤ) : Unit → Unit ⊕ Fin 3 → ℚ := fun _ =>
  Sum.elim (fun _ => 1) ![-((aux_sym_530 (n - 1) (derivative φ) x y : ℤ) : ℚ) / ((aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ), 1,
    -((aux_sym_530 (n - 1) (derivative φ) x y : ℤ) : ℚ) / ((aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ)]


private theorem coeff_sum_eq_of_mvpoly_lem_78 {σ : Type} (p : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : p.support ⊆ s) : ∑ a ∈ p.support, (p.coeff a).natAbs = ∑ a ∈ s, (p.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by
    rw [MvPolynomial.mem_support_iff, not_not] at ha
    rw [ha, Int.natAbs_zero]

private theorem coeff_sum_le_of_mvpoly_lem_11 {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_78 (p + q) MvPolynomial.support_add,
    coeff_sum_eq_of_mvpoly_lem_78 p Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_78 q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    exact Int.natAbs_add_le (p.coeff a) (q.coeff a)

private theorem coeff_sum_le_of_mvpoly_lem_29 {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p - q).support, ((p - q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  rw [sub_eq_add_neg]
  refine (coeff_sum_le_of_mvpoly_lem_11 p (-q)).trans_eq ?_
  simp only [MvPolynomial.support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

private theorem coeff_sum_le_of_mvpoly_lem_5 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ s, f i).support, ((∑ i ∈ s, f i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (coeff_sum_le_of_mvpoly_lem_11 _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_sum_le_lem_13 {σ : Type} (d : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (MvPolynomial.monomial d c).support, ((MvPolynomial.monomial d c).coeff a).natAbs ≤ c.natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_78 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

private theorem mvpoly_coeff_le_lem_19 {σ : Type} (a b c : σ) (i j : ℕ) :
    ∑ d ∈ (MvPolynomial.X a * MvPolynomial.X b ^ i * MvPolynomial.X c ^ j : MvPolynomial σ ℤ).support,
      ((MvPolynomial.X a * MvPolynomial.X b ^ i * MvPolynomial.X c ^ j : MvPolynomial σ ℤ).coeff d).natAbs ≤ 1 := by
  rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
  exact (coeff_sum_le_lem_13 _ _).trans_eq (by norm_num)

private theorem mvpoly_coeff_le_lem_18 {σ : Type} (a : σ) :
    ∑ d ∈ (MvPolynomial.X a : MvPolynomial σ ℤ).support, ((MvPolynomial.X a : MvPolynomial σ ℤ).coeff d).natAbs ≤ 1 := by
  rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial]
  exact coeff_sum_le_lem_13 _ _

private theorem mvpoly_coeff_le_lem_35 {σ : Type} :
    ∑ d ∈ (1 : MvPolynomial σ ℤ).support, ((1 : MvPolynomial σ ℤ).coeff d).natAbs ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply]
  exact coeff_sum_le_lem_13 _ _

private theorem mvpoly_lem_137 {σ : Type} (g : ℕ) (hg : 2 ≤ g) (a b : σ) :
    aux_sym_388 g (MvPolynomial.X a - MvPolynomial.X b - 1 : MvPolynomial σ ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans ?_) ?_)
    · rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
      omega
    · rw [MvPolynomial.totalDegree_one]
      omega
  · have h4 : 2 ^ 2 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    refine (coeff_sum_le_of_mvpoly_lem_29 _ _).trans ?_
    have := (coeff_sum_le_of_mvpoly_lem_29 (MvPolynomial.X a : MvPolynomial σ ℤ) (MvPolynomial.X b))
    have := mvpoly_coeff_le_lem_18 (σ := σ) a
    have := mvpoly_coeff_le_lem_18 (σ := σ) b
    have := mvpoly_coeff_le_lem_35 (σ := σ)
    omega

private theorem mvpoly_sum_lem_15 (n : ℕ) :
    aux_sym_388 (2 * n + 3) (∑ i : Fin (n + 1), MvPolynomial.X (.inl (.inl i)) * MvPolynomial.X (.inr (.inl ())) ^ (i : ℕ) *
        MvPolynomial.X (.inr (.inr 0)) ^ (n - i) - MvPolynomial.X (.inl (.inr 0)) :
      MvPolynomial ((Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3) ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
      omega
    · rw [MvPolynomial.totalDegree_X]
      omega
  · refine (coeff_sum_le_of_mvpoly_lem_29 _ _).trans ?_
    have h1 := (coeff_sum_le_of_mvpoly_lem_5 Finset.univ _).trans
      (Finset.sum_le_sum fun (i : Fin (n + 1)) _ => mvpoly_coeff_le_lem_19 (σ := (Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3)
        (.inl (.inl i)) (.inr (.inl ())) (.inr (.inr 0)) i (n - i))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    have h2 := mvpoly_coeff_le_lem_18 (σ := (Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3) (.inl (.inr 0))
    have h3 : 2 * n + 3 < 2 ^ (2 * n + 3) := Nat.lt_two_pow_self
    omega


private theorem coeff_eq_of_poly_lem_5 (n : ℕ) (φ : ℤ[X]) (j : ℕ) :
    (n • φ - X * derivative φ).coeff j = ((n : ℤ) - j) * φ.coeff j := by
  rcases j with _ | j
  · rw [coeff_sub, coeff_smul, coeff_X_mul_zero, nsmul_eq_mul]
    simp
  · rw [coeff_sub, coeff_smul, coeff_X_mul, coeff_derivative, nsmul_eq_mul]
    push_cast
    ring

private theorem coeff_sum_of_poly_lem_5 (k : ℕ) (ψ : ℤ[X]) (x y : ℤ) :
    ((aux_sym_530 k ψ x y : ℤ) : ℚ) =
      ∑ i : Fin (k + 1), (ψ.coeff i : ℚ) * (x : ℚ) ^ (i : ℕ) * (y : ℚ) ^ (k - i) := by
  rw [aux_sym_530, Fin.sum_univ_eq_sum_range (fun i => (ψ.coeff i : ℚ) * (x : ℚ) ^ i * (y : ℚ) ^ (k - i))]
  push_cast
  rfl

private theorem coeff_sum_of_poly_lem (k : ℕ) (φ : ℤ[X]) (x y : ℤ) :
    ∑ i : Fin (k + 1 + 1), (φ.coeff i : ℚ) * (x : ℚ) ^ (i : ℕ) * (((k + 1 - i : ℕ) : ℚ) * (y : ℚ) ^ (k + 1 - i - 1)) =
      ((aux_sym_530 k ((k + 1) • φ - X * derivative φ) x y : ℤ) : ℚ) := by
  rw [Fin.sum_univ_castSucc, coeff_sum_of_poly_lem_5]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_eq_of_poly_lem_5]
  have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
  rw [Nat.cast_sub (by omega), show k + 1 - (i : ℕ) - 1 = k - i by omega]
  push_cast
  ring

private theorem coeff_sum_of_poly_lem_3 (k : ℕ) (φ : ℤ[X]) (x y : ℤ) :
    ∑ i : Fin (k + 1 + 1), (y : ℚ) ^ (k + 1 - i) * ((φ.coeff i : ℚ) * (((i : ℕ) : ℚ) * (x : ℚ) ^ ((i : ℕ) - 1))) =
      ((aux_sym_530 k (derivative φ) x y : ℤ) : ℚ) := by
  rw [Fin.sum_univ_succ, coeff_sum_of_poly_lem_5]
  simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, zero_mul, mul_zero, zero_add, coeff_derivative]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_cancel, Nat.add_sub_add_right]
  push_cast
  ring

theorem aux_lem_23236 (n : ℕ) (i : Fin 3) : aux_sym_388 (2 * n + 3) (mvpolySumDef_35 n i) := by
  fin_cases i
  · exact mvpoly_sum_lem_15 n
  · exact mvpoly_lem_137 _ (by omega) _ _
  · exact mvpoly_lem_137 _ (by omega) _ _

theorem of_poly_lem_121 {n : ℕ} (hn : 1 ≤ n) {φ : ℤ[X]} {m x y : ℤ} (heq : aux_sym_530 n φ x y = m)
    (h_step_23270 : aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y ≠ 0) :
    auxDef_11051 (mvpolySumDef_35 n) (polyCoeffDef_15 n φ m) (auxDef_12191 x y) (polyDef_117 n φ x y) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h_step_23270
  have h_step_19159 : ((aux_sym_530 k ((k + 1) • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h_step_23270
  have h_step_46576 : ((aux_sym_530 k (((k : ℤ[X]) + 1) * φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := by
    simpa [nsmul_eq_mul] using h_step_19159
  have h0 : ∑ i : Fin (k + 1 + 1), (φ.coeff i : ℚ) * (x : ℚ) ^ (i : ℕ) * (y : ℚ) ^ (k + 1 - i) = m := by
    rw [← coeff_sum_of_poly_lem_5, heq]
  have hY := coeff_sum_of_poly_lem k φ x y
  have hX := coeff_sum_of_poly_lem_3 k φ x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [mvpolySumDef_35, polyCoeffDef_15, auxDef_12191, h0]
  · rw [Matrix.det_fin_three]
    simpa [mvpolySumDef_35, polyCoeffDef_15, auxDef_12191, Derivation.leibniz, Derivation.leibniz_pow, hY] using h_step_46576
  · intro s t
    simp [polyDef_117]
  · intro s i
    fin_cases i <;> simp [Fintype.sum_sum_type, Fin.sum_univ_three, polyDef_117, mvpolySumDef_35, polyCoeffDef_15, auxDef_12191,
      Derivation.leibniz, Derivation.leibniz_pow, hY, hX, neg_div, h_step_46576]

end AuxNs3019.Integral
