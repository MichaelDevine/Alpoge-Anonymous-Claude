import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisGeneratorsNs

open Arithmetic2.CoreArithmeticNs3662 Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

theorem polynomial_rings_iff_lem_72 {a b : ℕ} {p : ℕ × ℕ} :
    p ∈ IsPolynomialRingsLePred a b ↔ (p.1 < b + 1 ∧ p.2 < a) ∧ a * p.1 + b * p.2 ≤ a * b := by
  simp [IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_product]

theorem coprime_ne_lem {a b : ℕ} (ha : 0 < a) : (b, 0) ∈ IsPolynomialRingsLePred a b := by
  rw [polynomial_rings_iff_lem_72]
  exact ⟨⟨Nat.lt_succ_self b, ha⟩, by simp⟩

theorem polynomial_rings_lt_of_coprime_lem {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {p : ℕ × ℕ} (hp : p ∈ IsPolynomialRingsLePred a b) (coeff_ne_zero_of_val_lem : p ≠ (b, 0)) {v w : ℤ} (core_arithmetic_eq_lem_15176 : v < 0) :
    min ((a : ℤ) * w) ((b : ℤ) * v) < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  obtain ⟨⟨-, hj⟩, hw⟩ := polynomial_rings_iff_lem_72.mp hp
  obtain ⟨i, j⟩ := p
  simp only at hj hw ⊢
  have hlt : a * i + b * j < a * b := by
    rcases lt_or_eq_of_le hw with h | h
    · exact h
    exfalso
    have hdvd : a ∣ b * j := ⟨b - i, by rw [Nat.mul_sub, ← h]; omega⟩
    have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt (hab.dvd_of_dvd_mul_left hdvd) hj
    subst hj0
    have : i = b := by
      simp only [mul_zero, add_zero] at h
      exact Nat.eq_of_mul_eq_mul_left ha h
    exact coeff_ne_zero_of_val_lem (by rw [this])
  have hlt' : (a : ℤ) * i + b * j < a * b := by exact_mod_cast hlt
  set M := min ((a : ℤ) * w) ((b : ℤ) * v) with hM
  have h1 : M ≤ a * w := min_le_left _ _
  have h2 : M ≤ b * v := min_le_right _ _
  have hbv : (b : ℤ) * v < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) core_arithmetic_eq_lem_15176
  have prop_fld_1538 : M < 0 := lt_of_le_of_lt h2 hbv
  have e1 : ((a : ℤ) * i) * M ≤ ((a : ℤ) * i) * (b * v) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : ((b : ℤ) * j) * M ≤ ((b : ℤ) * j) * (a * w) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have matrix_linear_eq_lem_9940 : ((a : ℤ) * b) * M < ((a : ℤ) * i + b * j) * M := mul_lt_mul_of_neg_right hlt' prop_fld_1538
  have h_eq_hyp_1056 : (0 : ℤ) < a * b := by positivity
  by_contra hcon
  have h_eventually_hyp_128 := not_lt.mp hcon
  nlinarith

theorem polynomial_rings_lt_lem_90 {a b : ℕ} {p : ℕ × ℕ} (hp : p ∈ IsPolynomialRingsLePred a b) {v w : ℤ}
    (core_arithmetic_eq_lem_15176 : 0 ≤ v) (hw : w < 0) : (a : ℤ) * w < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  have hj : (p.2 : ℤ) < a := by exact_mod_cast (polynomial_rings_iff_lem_72.mp hp).1.2
  have hi : (0 : ℤ) ≤ (p.1 : ℤ) * v := mul_nonneg (by positivity) core_arithmetic_eq_lem_15176
  nlinarith

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem polynomial_rings_eq_lem_6656 (hM : ArtinGaloisStruct316) (P : Place k F) {y : F} {j : ℕ} (h : y ≠ 0 ∨ j = 0) :
    P.nat_deg_exists_lem (y ^ j) = j * P.nat_deg_exists_lem y := by
  rcases h with h | h
  · exact P.artin_galois_eq_lem_18 hM h j
  · subst h
    simp [P.artin_galois_eq_zero_lem_10 hM]

theorem polynomial_rings_prop_lem_892 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) (P : Place k F) {x y : F} (hx : x ≠ 0)
    (c : k) (i j : ℕ) {n : ℤ} (hn : (y ≠ 0 ∨ j = 0) → n ≤ i * P.nat_deg_exists_lem x + j * P.nat_deg_exists_lem y) :
    P.suppSumProdDef n (algebraMap k F c * x ^ i * y ^ j) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  by_cases hy : y = 0 ∧ j ≠ 0
  · exact Or.inl (by simp [hy.1, zero_pow hy.2])
  have h' : y ≠ 0 ∨ j = 0 := by tauto
  have h_step_hyp_59288 : y ^ j ≠ 0 := by
    rcases h' with h' | h'
    · exact pow_ne_zero j h'
    · simp [h']
  refine Or.inr ?_
  rw [mul_assoc, P.matrix_linear_eq_lem_1704 hM hC hc, hM k F P _ _ (pow_ne_zero i hx) h_step_hyp_59288,
    P.artin_galois_eq_lem_18 hM hx, polynomial_rings_eq_lem_6656 hM P h']
  exact hn h'

theorem polynomial_rings_ne_zero_lem_402 (hM : ArtinGaloisStruct316) (P : Place k F) {u s : F} (hu : u ≠ 0)
    (hs : P.suppSumProdDef (P.nat_deg_exists_lem u + 1) s) : u + s ≠ 0 := by
  intro h
  have hus : u = -s := eq_neg_of_add_eq_zero_left h
  have := P.matrix_linear_eq_lem_9004 hM hs
  rw [← hus] at this
  have := (P.matrix_linear_iff_lem_570 hu).mp this
  omega

variable {a b : ℕ} {c : ℕ × ℕ → k}

omit [MatrixLinearNs232 k F] in
theorem mvpoly_poly_sum_mem_lem_18 (x y : F) :
    MvPolynomial.aeval ![x, y] (CombinatoricsGraphNs350 a b c) =
      y ^ a + ∑ p ∈ IsPolynomialRingsLePred a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 := by
  simp [CombinatoricsGraphNs350, map_sum]

theorem polynomial_rings_eq_of_coprime_sum_lem (h : LinearRecurrenceNs64) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ IsPolynomialRingsLePred a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : Place k F) (hP : P.nat_deg_exists_lem x < 0) : (a : ℤ) * P.nat_deg_exists_lem y = b * P.nat_deg_exists_lem x := by
  have hM := h.val_eq_lem_308
  have hC := h.val_fld_270
  have hA := h.artinGaloisDef_482
  by_contra coeff_ne_zero_of_val_lem
  rw [← Finset.add_sum_erase _ _ (coprime_ne_lem ha), pow_zero, mul_one] at heq
  dsimp only at heq
  set T := ∑ p ∈ (IsPolynomialRingsLePred a b).erase (b, 0), algebraMap k F (c p) * x ^ p.1 * y ^ p.2 with hT
  have h_step_hyp_20182 : P.suppSumProdDef (min ((a : ℤ) * P.nat_deg_exists_lem y) ((b : ℤ) * P.nat_deg_exists_lem x) + 1) T := by
    refine P.sum_mem_lem_1008 hA _ _ _ fun p hp => polynomial_rings_prop_lem_892 hM hC P hx _ _ _ fun _ => ?_
    exact polynomial_rings_lt_of_coprime_lem ha hb hab (Finset.mem_of_mem_erase hp)
      (Finset.ne_of_mem_erase hp) hP
  have hcx : algebraMap k F (c (b, 0)) * x ^ b ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr hc) (pow_ne_zero _ hx)
  have h_eq_hyp_9050 : P.nat_deg_exists_lem (algebraMap k F (c (b, 0)) * x ^ b) = b * P.nat_deg_exists_lem x := by
    rw [P.matrix_linear_eq_lem_1704 hM hC hc, P.artin_galois_eq_lem_18 hM hx]
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
  ·
    have hy : y ≠ 0 := by
      rintro rfl
      have := P.artin_galois_eq_zero_lem_4
      rw [this] at hlt
      have : (b : ℤ) * P.nat_deg_exists_lem x < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) hP
      omega
    have hya : P.nat_deg_exists_lem (y ^ a) = a * P.nat_deg_exists_lem y := P.artin_galois_eq_lem_18 hM hy a
    refine polynomial_rings_ne_zero_lem_402 hM P (u := y ^ a) (s := algebraMap k F (c (b, 0)) * x ^ b + T)
      (pow_ne_zero a hy) ?_ (by linear_combination heq)
    rw [hya]
    refine hA k F P _ _ _ (Or.inr (by rw [h_eq_hyp_9050]; omega)) ?_
    rwa [min_eq_left hlt.le] at h_step_hyp_20182
  ·
    refine polynomial_rings_ne_zero_lem_402 hM P (s := y ^ a + T) hcx ?_ (by linear_combination heq)
    rw [h_eq_hyp_9050]
    refine hA k F P _ _ _ ?_ ?_
    · by_cases hy : y = 0
      · exact Or.inl (by simp [hy, ha.ne'])
      · exact Or.inr (by rw [P.artin_galois_eq_lem_18 hM hy]; omega)
    · rwa [min_eq_right hlt.le] at h_step_hyp_20182

theorem polynomial_rings_prop_of_sum_lem_28 (h : LinearRecurrenceNs64) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ IsPolynomialRingsLePred a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : Place k F) (hP : 0 ≤ P.nat_deg_exists_lem x) : P.suppSumProdDef 0 y := by
  have hM := h.val_eq_lem_308
  by_cases hy : y = 0
  · exact Or.inl hy
  refine Or.inr (not_lt.mp fun hw => polynomial_rings_ne_zero_lem_402 hM P (pow_ne_zero a hy) ?_ heq)
  rw [P.artin_galois_eq_lem_18 hM hy]
  refine P.sum_mem_lem_1008 h.artinGaloisDef_482 _ _ _ fun p hp => polynomial_rings_prop_lem_892 hM h.val_fld_270 P hx _ _ _ fun _ => ?_
  have := polynomial_rings_lt_lem_90 hp hP hw
  omega

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisGeneratorsNs
